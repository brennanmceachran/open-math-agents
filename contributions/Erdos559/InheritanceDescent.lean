import Mathlib

namespace InheritanceDescent
open Finset
variable {V : Type*}

def clip (x : ℝ) := max 0 (min 1 x)
theorem clip_mem (x : ℝ) : 0≤clip x ∧ clip x≤1 := ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
theorem clip_sq (x y : ℝ) (h : 0≤y ∧ y≤1) : (clip x-y)^2≤(x-y)^2 := by
  by_cases lo : x≤0
  · have s : x≤1 := by linarith
    simp only [clip,min_eq_right s,max_eq_left lo]
    nlinarith [mul_nonneg (neg_nonneg.mpr lo) h.1,sq_nonneg x]
  · by_cases hi : 1≤x
    · simp only [clip,min_eq_left hi,max_eq_right (by norm_num : (0:ℝ)≤1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h.2),sq_nonneg (x-1)]
    · simp [clip,min_eq_right (le_of_not_ge hi),max_eq_right (le_of_not_ge lo)]

def weights (g : ℕ → V → ℝ) (step : ℝ) : ℕ → V → ℝ
  | 0,_ => 0
  | n+1,x => clip (weights g step n x-step*g n x)

theorem bounded (g : ℕ → V → ℝ) (step : ℝ) (i) (x : V) : 0≤weights g step i x ∧ weights g step i x≤1 := by
  cases i with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ i => exact clip_mem _

/-- Coordinatewise projected gradient descent, with the squared gradient cost
retained. For sparse adjacency rows this cost is of order p times the number
of columns. No independence among rows is needed for this inequality. -/
theorem regret (B : Finset V) (g : ℕ → V → ℝ) (step : ℝ) (t : ℕ) (a : V → ℝ) (ad : ∀ x∈B,0≤a x ∧ a x≤1) :
    2*step*(∑ i∈range t,∑ x∈B,g i x*(weights g step i x-a x))≤
      (∑ x∈B,(a x)^2)+step^2*(∑ i∈range t,∑ x∈B,(g i x)^2) := by
  let W := weights g step
  let D (i : ℕ) := ∑ x∈B,(W i x-a x)^2
  have one (i : ℕ) : D (i+1)+2*step*(∑ x∈B,g i x*(W i x-a x))≤D i+step^2*(∑ x∈B,(g i x)^2) := by
    unfold D
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h := clip_sq (W i x-step*g i x) (a x) (ad x hx)
    change (clip (W i x-step*g i x)-a x)^2+_≤_
    nlinarith only [h]
  have all (s : ℕ) : D s+2*step*(∑ i∈range s,∑ x∈B,g i x*(W i x-a x))≤
      D 0+step^2*(∑ i∈range s,∑ x∈B,(g i x)^2) := by
    induction s with
    | zero => simp
    | succ s ih =>
      simp only [sum_range_succ,mul_add]
      linarith only [ih,one s]
  have d0 : D 0=∑ x∈B,(a x)^2 := by simp [D,W,weights]
  have h := all t
  rw [d0] at h
  exact (le_add_of_nonneg_left (by dsimp [D]; positivity)).trans h

end InheritanceDescent
