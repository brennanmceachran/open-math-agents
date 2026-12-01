import contributions.Erdos559.SteinerLayerJoint

namespace SteinerJointScale
open Finset SteinerSampling SteinerLayerDegrees Real Filter
variable {B : Type*} [DecidableEq B] {z : ℕ} (M : Fin z → Finset B)

theorem entropy_bound (N k : ℕ) (r : ℝ) (r1 : r≤1)
    (dom : 3*(N:ℝ)≤r*((k:ℝ)*k)) :
    (4:ℝ)^N*(1-r)^(k*k) ≤ exp (-(N:ℝ)) := by
  have e : (4:ℝ)≤exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [exp_one_gt_d9, mul_self_nonneg (exp 1-2)]
  have four : (4:ℝ)^N≤exp ((N:ℝ)*2) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) e N
  have miss : (1-r)^(k*k)≤exp ((k*k:ℕ)*(-r)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (-r)]) _
  calc _ ≤ exp ((N:ℝ)*2)*exp ((k*k:ℕ)*(-r)) :=
          mul_le_mul four miss (pow_nonneg (by linarith) _) (exp_pos _).le
       _ ≤ _ := by rw [←exp_add]; apply exp_le_exp.mpr; push_cast; linarith

theorem threshold (β : ℝ) (b : 0<β) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, β*N≤k → 3*(N:ℝ)≤(log N/N)*((k:ℝ)*k) := by
  have logs := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3/β^2)
  filter_upwards [logs,eventually_ge_atTop 1] with N hl hn
  intro k hk
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  change 3/β^2≤log N at hl
  have lb := (div_le_iff₀ (sq_pos_of_pos b)).mp hl
  have l0 : 0≤log N := log_nonneg (by exact_mod_cast hn)
  have comp := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (mul_nonneg b.le np.le) hk) l0
  have main := mul_le_mul_of_nonneg_right lb (sq_nonneg (N:ℝ))
  field_simp [np.ne']
  nlinarith only [comp,main]

/-- At logarithmic expected degree, with exponentially high probability every layer
joins all disjoint block subfamilies of size at least βN. -/
theorem uniform_joints (β : ℝ) (b : 0<β) :
    ∀ᶠ N : ℕ in atTop, ∀ (B : Type) [DecidableEq B] (z : ℕ) (M : Fin z → Finset B), (∀ i,(M i).card≤N) →
    let r := log N/N
    ∃ E⊆(ground M).powerset,
      (∑ X∈E,wt (ground M) X r) ≤ (z:ℝ)*exp (-(N:ℝ)) ∧
      ∀ X∈(ground M).powerset\E, ∀ i, ∀ A⊆M i, ∀ D⊆M i, Disjoint A D →
        β*N≤A.card → β*N≤D.card → ∃ a∈A, ∃ d∈D,(i,({a,d}:Finset B))∈X := by
  filter_upwards [threshold β b,eventually_ge_atTop 1] with N hN hn
  intro B inst z M sizes
  let r := log N/N
  let k := ⌈β*N⌉₊
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have lo : 0≤r := div_nonneg (log_nonneg (by exact_mod_cast hn)) np.le
  have hi : r≤1 := (div_le_one np).mpr (log_le_self np.le)
  obtain ⟨E,sub,mass,good⟩ := SteinerLayerJoint.joint M N k sizes r lo hi
  refine ⟨E,sub,mass.trans ?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (entropy_bound N k r hi (hN k (Nat.le_ceil _))) (Nat.cast_nonneg _)
  · intro X hx i A ha D hd dis hA hD
    exact good X hx i A ha D hd dis (Nat.ceil_le.mpr hA) (Nat.ceil_le.mpr hD)

#print axioms uniform_joints
#print axioms entropy_bound
#print axioms threshold
end SteinerJointScale
