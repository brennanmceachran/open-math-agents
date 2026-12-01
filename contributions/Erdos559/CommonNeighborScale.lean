import Mathlib

namespace CommonNeighborScale
theorem activation (j : ℕ) (r : ℝ) (rp : 0≤r) (r1 : r≤1) :
    let u := 1-(1-r)^j
    0≤u ∧ u≤j*r ∧ j*r-(j*r)^2/2≤u := by
  induction j with
  | zero => simp
  | succ j ih =>
    dsimp only at *
    rw [pow_succ,Nat.cast_succ]
    let u := 1-(1-r)^j
    change 0≤u ∧ u≤j*r ∧ j*r-(j*r)^2/2≤u at ih
    have step : 1-(1-r)^j*(1-r)=u+r-u*r := by dsimp [u]; ring
    rw [step]
    refine ⟨?_,?_,?_⟩
    · nlinarith only [rp,mul_nonneg ih.1 (sub_nonneg.mpr r1)]
    · nlinarith only [ih.2.1,mul_nonneg ih.1 rp]
    · nlinarith only [ih.2.2,mul_le_mul_of_nonneg_right ih.2.1 rp,sq_nonneg r]

/-- Losses from omitting the anchor vertices and from overlapping hits. -/
theorem mean (j N b : ℕ) (r η : ℝ) (rp : 0≤r) (r1 : r≤1) (ep : 0≤η) (e1 : η≤1)
    (rare : j*r≤η) (large : (1-η)*N≤b) (small : b≤N) :
    let u := 1-(1-r)^j
    (1-2*η)*(j*r)*N≤u*b ∧ u*b≤j*r*N := by
  dsimp only
  obtain ⟨u0,hi,lo⟩ := activation j r rp r1
  have jr : 0≤(j:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) rp
  have hit : (1-η)*(j*r)≤1-(1-r)^j := by
    nlinarith only [lo,mul_le_mul_of_nonneg_right rare jr,mul_nonneg ep jr]
  constructor
  · calc _ ≤ ((1-η)*(j*r))*((1-η)*N) := by
              nlinarith only [mul_nonneg (sq_nonneg η) (mul_nonneg jr (Nat.cast_nonneg (α:=ℝ) N))]
         _ ≤ _ := mul_le_mul hit large (mul_nonneg (by linarith) (Nat.cast_nonneg _)) u0
  · exact mul_le_mul hi (Nat.cast_le.mpr small) (Nat.cast_nonneg _) jr

#print axioms mean
end CommonNeighborScale
