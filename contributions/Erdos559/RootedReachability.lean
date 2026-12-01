import contributions.Erdos559.BinomialCutDegrees
import contributions.Erdos559.EntropyCuts

namespace RootedReachability
open Finset Real SteinerBinomialCoupling BinomialLargeCuts
theorem grow {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (X : Finset (Finset (Fin N)))
    (sub : G≤graph X) (p g : ℝ) (pp : 0<p) (lg : 0<log N) (enough : 56*log N≤g)
    (cut : ∀ A B : Finset (Fin N),((X∩cross A B).card:ℝ)<
      2*p*A.card*B.card+((A.card:ℝ)+B.card+6)*log N)
    (A B : Finset (Fin N)) (non : A.Nonempty) (deg : ∀ x∈A,g≤(B.filter (G.Adj x)).card) :
    min (g/(8*p)) ((g/(8*log N))*A.card)≤(B.card:ℝ) := by
  have low := sum_le_sum deg
  simp only [sum_const,nsmul_eq_mul] at low
  have count : (∑ a∈A,((B.filter (G.Adj a)).card:ℝ))≤2*((X∩cross A B).card:ℝ) := by
    exact_mod_cast BinomialCutDegrees.count X G sub A B
  have pos : (1:ℝ)≤A.card := Nat.one_le_cast.mpr (card_pos.mpr non)
  rcases le_total (g/(8*p)) (B.card:ℝ) with large|small
  · exact (min_le_left ..).trans large
  · apply (min_le_right ..).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<8*log (N:ℝ) by positivity)).mpr
    have s := (le_div_iff₀ (show 0<8*p by positivity)).mp small
    nlinarith only [low,count,cut A B,mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) A.card),
      mul_le_mul_of_nonneg_left pos lg.le,mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem iterate (v : ℕ → ℝ) (t : ℕ) (q M : ℝ) (one : 1≤q) (M0 : 0≤M)
    (start : 1≤v 0) (step : ∀ j,j<t → min M (q*v j)≤v (j+1)) :
    min M (q^t)≤v t := by
  have run (j : ℕ) (lim : j≤t) : min M (q^j)≤v j := by
    induction j with
    | zero => simpa using (min_le_right M 1).trans start
    | succ j ih =>
      apply le_trans _ (step j (by omega))
      rw [pow_succ]
      apply le_min (min_le_left ..)
      rcases le_total M (q^j) with done | more
      · have b := ih (by omega)
        rw [min_eq_left done] at b
        exact (min_le_left ..).trans ((show M≤q*M by nlinarith only [mul_le_mul_of_nonneg_right one M0]).trans
          (mul_le_mul_of_nonneg_left b (by linarith)))
      · have b := ih (by omega)
        rw [min_eq_right more] at b
        exact (min_le_right ..).trans (by nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤q by linarith)])
  exact run t le_rfl

#print axioms grow
#print axioms iterate
end RootedReachability
