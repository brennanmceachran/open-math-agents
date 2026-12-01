import contributions.Erdos559.SteinerReservoir

namespace BinomialRelativeTail
open Finset Real SteinerSampling
variable {I : Type*} [DecidableEq I]

private theorem quadratic (x : ℝ) (h : |x|≤1) : exp x-1≤x+x^2 := by
  have b := Real.norm_exp_sub_one_sub_id_le (x:=x) (by rwa [Real.norm_eq_abs])
  simp only [Real.norm_eq_abs, sq_abs] at b
  linarith only [(le_abs_self _).trans b]

theorem both (S : Finset I) (p η : ℝ) (p0 : 0≤p) (p1 : p≤1) (ηp : 0<η) (η1 : η≤1) :
    let μ := p*S.card
    (∑ X∈S.powerset.filter (fun X => (1+η)*μ≤X.card),wt S X p)≤exp (-(η^2*μ)/4) ∧
    (∑ X∈S.powerset.filter (fun X => (X.card:ℝ)≤(1-η)*μ),wt S X p)≤exp (-(η^2*μ)/4) := by
  classical
  let μ := p*S.card
  have mp : 0≤μ := mul_nonneg p0 (Nat.cast_nonneg _)
  let t := η/2
  have tp : 0<t := by dsimp [t]; positivity
  have ts : t≤1 := by dsimp [t]; linarith
  have bound (x c : ℝ) (P : Finset I → Prop) [DecidablePred P] (eq : ∀ X⊆S,P X ↔ c≤x*X.card)
      (small : μ*(x+x^2)-c≤ -(η^2*μ)/4) (abs : |x|≤1) :
      (∑ X∈S.powerset.filter P,wt S X p)≤exp (-(η^2*μ)/4) := by
    have filterEq : S.powerset.filter P=S.powerset.filter (fun X => c≤x*(X∩S).card) := by
      apply filter_congr
      intro X hx
      rw [inter_eq_left.mpr (mem_powerset.mp hx)]
      exact eq _ (mem_powerset.mp hx)
    rw [filterEq]
    apply (tail S S Subset.rfl p x c p0 p1).trans
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (quadratic x abs) mp
    dsimp [μ] at *
    nlinarith only [h,small]
  constructor
  · apply bound t (t*((1+η)*μ)) _ (fun X _ => (mul_le_mul_iff_right₀ tp).symm) _ (by rwa [abs_of_pos tp])
    dsimp [t]
    ring_nf
    exact le_rfl
  · have eq (X : Finset I) : (X.card:ℝ)≤(1-η)*μ ↔ (-t)*((1-η)*μ)≤(-t)*X.card := by
      simp only [neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ tp]
    apply bound (-t) ((-t)*((1-η)*μ)) _ (fun X _ => eq X) _ (by rwa [abs_neg,abs_of_pos tp])
    dsimp [t]
    ring_nf
    exact le_rfl

#print axioms both
end BinomialRelativeTail
