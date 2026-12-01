import contributions.Erdos559.SteinerConstructedHost

namespace SteinerFrequentHost
open Finset Filter Topology Real SteinerSampling SteinerSampledRegular SteinerSampledHost
open SteinerRealized SteinerTwentyOne SteinerMatchingLaw

def Good (N q s : ℕ) (ε α ρ η p : ℝ) (Y : Finset (Finset (Fin N))) : Prop :=
  ((host Y).edgeFinset.card:ℝ) ≤ 3*p*(N:ℝ)^2 ∧ hasCells N q s ε α ρ p Y ∧
    HasMatchings Y (p*(((N-1)/(q-1):ℕ):ℝ)) η

theorem union_bound {V : Type*} [DecidableEq V] (S : Finset V) (A B : Finset (Finset V)) (p : ℝ)
    (p0 : 0≤p) (p1 : p≤1) :
    (∑ Y∈A∪B, wt S Y p) ≤ (∑ Y∈A, wt S Y p)+(∑ Y∈B, wt S Y p) := by
  have eqv : (∑ Y∈A∪B, wt S Y p)+(∑ Y∈A∩B, wt S Y p) = (∑ Y∈A, wt S Y p)+(∑ Y∈B, wt S Y p) := sum_union_inter
  have pos (Y : Finset V) : 0≤wt S Y p := by unfold wt; positivity
  linarith only [eqv,sum_nonneg (s:=A∩B) (fun Y _ => pos Y)]

/-- A single failure event for the edge count, all red-cell guarantees and
the full family of almost-perfect block matchings. Its bound is uniform in
the chosen Steiner design and sampling density. -/
theorem law (q s : ℕ) (q2 : 2≤q) (sp : 0<s) (ε α ρ η : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (loss : 16*ρ≤α/3200*α) (etap : 0<η) (eta1 : η≤1)
    (sizeq : 16*(limit ε (ramseyBound s):ℝ)≤(α/3200)^2*α*q) (z : ℝ) (zp : 0<z) :
    ∀ᶠ N : ℕ in atTop, ∀ (S : Finset (Finset (Fin N))) (p : ℝ), 0<p → p≤1 → sqrt N≤p*N →
      (∀ B∈S, B.card=q) → (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) →
      ∃ E⊆S.powerset, (∑ Y∈E,wt S Y p)<z ∧ ∀ Y∈S.powerset\E, Good N q s ε α ρ η p Y := by
  classical
  let T := limit ε (ramseyBound s)
  let g := scale ε α (ramseyBound s)
  let β := α/3200
  have bp : 0<β := by dsimp [β]; positivity
  have basep : 0<base ε (ramseyBound s) := by
    unfold base SparseRamseySlicing.cellBase
    exact lt_of_lt_of_le (by change 0 < max 2 (4*ramseyBound s); omega)
      (SparseRamseyScales.size_mono _ _ (Nat.zero_le _))
  have gp : 0<g := by dsimp [g,scale]; positivity
  have sqr := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have exp0 : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have small := ((SteinerFailureRate.tends_zero T).add exp0).eventually_lt_const (show 0+0<z/2 by linarith)
  filter_upwards [eventually_ge_atTop q,small,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*T/α),
    sqr.eventually_ge_atTop (20*(q:ℝ)^2/g^2),sqr.eventually_ge_atTop (10*(q:ℝ)^2),
    sqr.eventually_ge_atTop (((T:ℝ)+2)*q^2/β),SteinerMatchExist.whp q q2 η etap eta1 (z/2) (by positivity)]
    with N qN err room hostRate totalRate cellRate matching
  intro S p pp p1 den size unique
  let U := (univ:Finset (Fin N))
  have nu : U.card=N := by simp [U]
  have uniqU (x : Fin N) (_ : x∈U) (y : Fin N) (_ : y∈U) := unique x y
  have room' : 2*(T:ℝ)≤α*N := by linarith only [(div_le_iff₀ ap).mp room]
  have hostRate' := (div_le_iff₀ (sq_pos_of_pos gp)).mp (hostRate.trans den)
  have totalRate' := totalRate.trans den
  have cellRate' : ((T:ℝ)+2)*q^2≤β*p*N := by linarith only [(div_le_iff₀ bp).mp (cellRate.trans den)]
  obtain ⟨A,asub,sa,ac⟩ := twenty_one U S q s sp q2 (by omega) size (fun _ _ => subset_univ _) uniqU
    ε α ρ p ep ap a1 pp p1 loss (by simpa only [nu] using room') sizeq (by simpa only [nu] using hostRate')
    (by simpa only [nu] using totalRate') (by simpa only [nu] using cellRate')
  obtain ⟨B,bsub,sb,bc⟩ := matching S p pp p1 den size unique
  let H := S.powerset.filter (fun Y => 3*p*S.card ≤ ((Y∩S).card:ℝ))
  have sh := upper_bad S S Subset.rfl p 1 pp.le p1 (by simp)
  simp only [mul_one,one_mul] at sh
  change (∑ Y∈H,wt S Y p) ≤ exp (-(p*S.card)) at sh
  have mass := SteinerRegularConstants.design_mass U S q q2 (by omega) size (fun _ _ => subset_univ _) uniqU
  rw [nu] at mass sa
  have mlo : (N:ℝ)≤p*S.card := by
    apply le_of_mul_le_mul_right _ (show 0<(q:ℝ)^2 by exact sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
    nlinarith only [mul_le_mul_of_nonneg_left mass pp.le,mul_le_mul_of_nonneg_right totalRate' (Nat.cast_nonneg (α:=ℝ) N),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (q:ℝ))]
  have sh' := sh.trans (exp_le_exp.mpr (neg_le_neg mlo))
  refine ⟨A∪B∪H,union_subset (union_subset asub bsub) (filter_subset ..),?_,?_⟩
  · change exp (-(N:ℝ))+((T:ℝ)+1)*(N+1)*(2*exp (-(N:ℝ)))+exp (-N)<z/2 at err
    change (∑ Y∈A,wt S Y p) ≤ exp (-(N:ℝ))+((T:ℝ)+1)*(N+1)*(2*exp (-(N:ℝ))) at sa
    linarith only [union_bound S (A∪B) H p pp.le p1,union_bound S A B p pp.le p1,sa,sb,sh',err]
  · intro Y hy
    obtain ⟨ys,ng⟩ := mem_sdiff.mp hy
    have yS := mem_powerset.mp ys
    have num : (Y.card:ℝ) ≤ 3*p*S.card := by
      by_contra! h
      exact ng (mem_union_right _ (mem_filter.mpr ⟨ys,by simpa only [inter_eq_left.mpr yS] using h.le⟩))
    have ec : ((host Y).edgeFinset.card:ℝ) ≤ Y.card*((q*(q-1):ℕ):ℝ) := by
      exact_mod_cast SteinerSparseChoice.edges Y q (fun D hd => size D (yS hd))
    have cap := SteinerSparseChoice.capacity S q size unique
    rw [Fintype.card_fin] at cap
    refine ⟨?_,?_,bc Y (mem_sdiff.mpr ⟨ys,fun h => ng (mem_union_left _ (mem_union_right _ h))⟩)⟩
    · linarith only [ec,mul_le_mul_of_nonneg_right num (Nat.cast_nonneg (α:=ℝ) (q*(q-1))),
        mul_le_mul_of_nonneg_left cap (show 0≤3*p by positivity)]
    · intro H inst sub R dense many
      simpa only [nu] using ac Y (mem_sdiff.mpr ⟨ys,fun h => ng (mem_union_left _ (mem_union_left _ h))⟩)
        H sub R (subset_univ _) (by simpa only [nu] using dense) many
#print axioms law
end SteinerFrequentHost
