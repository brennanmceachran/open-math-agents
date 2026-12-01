import contributions.Erdos559.SteinerTwentyOne
import contributions.Erdos559.SteinerAffineDesign
import contributions.Erdos559.SteinerSparseChoice

namespace SteinerRealized
open Finset Filter Topology SteinerSampling SteinerTwentyOne SteinerSampledRegular SteinerSampledHost SparseRamseySlicing

def hasCells (N q s : ℕ) (ε α ρ p : ℝ) (Y : Finset (Finset (Fin N))) : Prop :=
  ∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj], H≤host Y →
    ∀ R : Finset (Fin N), α*N≤R.card → α/32*Y.card≤(avoiding Y H R s q ρ).card →
    ∃ m : ℕ, α*N ≤ 2*(limit ε (ramseyBound s):ℝ)*m ∧ ∃ P : Fin 21 → Finset (Fin N),
      (∀ i, P i⊆R ∧ (P i).card=m) ∧ (∀ i j, i≠j → Disjoint (P i) (P j)) ∧
      ∀ i j, i<j → RegularPair H p ε (P i) (P j) ∧ density α s*p≤(H.edgeDensity (P i) (P j):ℝ)

/-- In every sufficiently large size range, realize a single sparse host
with the 21-set guarantee. This includes existence of the underlying design. -/
theorem realized (s : ℕ) (sp : 0<s) (ε α ρ : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (loss : 16*ρ≤α/3200*α) :
    ∃ q : ℕ, q.Prime ∧ ∀ p : ℕ → ℝ, (∀ᶠ n in atTop, 0<p n ∧ p n≤1) →
      Tendsto (fun n => p n*n) atTop atTop →
      ∀ᶠ n in atTop, ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ Y : Finset (Finset (Fin N)),
        (∀ B∈Y, B.card=q) ∧ ((host Y).edgeFinset.card:ℝ)≤3*p N*(N:ℝ)^2 ∧
        hasCells N q s ε α ρ (p N) Y := by
  classical
  let T := limit ε (ramseyBound s)
  let g := scale ε α (ramseyBound s)
  let β := α/3200
  have bet : 0<β := by dsimp [β]; positivity
  have Tbase : 0<base ε (ramseyBound s) := by
    unfold base cellBase
    exact lt_of_lt_of_le (by change 0 < max 2 (4*ramseyBound s); omega)
      (SparseRamseyScales.size_mono _ _ (Nat.zero_le _))
  have gp : 0<g := by dsimp [g,scale]; positivity
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes ⌈16*T/(β^2*α)⌉₊
  have designsize : 16*(T:ℝ) ≤ β^2*α*q := by
    have hq' : 16*T/(β^2*α)≤(q:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
    linarith only [(div_le_iff₀ (mul_pos (sq_pos_of_pos bet) ap)).mp hq']
  refine ⟨q,prime,?_⟩
  intro p valid grows
  have exp0 : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lim := (SteinerFailureRate.tends_zero T).add exp0
  have err := lim.eventually_lt_const (by norm_num : (0:ℝ)+0<1)
  have all : ∀ᶠ N : ℕ in atTop,
      q≤N ∧ (0<p N ∧ p N≤1) ∧ 2*(T:ℝ)≤α*N ∧ 20*(q:ℝ)^2≤p N*N*g^2 ∧
      10*(q:ℝ)^2≤p N*N ∧ ((T:ℝ)+2)*q^2≤β*p N*N ∧
      Real.exp (-(N:ℝ))+((T:ℝ)+1)*(N+1)*(2*Real.exp (-(N:ℝ)))+Real.exp (-(N:ℝ))<1 := by
    filter_upwards [eventually_ge_atTop q,valid,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*T/α),
      grows.eventually_ge_atTop (20*(q:ℝ)^2/g^2),grows.eventually_ge_atTop (10*(q:ℝ)^2),
      grows.eventually_ge_atTop (((T:ℝ)+2)*q^2/β),err] with N qN pn room hh ht hr he
    refine ⟨qN,pn,?_,(div_le_iff₀ (sq_pos_of_pos gp)).mp hh,ht,?_,he⟩
    · linarith only [(div_le_iff₀ ap).mp room]
    · linarith only [(div_le_iff₀ bet).mp hr]
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop (max 1 n₀)] with n hn
  obtain ⟨N,nN,Nn,S,size,unique⟩ := SteinerAffineDesign.orders q n prime (by omega)
  obtain ⟨qN,pvalid,room,hostr,totalr,cellr,he⟩ := h₀ N (by omega)
  let U := (univ : Finset (Fin N))
  have nu : U.card=N := by simp [U]
  have uniqU (x : Fin N) (_ : x∈U) (y : Fin N) (_ : y∈U) := unique x y
  obtain ⟨bad,_,small,ok⟩ := twenty_one U S q s sp prime.two_le (by simpa [nu] using qN)
    size (fun _ _ => subset_univ _) uniqU ε α ρ (p N) ep ap a1 pvalid.1 pvalid.2 loss
    (by simpa only [nu] using room) designsize (by simpa only [nu] using hostr)
    (by simpa only [nu] using totalr) (by simpa only [nu] using cellr)
  have mass := SteinerRegularConstants.design_mass U S q prime.two_le (by omega) size (fun _ _ => subset_univ _) uniqU
  rw [nu] at mass
  have mlo : (N:ℝ)≤p N*S.card := by
    apply le_of_mul_le_mul_right _ (show 0<(q:ℝ)^2 by exact sq_pos_of_pos (Nat.cast_pos.mpr prime.pos))
    nlinarith only [mul_le_mul_of_nonneg_left mass pvalid.1.le,
      mul_le_mul_of_nonneg_right totalr (Nat.cast_nonneg (α:=ℝ) N),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (q:ℝ))]
  rw [nu] at small
  obtain ⟨Y,hy,ec⟩ := SteinerSparseChoice.choose_sparse S bad q (p N) _ pvalid.1.le pvalid.2 size
    (SteinerSparseChoice.capacity S q size unique) small
    (lt_of_le_of_lt (add_le_add (le_refl _) (Real.exp_le_exp.mpr (neg_le_neg mlo))) he)
  refine ⟨N,nN,Nn,Y,fun B hb => size B (mem_powerset.mp (mem_sdiff.mp hy).1 hb),by simpa using ec,?_⟩
  intro H inst sub R dense many
  simpa only [nu] using ok Y hy H sub R (subset_univ _) (by simpa only [nu] using dense) many
#print axioms realized
end SteinerRealized
