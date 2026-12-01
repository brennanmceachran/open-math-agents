import contributions.Erdos559.CommonNeighborFixed
import contributions.Erdos559.CommonNeighborEntropy

/-! Finite, simultaneous form of Conlon–Nenadov–Trujić, Lemma 3.1. -/
namespace CommonNeighborUniform
open Finset Real CommonNeighborFixed SteinerSampling SteinerBinomialCoupling
theorem uniform (N m : ℕ) (np : 0<N) (mp : 0 < m) (p η : ℝ)
    (p0 : 0≤p) (p1 : p≤1) (ep : 0<η) (e4 : η≤1/8)
    (dense : m≤η*N*p^m) (entropy : (m+3:ℝ)*log N≤η^2*N*p^m/16) :
    ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤2/(N:ℝ)^2 ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ P : Finset (Finset (Fin N)),
      (P:Set (Finset (Fin N))).PairwiseDisjoint id → (∀ A∈P,A.card=m) →
      P.card*p^m≤8*η → Good P X (p^m) η := by
  classical
  let S := allEdges (Fin N)
  let t := η^2*N*p^m/16
  let pools := (univ:Finset (Fin N)).powersetCard m
  let families (j : ℕ) := (pools.powersetCard j).filter
    (fun P : Finset (Finset (Fin N)) => (P:Set (Finset (Fin N))).PairwiseDisjoint id ∧ P.card*p^m≤8*η)
  let bad (P : Finset (Finset (Fin N))) := S.powerset.filter (fun X => ¬Good P X (p^m) η)
  let bySize (j : ℕ) := (families j).biUnion bad
  let J := Icc 1 N
  have per (j) (P) (hp : P∈families j) : (∑ X∈bad P,wt S X p)≤2*exp (-(j*t)) := by
    obtain ⟨mem,dis,rare⟩ := mem_filter.mp hp
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp mem
    obtain ⟨F,sub,mass,good⟩ := fixed P m dis (fun A h => (mem_powersetCard.mp (inc h)).2) p η p0 p1 ep e4 dense rare
    have subBad : bad P⊆F := by
      intro X hx
      by_contra hf
      exact (mem_filter.mp hx).2 (good X (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hf⟩))
    rw [sz] at mass
    exact (sum_le_sum_of_subset_of_nonneg subBad (fun X _ _ => by dsimp [wt]; positivity)).trans mass
  have stage (j) (hj : j∈J) : (∑ X∈bySize j,wt S X p)≤2*exp (-3*log N) := by
    have bound := family_union S p p0 p1 (families j) bad _ (per j)
    have cnt : (families j).card≤N^(m*j) := (card_le_card (filter_subset ..)).trans (CommonNeighborEntropy.families N m j)
    have realCnt : ((families j).card:ℝ)≤(N:ℝ)^(m*j) := by exact_mod_cast cnt
    have ent := CommonNeighborEntropy.entropy N m j np (mem_Icc.mp hj).1 t entropy
    apply bound.trans
    nlinarith only [ent,mul_le_mul_of_nonneg_right realCnt (exp_pos (-(j*t))).le]
  have ground j : bySize j⊆S.powerset := biUnion_subset.mpr (fun _ _ => filter_subset ..)
  refine ⟨J.biUnion bySize,biUnion_subset.mpr (fun j _ => ground j),?_,?_⟩
  · apply (family_union S p p0 p1 J bySize _ stage).trans
    have cardJ : J.card=N := by simp [J]
    have pos : (0:ℝ)<N := Nat.cast_pos.mpr np
    rw [cardJ,show (-3*log (N:ℝ))= -(3*log (N:ℝ)) by ring,exp_neg,
      show exp (3*log (N:ℝ))=(N:ℝ)^3 by simpa [exp_log pos] using exp_nat_mul (log (N:ℝ)) 3]
    apply le_of_eq
    field_simp [pos.ne']
  · intro X hx P dis sz rare
    by_cases empty : P=∅
    · subst P
      simp [Good,CommonNeighborLaw.hits]
    have count : P.card*m=(P.biUnion id).card := by rw [card_biUnion dis]; exact (sum_const_nat sz).symm
    have lim : P.card≤N := (Nat.le_mul_of_pos_right _ mp).trans (count.le.trans (by simpa using card_le_univ (P.biUnion id)))
    have member : P∈families P.card := mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun A h => mem_powersetCard.mpr ⟨subset_univ _,sz _ h⟩,rfl⟩,dis,rare⟩
    by_contra notGood
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨P.card,mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr empty),lim⟩,
      mem_biUnion.mpr ⟨P,member,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,notGood⟩⟩⟩)

#print axioms uniform
end CommonNeighborUniform
