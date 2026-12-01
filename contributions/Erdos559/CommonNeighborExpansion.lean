import contributions.Erdos559.CommonNeighborRetention
import contributions.Erdos559.AnchorPacking

namespace CommonNeighborExpansion
open Finset CommonNeighborFixed CommonNeighborLaw SteinerBinomialCoupling
/-- If each saturated embedding request has at least g available common
neighbors in the preceding bucket, that bucket must contain this many vertices.
The requests may repeat either anchor, subject to the stated multiplicity. -/
theorem bucket {N : ℕ} {I : Type*} [DecidableEq I] (S : Finset I)
    (A L : I → Finset (Fin N)) (B : Finset (Fin N)) (X : Finset (Finset (Fin N)))
    (m d : ℕ) (mp : 0 < m) (r η g : ℝ) (r0 : 0≤r)
    (hit : ∀ P : Finset (Finset (Fin N)),(P:Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ a∈P,a.card=m) → P.card*r≤8*η → Good P X r η)
    (sz : ∀ i∈S,(A i).card=m) (mult : ∀ x,(S.filter (fun i => x∈A i)).card≤d)
    (rare : S.card*r≤8*η) (sub : ∀ i∈S,L i⊆hits (graph X) {A i} univ)
    (busy : ∀ i∈S,L i⊆B) (room : ∀ i∈S,g≤(L i).card)
    (positive : 0≤g-16*η*(r*N)) :
    (g-16*η*(r*N))*S.card≤(m*d:ℕ)*(B.card:ℝ) := by
  classical
  obtain ⟨T,ts,dis,lim⟩ := AnchorPacking.pack S A m d (fun i h => (sz i h).le) mult
    (fun i h => card_pos.mp (by rw [sz i h]; exact mp))
  let P := T.image A
  have inj : Set.InjOn A (T:Set I) := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A i).card by rw [sz i (ts hi)]; exact mp)
    exact disjoint_left.mp (dis hi hj ne) hx (eq ▸ hx)
  have count : P.card=T.card := card_image_of_injOn inj
  have pair : (P:Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact dis hi hj (fun h => ne (congrArg A h))
  have pick (a : Finset (Fin N)) (ha : a∈P) : ∃ i∈T,A i=a := mem_image.mp ha
  let f (a : Finset (Fin N)) := if h : a∈P then L (Classical.choose (pick a h)) else ∅
  have spec (a) (ha : a∈P) : ∃ i∈S,A i=a ∧ f a=L i := by
    obtain ⟨hi,eq⟩ := Classical.choose_spec (pick a ha)
    exact ⟨_,ts hi,eq,by simp [f,ha]⟩
  have small : P.card*r≤8*η := by
    rw [count]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ts)) r0).trans rare
  have retain := CommonNeighborRetention.retained X m r η g r0 hit P pair
    (by intro a ha; obtain ⟨i,h,rfl,_⟩ := spec a ha; exact sz i h) small f
    (by intro a ha; obtain ⟨i,h,rfl,e⟩ := spec a ha; rw [e]; exact sub i h)
    (by intro a ha; obtain ⟨i,h,rfl,e⟩ := spec a ha; rw [e]; exact room i h)
  have inc : P.biUnion f⊆B := by
    apply biUnion_subset.mpr
    intro a ha
    obtain ⟨i,h,_,eq⟩ := spec a ha
    exact eq ▸ busy i h
  rw [count] at retain
  have leB := retain.trans (Nat.cast_le.mpr (card_le_card inc))
  have cnt : (S.card:ℝ)≤T.card*((m*d:ℕ):ℝ) := by exact_mod_cast lim
  nlinarith only [mul_le_mul_of_nonneg_left cnt positive,mul_le_mul_of_nonneg_right leB (Nat.cast_nonneg (α:=ℝ) (m*d))]

#print axioms bucket
end CommonNeighborExpansion
