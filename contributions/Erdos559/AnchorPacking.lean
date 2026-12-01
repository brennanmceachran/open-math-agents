import Mathlib

namespace AnchorPacking
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- Thin a family of bounded-size anchor sets of bounded vertex multiplicity
to pairwise disjoint sets. Uses indices, so repeated anchor sets are allowed. -/
theorem pack (S : Finset I) (A : I → Finset V) (w d : ℕ)
    (size : ∀ i∈S,(A i).card≤w)
    (mult : ∀ x,(S.filter (fun i => x∈A i)).card≤d)
    (nonempty : ∀ i∈S,(A i).Nonempty) :
    ∃ T⊆S,(T:Set I).PairwiseDisjoint A ∧ S.card≤T.card*(w*d) := by
  classical
  let F := S.powerset.filter (fun T : Finset I => (T:Set I).PairwiseDisjoint A)
  have emp : ∅∈F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨T,ht,maximal⟩ := F.exists_max_image card ⟨_,emp⟩
  obtain ⟨htS,dis⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp htS
  have cover : S⊆T.biUnion (fun i => (A i).biUnion (fun x => S.filter (fun j => x∈A j))) := by
    intro j hj
    by_contra missed
    have dj (i : I) (hi : i∈T) : Disjoint (A j) (A i) := by
      apply disjoint_left.mpr
      intro x xj xi
      exact missed (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨x,xi,mem_filter.mpr ⟨hj,xj⟩⟩⟩)
    have fresh : j∉T := by
      intro ht
      obtain ⟨x,hx⟩ := nonempty j hj
      exact disjoint_left.mp (dj j ht) hx hx
    have larger : insert j T∈F := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hj sub),?_⟩
      intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|ha
      · exact dj _ ((mem_insert.mp hb).resolve_left ne.symm)
      · have aT : a∈T := ha
        rcases mem_insert.mp hb with rfl|hb
        · exact (dj _ aT).symm
        · exact dis aT hb ne
    have bad := maximal _ larger
    rw [card_insert_of_notMem fresh] at bad
    omega
  refine ⟨T,sub,dis,(card_le_card cover).trans (card_biUnion_le.trans ?_)⟩
  calc _ ≤ ∑ _i∈T,w*d := by
          apply sum_le_sum
          intro i hi
          apply card_biUnion_le.trans
          apply (sum_le_sum (fun x _ => mult x)).trans
          simpa using Nat.mul_le_mul_right d (size _ (sub hi))
       _ = _ := by simp

#print axioms pack
end AnchorPacking
