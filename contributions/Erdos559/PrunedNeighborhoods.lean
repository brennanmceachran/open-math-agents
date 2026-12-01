import Mathlib

namespace PrunedNeighborhoods
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
/-- A bound on common-neighborhood overlap survives arbitrary deletions. -/
theorem union_lower (S : Finset I) (A B : I → Finset V) (sub : ∀ i∈S,B i⊆A i)
    (u h g : ℝ) (large : u*S.card≤(S.biUnion A).card)
    (upper : ∀ i∈S,((A i).card:ℝ)≤h) (keep : ∀ i∈S,g≤(B i).card) :
    (u-h+g)*S.card≤(S.biUnion B).card := by
  classical
  let D (i : I) := A i\B i
  have inc : S.biUnion A⊆S.biUnion B ∪ S.biUnion D := by
    intro x hx
    obtain ⟨i,hi,xa⟩ := mem_biUnion.mp hx
    by_cases xb : x∈B i
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,xb⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨xa,xb⟩⟩)
  have loss (i) (hi : i∈S) : ((D i).card:ℝ)≤h-g := by
    have eq : (D i).card+(B i).card=(A i).card := by
      dsimp only [D]
      rw [card_sdiff_of_subset (sub _ hi),Nat.sub_add_cancel (card_le_card (sub _ hi))]
    have eq' : ((D i).card:ℝ)+(B i).card=(A i).card := by exact_mod_cast eq
    linarith only [eq',upper i hi,keep i hi]
  have all := (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have bound : ((S.biUnion A).card:ℝ)≤((S.biUnion B).card:ℝ)+∑ i∈S,((D i).card:ℝ) := by exact_mod_cast all
  have sumLoss := sum_le_sum loss
  simp only [sum_const,nsmul_eq_mul] at sumLoss
  nlinarith only [large,bound,sumLoss]

#print axioms union_lower
end PrunedNeighborhoods
