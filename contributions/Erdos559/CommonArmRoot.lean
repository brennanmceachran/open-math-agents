import contributions.Erdos559.RegularPathRows

namespace CommonArmRoot
open Finset SparseRamseySlicing
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem choose (A B C B' C' : Finset V) (ap : A.Nonempty) (bsub : B'⊆B) (csub : C'⊆C)
    (p ε d : ℝ) (dp : 0<d) (eps : ε<1/2) (gap : ε*p≤d/4)
    (rB : RegularPair G p ε A B) (rC : RegularPair G p ε A C)
    (dB : d≤(G.edgeDensity A B:ℝ)) (dC : d≤(G.edgeDensity A C:ℝ))
    (bsize : ε*B.card≤B'.card) (csize : ε*C.card≤C'.card) :
    ∃ a∈A,d/2*B'.card≤(B'.filter (G.Adj a)).card ∧ d/2*C'.card≤(C'.filter (G.Adj a)).card := by
  obtain ⟨L,ls,lo,lb⟩ := RegularPathRows.clean G A B B' bsub p ε d dp gap rB dB bsize
  obtain ⟨R,rs,ro,rb⟩ := RegularPathRows.clean G A C C' csub p ε d dp gap rC dC csize
  have many : (A.card:ℝ)<L.card+(R.card:ℝ) := by
    have adj := mul_lt_mul_of_pos_right eps (Nat.cast_pos.mpr (card_pos.mpr ap) : (0:ℝ)<A.card)
    nlinarith only [adj,lo,ro]
  have inter : (L∩R).Nonempty := by
    by_contra none
    have empty : L∩R=∅ := not_nonempty_iff_eq_empty.mp none
    have bound := card_le_card (union_subset ls rs)
    have id := card_union_add_card_inter L R
    rw [empty,card_empty,add_zero] at id
    have sub : L.card+R.card≤A.card := id ▸ bound
    exact (not_lt_of_ge (show (L.card:ℝ)+R.card≤A.card by exact_mod_cast sub)) many
  obtain ⟨a,ha⟩ := inter
  obtain ⟨hl,hr⟩ := mem_inter.mp ha
  exact ⟨a,ls hl,lb a hl,rb a hr⟩

#print axioms choose
end CommonArmRoot
