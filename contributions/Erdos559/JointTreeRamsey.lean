import contributions.Erdos559.ExpanderTreeEmbedding

namespace JointTreeRamsey
open Finset JointExpander
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]

/-- Any large joint set contains an actual copy of the given bounded-degree tree. -/
theorem embed (U : Finset V) (s d : ℕ) (tree : T.IsTree) (degree : ∀ a,T.degree a≤d)
    (size : 2*(Fintype.card W-1)+1 ≤ s) (room : (2*(d+2)+2)*s≤U.card)
    (joint : Joint G U s) :
    ∃ f : W ↪ V, (∀ a,f a∈U) ∧ ∀ a b,T.Adj a b → G.Adj (f a) (f b) := by
  have sp : 0<s := by omega
  obtain ⟨B,bu,small,xp⟩ := of_joint G U s (d+1) sp (by simpa [Nat.add_assoc] using room) joint
  have non : (U\B).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset bu]
    have := Nat.le_mul_of_pos_left s (show 0<2*(d+2)+2 by omega)
    omega
  obtain ⟨f,inside,edges⟩ := ExpanderTreeEmbedding.embed G _ s d non xp T tree degree size
  exact ⟨f,fun a => (mem_sdiff.mp (inside a)).1,edges⟩

/-- A missing tree forces an anticomplete pair of prescribed size. -/
theorem split (U : Finset V) (s d : ℕ) (tree : T.IsTree) (degree : ∀ a,T.degree a≤d)
    (size : 2*(Fintype.card W-1)+1 ≤ s) (room : (2*(d+2)+2)*s≤U.card)
    (absent : ¬∃ f : W ↪ V, (∀ a,f a∈U) ∧ ∀ a b,T.Adj a b → G.Adj (f a) (f b)) :
    ∃ A⊆U, ∃ B⊆U, Disjoint A B ∧ s≤A.card ∧ s≤B.card ∧ ∀ a∈A,∀ b∈B,¬G.Adj a b := by
  have fail : ¬Joint G U s := fun h => absent (embed G T U s d tree degree size room h)
  unfold Joint at fail
  push_neg at fail
  exact fail

#print axioms split
end JointTreeRamsey
