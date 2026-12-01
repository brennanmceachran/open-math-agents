import Mathlib

namespace ParentTreeGraph
open Finset
variable {W : Type*} [DecidableEq W] (root : W) (p : W → W)

def graph : SimpleGraph W where
  Adj a b := a≠b ∧ ((a≠root ∧ p a=b) ∨ (b≠root ∧ p b=a))
  symm := ⟨fun _ _ ⟨ne,h⟩ => ⟨ne.symm,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (graph root p).Adj := Classical.decRel _

theorem tree [Fintype W] (depth : W → ℕ) (less : ∀ a,a≠root → depth (p a)<depth a) :
    (graph root p).IsTree := by
  classical
  let G := graph root p
  have reach (v : W) : G.Reachable root v := by
    induction v using (measure depth).wf.induction with
    | h v ih =>
      by_cases eq : v=root
      · subst v; exact SimpleGraph.Reachable.rfl
      · have lt := less v eq
        have ne : p v≠v := fun e => by rw [e] at lt; omega
        have edge : G.Adj (p v) v := ⟨ne,Or.inr ⟨eq,rfl⟩⟩
        exact (ih (p v) lt).trans edge.reachable
  have : Nonempty W := ⟨root⟩
  have conn : G.Connected := ⟨fun a b => (reach a).symm.trans (reach b)⟩
  have subset : G.edgeFinset ⊆ (univ.erase root).image (fun a => s(a,p a)) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have adj : G.Adj a b := (SimpleGraph.mem_edgeFinset.mp he)
      obtain ⟨_,h⟩ := adj
      rcases h with ⟨a0,go⟩|⟨b0,go⟩
      · exact mem_image.mpr ⟨a,mem_erase.mpr ⟨a0,mem_univ _⟩,by rw [go]⟩
      · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨b0,mem_univ _⟩,by rw [go,Sym2.eq_swap]⟩
  have upper := (card_le_card subset).trans card_image_le
  have cert := card_erase_add_one (mem_univ root)
  have lower := conn.card_vert_le_card_edgeSet_add_one
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  change Nat.card G.edgeSet + 1 = Nat.card W
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card] at lower
  rw [card_univ] at cert
  omega

#print axioms tree
end ParentTreeGraph
