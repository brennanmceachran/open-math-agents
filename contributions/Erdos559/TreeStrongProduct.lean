import Mathlib

namespace TreeStrongProduct
open Finset
variable {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]

def blowup (k : ℕ) : SimpleGraph (W × Fin k) where
  Adj a b := a≠b ∧ (a.1=b.1 ∨ T.Adj a.1 b.1)
  symm := ⟨fun _ _ ⟨ne,h⟩ => ⟨ne.symm,h.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k : ℕ) : DecidableRel (blowup T k).Adj := fun a b =>
  inferInstanceAs (Decidable (a≠b ∧ (a.1=b.1 ∨ T.Adj a.1 b.1)))

theorem degree (k d : ℕ) (deg : ∀ w,T.degree w≤d) (a : W × Fin k) :
    (blowup T k).degree a≤(d+1)*k := by
  have sub : (blowup T k).neighborFinset a⊆(insert a.1 (T.neighborFinset a.1)) ×ˢ univ := by
    intro b hb
    obtain ⟨_,h⟩ := ((blowup T k).mem_neighborFinset ..).mp hb
    exact mem_product.mpr ⟨mem_insert.mpr (h.imp Eq.symm ((T.mem_neighborFinset ..).mpr)),mem_univ _⟩
  have raw := card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree,card_product,card_univ,Fintype.card_fin] at raw
  apply raw.trans
  apply Nat.mul_le_mul_right
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((T.card_neighborFinset_eq_degree _).le.trans (deg _)) 1)

#print axioms degree
end TreeStrongProduct
