import contributions.Erdos559.Matching.HadwigerLean.Hypergraph.Indexed
import Mathlib

namespace SteinerColorAux
open Finset HadwigerLean
variable {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset (Finset V)) (k : ℕ)

/-- One resource per original block and one resource per vertex/color pair.
A matching of assignments uses each block once and has no collision within a color. -/
def aux : IndexedHypergraph (Y ⊕ (V × Fin k)) (Y × Fin k) where
  vertices := univ
  edges := univ
  edge z := ({z.1} : Finset Y).disjSum (z.1.val ×ˢ {z.2})
  edge_subset := fun _ _ => subset_univ _

theorem uniform (C : ℕ) (size : ∀ B∈Y, B.card=C) : (aux Y k).IsUniform (C+1) := by
  intro z _
  simp [aux,card_disjSum,size _ z.1.property,Nat.add_comm]

theorem left_degree (B : Y) : (aux Y k).degree (.inl B)=k := by
  classical
  have eqv : (univ.filter (fun z : Y × Fin k => Sum.inl B∈(aux Y k).edge z)) = ({B} : Finset Y) ×ˢ univ := by
    ext ⟨b,c⟩; simp only [mem_filter,mem_univ,true_and,aux,inl_mem_disjSum,mem_singleton,mem_product,and_true]; exact eq_comm
  unfold IndexedHypergraph.degree
  change (univ.filter _).card=_
  rw [eqv]; simp

theorem right_degree (x : V) (c : Fin k) :
    (aux Y k).degree (.inr (x,c))=(Y.filter (fun B => x∈B)).card := by
  classical
  let F := (univ : Finset Y).filter (fun B => x∈B.val)
  have eqv : (univ.filter (fun z : Y × Fin k => Sum.inr (x,c)∈(aux Y k).edge z))= F ×ˢ {c} := by
    ext ⟨b,i⟩; simp only [mem_filter,mem_univ,true_and,aux,inr_mem_disjSum,mem_product,mem_singleton,F]; rw [eq_comm (a:=i)]
  have proj : F.image Subtype.val = Y.filter (fun B => x∈B) := by
    ext B
    simp only [F,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨b,h,rfl⟩; exact ⟨b.property,h⟩
    · rintro ⟨hb,hx⟩; exact ⟨⟨B,hb⟩,hx,rfl⟩
  unfold IndexedHypergraph.degree
  change (univ.filter _).card=_
  rw [eqv,←proj,card_image_of_injective _ Subtype.val_injective]; simp
#print axioms right_degree
end SteinerColorAux
