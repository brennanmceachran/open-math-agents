import contributions.Erdos559.BinomialLargeCuts
namespace DisjointCutEdges
open Finset SteinerBinomialCoupling BinomialLargeCuts
variable {N : ℕ}
abbrev pairOf (e : Fin N × Fin N) : Finset (Fin N) := {e.1,e.2}

theorem faithful (A B : Finset (Fin N)) (dis : Disjoint A B) :
    Set.InjOn (pairOf (N:=N)) (↑(A ×ˢ B) : Set (Fin N × Fin N)) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨hc,hd⟩ := mem_product.mp k
  change ({a,b}:Finset (Fin N))={c,d} at eq
  have aIn : a∈({c,d}:Finset (Fin N)) := eq ▸ mem_insert_self ..
  have bIn : b∈({c,d}:Finset (Fin N)) := by change ({a,b}:Finset _)={c,d} at eq; rw [←eq]; simp
  simp only [mem_insert,mem_singleton] at aIn bIn
  exact Prod.ext (aIn.resolve_right (fun e => disjoint_left.mp dis ha (e ▸ hd)))
    (bIn.resolve_left (fun e => disjoint_left.mp dis (e ▸ hc) hb))

theorem image_eq (A B : Finset (Fin N)) (dis : Disjoint A B) : cross A B=(A ×ˢ B).image pairOf := by
  unfold cross
  apply inter_eq_right.mpr
  intro e he
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have ne : a≠b := fun eq => disjoint_left.mp dis ha (eq ▸ hb)
  exact mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩

theorem size (A B : Finset (Fin N)) (dis : Disjoint A B) : (cross A B).card=A.card*B.card := by
  rw [image_eq A B dis,card_image_of_injOn (faithful A B dis),card_product]

theorem observed (X : Finset (Finset (Fin N))) (A B : Finset (Fin N)) (dis : Disjoint A B) :
    (X∩cross A B).card=(((A ×ˢ B).filter (fun z => pairOf z∈X))).card := by
  rw [image_eq A B dis]
  have iden : X∩(A ×ˢ B).image pairOf=(((A ×ˢ B).filter (fun z => pairOf z∈X)).image pairOf) := by
    ext e; simp only [mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨xe,z,hz,rfl⟩; exact ⟨z,⟨hz,xe⟩,rfl⟩
    · rintro ⟨z,⟨hz,xe⟩,rfl⟩; exact ⟨xe,z,hz,rfl⟩
  rw [iden,card_image_of_injOn ((faithful A B dis).mono (filter_subset ..))]
end DisjointCutEdges
