import contributions.Erdos559.CycleSeparatedLists

namespace CycleArmReservation
open Finset
variable {V : Type*} [DecidableEq V]
def places (h t : ℕ) := range (h+1) ∪ (range h).image (fun j => h+t+j)
theorem member {h t i : ℕ} (bound : i < 2*h+t) :
    i∈places h t ↔ i ≤ h ∨ h+t ≤ i := by
  constructor
  · intro hi
    rcases mem_union.mp hi with a|b
    · exact Or.inl (Nat.le_of_lt_succ (mem_range.mp a))
    · obtain ⟨j,_,rfl⟩ := mem_image.mp b; omega
  · rintro (a|b)
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_image.mpr ⟨i-(h+t),mem_range.mpr (by omega),by omega⟩)
theorem reserve (h t r : ℕ) (tp : 0 < t) (L : ℕ → Finset V)
    (size : ∀ i,i < 2*h+t → (2*h+2)*r≤(L i).card) :
    ∃ D : ℕ → Finset V,(∀ i,i < 2*h+t → D i⊆L i ∧ r≤(D i).card) ∧
      ∀ i,i < 2*h+t → ∀ j,j < 2*h+t → i≠j → (i ≤ h ∨ h+t ≤ i) → Disjoint (D i) (D j) := by
  classical
  let J := places h t
  have cap : J.card ≤ 2*h+1 := by
    have bound := card_union_le (range (h+1)) ((range h).image (fun j => h+t+j))
    have other := card_image_le (s:=range h) (f:=fun j => h+t+j)
    simp only [card_range] at bound other
    dsimp [J,places]; omega
  have inside (i) (hi : i∈J) : i < 2*h+t := by
    rcases mem_union.mp hi with low|high
    · have := mem_range.mp low; omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp high; have := mem_range.mp hj; omega
  have total (i) (hi : i < 2*h+t) : J.card*r+r≤(L i).card := by
    have less := Nat.mul_le_mul_right r cap
    have eq : (2*h+2)*r=(2*h+1)*r+r := by ring
    have s := size i hi
    omega
  obtain ⟨R,rows,sep,_,remains⟩ := CycleSeparatedLists.reserve J L r (fun i hi => by
    have := total i (inside i hi); omega)
  let D (i : ℕ) := if i∈J then R i else L i\J.biUnion R
  refine ⟨D,?_,?_⟩
  · intro i hi
    by_cases mem : i∈J
    · simpa [D,mem,(rows i mem).2] using (rows i mem).1
    · rw [show D i=L i\J.biUnion R by simp [D,mem]]
      refine ⟨sdiff_subset,?_⟩
      have := total i hi
      have := remains i
      omega
  · intro i hi j hj ne arm
    have a : i∈J := (member hi).mpr arm
    by_cases b : j∈J
    · simpa [D,a,b] using sep a b ne
    · rw [show D i=R i by simp [D,a],show D j=L j\J.biUnion R by simp [D,b]]
      exact disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨i,a,hx⟩))

#print axioms reserve
end CycleArmReservation
