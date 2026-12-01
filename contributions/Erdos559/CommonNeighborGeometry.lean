import contributions.Erdos559.SteinerBinomialCoupling

namespace CommonNeighborGeometry
open Finset SteinerBinomialCoupling
variable {V : Type*} [Fintype V] [DecidableEq V]
def spokes (z : Finset V × V) : Finset (Finset V) :=
  z.1.image (fun a => {a,z.2})

theorem separate (P : Finset (Finset V)) (B : Finset V)
    (dis : (P:Set (Finset V)).PairwiseDisjoint id) (outside : ∀ A∈P,Disjoint A B)
    (m : ℕ) (size : ∀ A∈P,A.card=m) :
    (∀ z∈P ×ˢ B,spokes z⊆allEdges V) ∧
    ((P ×ˢ B):Set (Finset V × V)).PairwiseDisjoint spokes ∧
    ∀ z∈P ×ˢ B,(spokes z).card=m := by
  classical
  have coord {a b x y : V} {A C : Finset V} (hA : A∈P) (hC : C∈P) (ha : a∈A)
      (hb : b∈C) (hx : x∈B) (hy : y∈B) (eq : ({a,x}:Finset V)={b,y}) : a=b ∧ x=y := by
    have h1 : a∈({b,y}:Finset V) := eq ▸ mem_insert_self ..
    have h2 : x∈({b,y}:Finset V) := by rw [←eq]; simp
    simp only [mem_insert,mem_singleton] at h1 h2
    exact ⟨h1.resolve_right (fun h => disjoint_left.mp (outside A hA) ha (h ▸ hy)),
      h2.resolve_left (fun h => disjoint_left.mp (outside C hC) hb (h ▸ hx))⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨A,x⟩ hz e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have ne : a≠x := fun h => disjoint_left.mp (outside _ (mem_product.mp hz).1) ha (h ▸ (mem_product.mp hz).2)
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩
  · rintro ⟨A,x⟩ hx ⟨C,y⟩ hy ne
    apply disjoint_left.mpr
    intro e eA eC
    obtain ⟨a,ha,rfl⟩ := mem_image.mp eA
    obtain ⟨b,hb,eq⟩ := mem_image.mp eC
    obtain ⟨pa,xb⟩ := hx
    obtain ⟨pc,yb⟩ := hy
    obtain ⟨ab,xy⟩ := coord pa pc ha hb xb yb eq.symm
    have ac : A=C := by
      by_contra diff
      exact disjoint_left.mp (dis pa pc diff) ha (ab ▸ hb)
    exact ne (Prod.ext ac xy)
  · rintro ⟨A,x⟩ hz
    obtain ⟨pa,xb⟩ := mem_product.mp hz
    rw [spokes,card_image_of_injOn,size _ pa]
    intro a ha b hb eq
    exact (coord pa pa ha hb xb xb eq).1

#print axioms separate
end CommonNeighborGeometry
