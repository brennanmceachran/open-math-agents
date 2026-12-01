import contributions.Erdos559.CommonNeighborGeometry
import contributions.Erdos559.BinomialBlockLaw

namespace CommonNeighborLaw
open Finset SteinerBinomialCoupling CommonNeighborGeometry SteinerMarginals BinomialProjection BinomialBlockLaw
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def hits (G : SimpleGraph V) (P : Finset (Finset V)) (B : Finset V) : Finset V := by
  classical
  exact B.filter (fun x => ∃ A∈P,∀ a∈A,G.Adj a x)

theorem law (P : Finset (Finset V)) (B : Finset V) (m : ℕ)
    (dis : (P:Set (Finset V)).PairwiseDisjoint id) (outside : ∀ A∈P,Disjoint A B)
    (size : ∀ A∈P,A.card=m) (p : ℝ) :
    Law (allEdges V) p B (1-(1-p^m)^P.card) (fun X => hits (graph X) P B) := by
  classical
  obtain ⟨inside,sep,sz⟩ := separate P B dis outside m size
  have first := BinomialBlockLaw.all (allEdges V) (P ×ˢ B) spokes m inside (by simpa using sep) sz p
  let col (x : V) := P ×ˢ ({x}:Finset V)
  have cin (x : V) (hx : x∈B) : col x⊆P ×ˢ B := product_subset_product_right (singleton_subset_iff.mpr hx)
  have cdis : (B:Set V).PairwiseDisjoint col := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro t ht ht'
    exact ne ((mem_singleton.mp (mem_product.mp ht).2).symm.trans (mem_singleton.mp (mem_product.mp ht').2))
  have cs (x : V) (_ : x∈B) : (col x).card=P.card := by simp [col]
  have second := BinomialBlockLaw.some (P ×ˢ B) B col P.card cin cdis cs (p^m)
  apply congr_law (first.comp second)
  intro X _
  ext x
  simp only [Function.comp_apply,active,hits,mem_filter]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨⟨A,y⟩,h⟩
    obtain ⟨on,hcol⟩ := mem_inter.mp h
    obtain ⟨pa,sp⟩ := mem_filter.mp on
    obtain ⟨ha,hy⟩ := mem_product.mp hcol
    have xy : y=x := mem_singleton.mp hy
    subst y
    refine ⟨A,ha,?_⟩
    intro a aa
    exact ⟨fun eq => disjoint_left.mp (outside _ ha) aa (eq ▸ hx),sp (mem_image_of_mem _ aa)⟩
  · rintro ⟨A,ha,nbr⟩
    refine ⟨(A,x),mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hx⟩,?_⟩,
      mem_product.mpr ⟨ha,mem_singleton_self _⟩⟩⟩
    rintro e he
    obtain ⟨a,aa,rfl⟩ := mem_image.mp he
    exact (nbr a aa).2

#print axioms law
end CommonNeighborLaw
