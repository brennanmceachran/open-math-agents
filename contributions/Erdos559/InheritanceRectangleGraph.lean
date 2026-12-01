import contributions.Erdos559.DisjointCutEdges
import contributions.Erdos559.SparseRegularCells
namespace InheritanceRectangleGraph
open Finset SteinerBinomialCoupling DisjointCutEdges BinomialLargeCuts SparseRamseySlicing
open scoped Classical
variable {N : ℕ}
def encode (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) :=
  (G.interedges A B).image pairOf

theorem subset (X : Finset (Finset (Fin N))) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (sg : G≤graph X) (A B : Finset (Fin N)) (dis : Disjoint A B) : encode G A B⊆X∩cross A B := by
  rw [image_eq A B dis]
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  obtain ⟨za,zb,adj⟩ := G.mem_interedges_iff.mp hz
  exact mem_inter.mpr ⟨(sg adj).2,mem_image_of_mem _ (mem_product.mpr ⟨za,zb⟩)⟩

theorem local_adj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) (dis : Disjoint A B)
    (x) (hx : x∈A) (y) (hy : y∈B) : (graph (encode G A B)).Adj x y ↔ G.Adj x y := by
  constructor
  · rintro ⟨_,he⟩
    obtain ⟨z,hz,eq⟩ := mem_image.mp he
    obtain ⟨za,zb,adj⟩ := G.mem_interedges_iff.mp hz
    have eq' : z=(x,y) := faithful A B dis (mem_product.mpr ⟨za,zb⟩) (mem_product.mpr ⟨hx,hy⟩) eq
    rw [eq'] at adj; exact adj
  · intro adj
    exact ⟨adj.ne,mem_image.mpr ⟨(x,y),G.mem_interedges_iff.mpr ⟨hx,hy,adj⟩,rfl⟩⟩

theorem density {H G : SimpleGraph (Fin N)} [DecidableRel H.Adj] [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (agree : ∀ x∈A,∀ y∈B,H.Adj x y ↔ G.Adj x y)
    {X Y} (xa : X⊆A) (yb : Y⊆B) : H.edgeDensity X Y=G.edgeDensity X Y := by
  have same : H.interedges X Y=G.interedges X Y := by
    ext z
    rw [H.mem_interedges_iff,G.mem_interedges_iff]
    exact ⟨fun h => ⟨h.1,h.2.1,(agree _ (xa h.1) _ (yb h.2.1)).mp h.2.2⟩,
      fun h => ⟨h.1,h.2.1,(agree _ (xa h.1) _ (yb h.2.1)).mpr h.2.2⟩⟩
  rw [H.edgeDensity_def,G.edgeDensity_def,same]

theorem regular {H G : SimpleGraph (Fin N)} [DecidableRel H.Adj] [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (agree : ∀ x∈A,∀ y∈B,H.Adj x y ↔ G.Adj x y)
    {X Y} (xa : X⊆A) (yb : Y⊆B) (p e : ℝ) : RegularPair H p e X Y ↔ RegularPair G p e X Y := by
  unfold RegularPair
  simp only [density agree xa yb]
  constructor <;> intro h D dx F fy dl fl
  · simpa only [density agree (dx.trans xa) (fy.trans yb)] using h D dx F fy dl fl
  · simpa only [density agree (dx.trans xa) (fy.trans yb)] using h D dx F fy dl fl

end InheritanceRectangleGraph
