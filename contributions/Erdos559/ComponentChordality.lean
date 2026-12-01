import contributions.Erdos559.ChordalityTreeBlowup
namespace ComponentChordality
open SimpleGraph LayerBoundaryDiameter Finset CycleBatchLift
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
open scoped Classical
theorem bounded (ell : ℕ) (h : BoundedCycles G ell) (C : G.ConnectedComponent) :
    BoundedCycles C.toSimpleGraph ell := by
  intro S l B edges
  let f := B.label.trans (Function.Embedding.subtype _)
  let D : Batch G (univ.image f) l := ⟨f,rfl,fun i j adj => B.induced i j adj⟩
  exact h _ l D edges

theorem degree (C : G.ConnectedComponent) (v : C) : C.toSimpleGraph.degree v ≤ G.degree v.val := by
  classical
  let f := Function.Embedding.subtype (fun w => w∈C.supp)
  have sub : (C.toSimpleGraph.neighborFinset v).map f ⊆ G.neighborFinset v.val := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
    exact (G.mem_neighborFinset ..).mpr ((C.toSimpleGraph.mem_neighborFinset ..).mp hu)
  simpa only [card_map,card_neighborFinset_eq_degree] using card_le_card sub
end ComponentChordality
