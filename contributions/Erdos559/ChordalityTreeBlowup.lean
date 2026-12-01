import contributions.Erdos559.LayerBoundaryDiameter
import contributions.Erdos559.LayerComponentDegree
import contributions.Erdos559.BoundedDiameterBag
import contributions.Erdos559.BoundedFiberBlowup
namespace ChordalityTreeBlowup
open SimpleGraph Finset LayerComponents LayerComponentTree LayerComponentDegree LayerBoundaryDiameter
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite connected graph of bounded degree and bounded induced cycle
length embeds into an explicitly bounded clique blow-up of a bounded-degree
tree. Its tree has no more vertices than the original graph. -/
theorem connected (conn : G.Connected) (root : V) (ell d : ℕ) (bounded : BoundedCycles G ell)
    (deg : ∀ v,G.degree v ≤ d) :
    let W := Node G (G.dist root)
    let T := tree G (G.dist root) root (BreadthFirstLayers.parent G conn root)
    let k := (d+1)^(ell+2)
    T.IsTree ∧ Fintype.card W ≤ Fintype.card V ∧ (∀ x,T.degree x ≤ k*d) ∧
      ∃ f : V ↪ W × Fin k,∀ v w,G.Adj v w → (TreeStrongProduct.blowup T k).Adj (f v) (f w) := by
  classical
  let h := G.dist root
  let p := BreadthFirstLayers.parent G conn root
  let k := (d+1)^(ell+2)
  have spec := BreadthFirstLayers.spec G conn root
  have bound (x : Node G h) : (bag G h x).card ≤ k := by
    apply BoundedDiameterBag.bag G d (ell+2) deg _ x.out
    intro v hv
    have eq : owner G h v=x := (mem_filter.mp hv).2
    exact ⟨conn _ _,bag_diameter G conn root ell bounded x.out v (x.out_eq.trans eq.symm)⟩
  refine ⟨isTree G h root p spec,Fintype.card_le_of_surjective (owner G h) (fun x => ⟨x.out,x.out_eq⟩),
    LayerComponentDegree.bound G h root p spec d k deg bound,?_⟩
  exact BoundedFiberBlowup.embed G (tree G h root p) k (owner G h) (bag G h)
    (fun v => mem_filter.mpr ⟨mem_univ _,rfl⟩) bound (fun _ _ => BreadthFirstLayers.edge G conn root)
end ChordalityTreeBlowup
