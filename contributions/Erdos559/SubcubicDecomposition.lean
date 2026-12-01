import contributions.Erdos559.ChordalityDecomposition
import contributions.Erdos559.InducedCyclePeeling
namespace SubcubicDecomposition
open SimpleGraph Finset InducedCyclePeeling LayerBoundaryDiameter
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- An explicit core and ordered induced cycles for every finite subcubic graph.
The core embeds in a blow-up of a bounded-degree tree and each later vertex
has at most one neighbor in all previous layers. -/
theorem decompose (ell : ℕ) (el : 3 ≤ ell) (deg : ∀ v,G.degree v ≤ 3) :
    let k := 4^(ell+2)
    ∃ core : Finset V,Layers G ell core univ ∧ BoundedCycles (G.induce (core:Set V)) ell ∧
      ∃ t ≤ max 1 core.card,∃ Q : SimpleGraph (Fin t),Q.IsTree ∧ (∀ x,Q.degree x ≤ 3*k+2) ∧
        ∃ f : core ↪ Fin t × Fin k,∀ v w : core,G.Adj v.val w.val →
          (TreeStrongProduct.blowup Q k).Adj (f v) (f w) := by
  classical
  obtain ⟨core,_,cap,layers⟩ := peel G ell el deg univ
  let H := G.induce (core:Set V)
  have bound (x : core) : H.degree x ≤ 3 := by
    let emb := Function.Embedding.subtype (fun v => v∈core)
    have sub : (H.neighborFinset x).map emb ⊆ G.neighborFinset x.val := by
      intro y hy
      obtain ⟨v,h,rfl⟩ := mem_map.mp hy
      exact (G.mem_neighborFinset ..).mpr ((H.mem_neighborFinset ..).mp h)
    have hx := (card_le_card sub).trans (deg x.val)
    simpa only [card_map,card_neighborFinset_eq_degree] using hx
  obtain ⟨t,small,Q,tree,degs,embed⟩ := ChordalityDecomposition.allGraphs H ell 3 cap bound
  exact ⟨core,layers,cap,t,small.trans_eq (congrArg (max 1) (Fintype.card_coe core)),Q,tree,
    fun x => by simpa only [Nat.mul_comm 3] using degs x,embed⟩
end SubcubicDecomposition
