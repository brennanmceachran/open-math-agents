import contributions.Erdos559.LayerComponents
namespace LayerComponentTree
open LayerComponents SimpleGraph
variable {V : Type*} (G : SimpleGraph V) (height : V → ℕ) (root : V) (parent : V → V)
noncomputable def up (x : Node G height) : Node G height := owner G height (parent x.out)
noncomputable def depth (x : Node G height) := height x.out
theorem depth_owner (v : V) : depth G height (owner G height v)=height v :=
  ((same G height).mp (Quotient.out_eq _)).1

variable (parentSpec : ∀ v,v≠root → G.Adj (parent v) v ∧ height (parent v)+1=height v)
include parentSpec in
theorem down (x : Node G height) (ne : x≠owner G height root) :
    depth G height (up G height parent x)+1=depth G height x := by
  have nx : x.out≠root := fun h => ne (x.out_eq.symm.trans (congrArg (owner G height) h))
  exact (congrArg (·+1) (depth_owner G height (parent x.out))).trans (parentSpec _ nx).2

noncomputable def tree := ParentTreeGraph.graph (owner G height root) (up G height parent)
noncomputable instance : DecidableRel (tree G height root parent).Adj := Classical.decRel _

include parentSpec in
theorem isTree [Fintype (Node G height)] : (tree G height root parent).IsTree := by
  classical
  apply ParentTreeGraph.tree _ _ (depth G height)
  intro x nx
  have h := down G height root parent parentSpec x nx
  omega

include parentSpec in
theorem crossing {v w : V} (e : G.Adj v w) (hd : height v+1=height w) (base : height root=0) :
    (tree G height root parent).Adj (owner G height v) (owner G height w) := by
  have nw : owner G height w≠owner G height root := fun h => by have := ((same G height).mp h).1; omega
  have neq : owner G height v≠owner G height w := fun h => by have := ((same G height).mp h).1; omega
  let x := owner G height w
  have nx : x.out≠root := fun h => nw (x.out_eq.symm.trans (congrArg (owner G height) h))
  obtain ⟨adj,level⟩ := parentSpec x.out nx
  exact ⟨neq,Or.inr ⟨nw,predecessors G height (v:=x.out) (w:=w) x.out_eq adj e level hd⟩⟩

include parentSpec in
theorem respects (base : height root=0) (lipschitz : ∀ v w,G.Adj v w → height v ≤ height w+1)
    {v w : V} (e : G.Adj v w) : owner G height v=owner G height w ∨
    (tree G height root parent).Adj (owner G height v) (owner G height w) := by
  rcases lt_trichotomy (height v) (height w) with h|h|h
  · exact Or.inr (crossing G height root parent parentSpec e (by have := lipschitz _ _ e.symm; omega) base)
  · exact Or.inl ((same G height).mpr ⟨h,single G height e le_rfl h.le⟩)
  · exact Or.inr (crossing G height root parent parentSpec e.symm (by have := lipschitz _ _ e; omega) base).symm
end LayerComponentTree
