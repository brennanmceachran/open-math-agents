import contributions.Erdos559.LayerComponentTree
namespace LayerComponentDegree
open LayerComponents LayerComponentTree SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (height : V → ℕ) (root : V) (parent : V → V)
    (parentSpec : ∀ v,v≠root → G.Adj (parent v) v ∧ height (parent v)+1=height v)
open scoped Classical

include parentSpec in
theorem witness {x y : Node G height} (e : (tree G height root parent).Adj x y) :
    ∃ a b,owner G height a=x ∧ owner G height b=y ∧ G.Adj a b := by
  have edge (z : Node G height) (nz : z≠owner G height root) :
      G.Adj (parent z.out) z.out := (parentSpec _ (fun h => nz (z.out_eq.symm.trans (congrArg (owner G height) h)))).1
  rcases e.2 with ⟨nx,h⟩|⟨ny,h⟩
  · exact ⟨x.out,parent x.out,x.out_eq,h,(edge x nx).symm⟩
  · exact ⟨parent y.out,y.out,h,y.out_eq,edge y ny⟩

noncomputable def bag (x : Node G height) := univ.filter (fun v => owner G height v=x)

include parentSpec in
theorem bound [Fintype (Node G height)] (d k : ℕ) (deg : ∀ v,G.degree v ≤ d)
    (sizes : ∀ x,(bag G height x).card ≤ k) (x : Node G height) :
    (tree G height root parent).degree x ≤ k*d := by
  classical
  let Q := tree G height root parent
  let B := bag G height x
  let M := B.biUnion (fun v => G.neighborFinset v)
  have sub : Q.neighborFinset x ⊆ M.image (owner G height) := by
    intro y hy
    obtain ⟨a,b,ax,by',adj⟩ := witness G height root parent parentSpec ((Q.mem_neighborFinset x y).mp hy)
    exact mem_image.mpr ⟨b,mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ax⟩,(G.mem_neighborFinset a b).mpr adj⟩,by'⟩
  calc Q.degree x ≤ (M.image (owner G height)).card := card_le_card sub
       _ ≤ M.card := card_image_le
       _ ≤ B.card*d := card_biUnion_le_card_mul _ _ _ (fun v _ => deg v)
       _ ≤ k*d := Nat.mul_le_mul_right _ (sizes x)
end LayerComponentDegree
