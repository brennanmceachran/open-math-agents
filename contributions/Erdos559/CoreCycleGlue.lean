import Mathlib
namespace CoreCycleGlue
open Finset SimpleGraph
variable {V U : Type*} [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph U)
/-- Glue the core and cycle embeddings. Each tail vertex with a core
neighbor is assigned that neighbor as its external anchor. -/
theorem glue (core : Finset V) (a : core ↪ U) (b : {v // v∉core} ↪ U)
    (sep : ∀ i j,a i≠b j)
    (coreEdges : ∀ x y : core,G.Adj x.val y.val → H.Adj (a x) (a y))
    (tailEdges : ∀ x y : {v // v∉core},G.Adj x.val y.val → H.Adj (b x) (b y))
    (anchor : {v // v∉core} → U)
    (anchors : ∀ x : {v // v∉core},∀ y : core,G.Adj x.val y.val → anchor x=a y ∧ H.Adj (anchor x) (b x)) :
    ∃ f : V ↪ U,∀ x y,G.Adj x y → H.Adj (f x) (f y) := by
  let f (v : V) := if h : v∈core then a ⟨v,h⟩ else b ⟨v,h⟩
  have one {x y : V} (eq : f x=f y) : x=y := by
    by_cases hx : x∈core <;> by_cases hy : y∈core
    · exact congrArg Subtype.val (a.injective (by simpa only [f,dif_pos hx,dif_pos hy] using eq))
    · exact (sep ⟨x,hx⟩ ⟨y,hy⟩ (by simpa only [f,dif_pos hx,dif_neg hy] using eq)).elim
    · exact (sep ⟨y,hy⟩ ⟨x,hx⟩ (by simpa only [f,dif_neg hx,dif_pos hy] using eq.symm)).elim
    · exact congrArg Subtype.val (b.injective (by simpa only [f,dif_neg hx,dif_neg hy] using eq))
  refine ⟨⟨f,fun _ _ => one⟩,?_⟩
  intro x y e
  change H.Adj (f x) (f y)
  by_cases hx : x∈core <;> by_cases hy : y∈core
  · simpa only [f,dif_pos hx,dif_pos hy] using coreEdges ⟨x,hx⟩ ⟨y,hy⟩ e
  · obtain ⟨eq,adj⟩ := anchors ⟨y,hy⟩ ⟨x,hx⟩ e.symm
    simpa only [f,dif_pos hx,dif_neg hy,←eq] using adj
  · obtain ⟨eq,adj⟩ := anchors ⟨x,hx⟩ ⟨y,hy⟩ e
    simpa only [f,dif_neg hx,dif_pos hy,←eq] using adj.symm
  · simpa only [f,dif_neg hx,dif_neg hy] using tailEdges ⟨x,hx⟩ ⟨y,hy⟩ e
end CoreCycleGlue
