import contributions.Erdos559.LayerBoundaryDiameter
import contributions.Erdos559.CycleExterior
namespace InducedCyclePeeling
open SimpleGraph Finset CycleBatchLift LayerBoundaryDiameter
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A residual set followed by disjoint induced cycles. Each new cycle
vertex has at most one neighbor among all vertices embedded before it. -/
inductive Layers (ell : ℕ) (core : Finset V) : Finset V → Prop
  | start : Layers ell core core
  | add {D S : Finset V} (past : Layers ell core D) (dis : Disjoint D S) (l : ℕ)
      (long : ell ≤ l) (B : Batch G S l) (edge : ∀ i,G.Adj (B.label i) (B.label (next i)))
      (unique : ∀ x∈S,∀ u∈D,∀ v∈D,G.Adj x u → G.Adj x v → u=v) : Layers ell core (D∪S)

open scoped Classical
theorem peel (ell : ℕ) (el : 3 ≤ ell) (deg : ∀ v,G.degree v ≤ 3) (D : Finset V) :
    ∃ core ⊆ D,BoundedCycles (G.induce (core:Set V)) ell ∧ Layers G ell core D := by
  classical
  let H := G.induce (D:Set V)
  by_cases has : ∃ (S : Finset D) (l : ℕ) (B : Batch H S l),ell ≤ l ∧ ∀ i,H.Adj (B.label i) (B.label (next i))
  · obtain ⟨S,l,B,long,edges⟩ := has
    let lab := B.label.trans (Function.Embedding.subtype (fun v => v∈D))
    let A := univ.image lab
    let C : Batch G A l := ⟨lab,rfl,fun i j e => B.induced i j e⟩
    have adj (i) : G.Adj (C.label i) (C.label (next i)) := edges i
    have sub : A ⊆ D := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (B.label i).property
    let i : Fin l := ⟨0,by omega⟩
    have member : lab i∈A := mem_image_of_mem _ (mem_univ _)
    have less : (D\A).card < D.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun eq => (mem_sdiff.mp (by rw [eq]; exact sub member : lab i∈D\A)).2 member⟩)
    obtain ⟨core,cs,cap,prev⟩ := peel ell el deg (D\A)
    have nextLayer := Layers.add prev (disjoint_left.mpr (fun _ hz => (mem_sdiff.mp hz).2)) l long C adj
      (fun x hx u hu v hv => CycleExterior.unique G deg A l (el.trans long) C adj x hx u v
        (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2)
    exact ⟨core,cs.trans sdiff_subset,cap,by simpa only [sdiff_union_of_subset sub] using nextLayer⟩
  · refine ⟨D,Subset.rfl,?_,Layers.start⟩
    intro S l B edge
    exact lt_of_not_ge (fun ge => has ⟨S,l,B,ge,edge⟩)
termination_by D.card
end InducedCyclePeeling
