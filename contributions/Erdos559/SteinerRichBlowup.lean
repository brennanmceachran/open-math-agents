import contributions.Erdos559.SteinerRichBlocks
import contributions.Erdos559.SteinerPowerHost

namespace SteinerRichBlowup
open Finset SteinerRichBlocks SteinerLayerDegrees SteinerPowerHost
variable {V : Type*} [Fintype V] [DecidableEq V] {z : ℕ}

/-- An explicit injection of one k-clique per rich block into the test set.
Distinct fibers are completely joined whenever their block vertices are within
three steps in the induced rich-block graph. -/
theorem embed (Y : Finset (Finset V)) (M : Fin z → Finset (Finset V))
    (X : Finset (Tag z (Finset V))) (i : Fin z) (S : Finset V) (k : ℕ)
    (sub : M i⊆Y) (dis : (M i:Set (Finset V)).PairwiseDisjoint id) :
    let R := rich (M i) S k
    let F := (layer M X i).induce (R:Set (Finset V))
    ∃ f : (↑R × Fin k) ↪ ↑S,
      (∀ t, (f t:V)∈t.1.val) ∧
      ∀ a b, a≠b → (a.1=b.1 ∨ ∃ w : F.Walk a.1 b.1, w.length≤3) →
        (gamma M X Y).Adj (f a) (f b) := by
  classical
  let R := rich (M i) S k
  let fiber (B : ↑R) (j : Fin k) : ↑(B.val∩S) :=
    (B.val∩S).equivFin.symm (Fin.castLE (mem_filter.mp B.property).2 j)
  let g (x : ↑R × Fin k) : ↑S := ⟨(fiber x.1 x.2).val,(mem_inter.mp (fiber x.1 x.2).property).2⟩
  have ing (x : ↑R × Fin k) : (g x:V)∈x.1.val := (mem_inter.mp (fiber x.1 x.2).property).1
  have inj : Function.Injective g := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eq
    have hval := congrArg Subtype.val eq
    have ab : a=b := by
      apply Subtype.ext
      by_contra ne
      have h := dis (mem_filter.mp a.property).1 (mem_filter.mp b.property).1 ne
      exact disjoint_left.mp h (ing (a,u)) (hval ▸ ing (b,v))
    subst b
    have hf : fiber a u=fiber a v := Subtype.ext hval
    have hj := (a.val∩S).equivFin.symm.injective hf
    exact Prod.ext rfl (Fin.ext (congrArg (fun t : Fin (a.val∩S).card => t.val) hj))
  refine ⟨⟨g,inj⟩,ing,?_⟩
  intro a b diff path
  have ne : (g a:V)≠(g b:V) := fun eq => diff (inj (Subtype.ext eq))
  by_cases same : a.1=b.1
  · exact Or.inl ⟨ne,a.1.val,sub (mem_filter.mp a.1.property).1,ing a,same ▸ ing b⟩
  · obtain ⟨w,hw⟩ := path.resolve_left same
    let up := SimpleGraph.Embedding.induce (G:=layer M X i) (R:Set (Finset V))
    exact Or.inr ⟨ne,i,a.1.val,(mem_filter.mp a.1.property).1,b.1.val,(mem_filter.mp b.1.property).1,
      fun h => same (Subtype.ext h),ing a,ing b,w.map up.toHom,(SimpleGraph.Walk.length_map up.toHom w).le.trans hw⟩

#print axioms embed
end SteinerRichBlowup
