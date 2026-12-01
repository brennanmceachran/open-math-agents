import contributions.Erdos559.TreeFiberLists

namespace TreeBlowupLists
open Finset
variable {W V I : Type*} [Fintype W] [DecidableEq W] [DecidableEq V] [DecidableEq I]

theorem count (slot : W → I) (i : I) (k : ℕ) :
    Fintype.card {p : W × Fin k // slot p.1=i}=Fintype.card {w : W // slot w=i}*k := by
  let e : {p : W × Fin k // slot p.1=i} ≃ {w : W // slot w=i} × Fin k :=
    { toFun := fun p => (⟨p.val.1,p.property⟩,p.val.2)
      invFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

/-- Every source vertex uses k representatives from its assigned list. Edges
within a host clique are automatic, and crossing edges use a single complete
pair of lists for the corresponding source edge. -/
theorem lift (T : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) (slot : W → I)
    (fiber : I → Finset V) (L : W → Finset V)
    (dis : Pairwise (fun i j => Disjoint (fiber i) (fiber j)))
    (inside : ∀ w,L w⊆fiber (slot w))
    (room : ∀ w,Fintype.card {x : W // slot x=slot w}*k ≤ (L w).card)
    (clique : ∀ i,(fiber i:Set V).Pairwise G.Adj)
    (cross : ∀ a b,T.Adj a b → slot a≠slot b → ∀ u∈L a,∀ v∈L b,G.Adj u v) :
    ∃ f : (W × Fin k) ↪ V,(∀ w,f w∈L w.1) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → G.Adj (f a) (f b) := by
  obtain ⟨f,mem⟩ := TreeFiberLists.choose (fun p : W × Fin k => slot p.1) fiber (fun p => L p.1)
    dis (fun p => inside _) (fun p => by rw [count]; exact room _)
  refine ⟨f,mem,?_⟩
  intro a b ne e
  by_cases same : slot a.1=slot b.1
  · exact clique _ (inside _ (mem a)) (same ▸ inside _ (mem b)) (f.injective.ne ne)
  · exact cross _ _ (e.resolve_left (fun h => same (congrArg slot h))) same _ (mem a) _ (mem b)

#print axioms lift
end TreeBlowupLists
