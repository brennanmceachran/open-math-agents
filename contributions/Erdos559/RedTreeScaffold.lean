import Mathlib

/-! The block vertices for the red tree blow-up. Alternate the two sets of k
satellites along the bipartition of the embedded tree. -/
namespace RedTreeScaffold
open Finset
variable {W V : Type*} [DecidableEq V] (T : SimpleGraph W) (G : SimpleGraph V)

theorem scaffold (k : ℕ) (color : W → Bool) (proper : ∀ a b,T.Adj a b → color a≠color b)
    (center : W ↪ V) (embed : ∀ a b,T.Adj a b → G.Adj (center a) (center b))
    (C : Finset V) (inside : ∀ w,center w∈C)
    (P : Bool × Fin k → Finset V) (dis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (g : Bool × Fin k → V → V) (inj : ∀ i,(C:Set V).InjOn (g i))
    (star : ∀ i,∀ c∈C,g i c∈P i ∧ G.Adj c (g i c)) :
    ∃ f : (W × Fin k) ↪ V, (∀ w,f w∈P (color w.1,w.2)) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) →
        (color a.1,a.2)≠(color b.1,b.2) ∧ ∃ path : G.Walk (f a) (f b),path.length≤3 := by
  let key (w : W × Fin k) := (color w.1,w.2)
  let f (w : W × Fin k) := g (key w) (center w.1)
  have hits (w) : f w∈P (key w) := (star _ _ (inside _)).1
  have edge (w) : G.Adj (center w.1) (f w) := (star _ _ (inside _)).2
  have one : Function.Injective f := by
    intro a b eq
    have h : key a=key b := by
      by_contra ne
      exact disjoint_left.mp (dis ne) (hits a) (eq ▸ hits b)
    have eqg : g (key b) (center a.1)=g (key b) (center b.1) := by
      simpa only [f,h] using eq
    exact Prod.ext (center.injective (inj _ (inside _) (inside _) eqg)) (congrArg (fun t : Bool × Fin k => t.2) h)
  refine ⟨⟨f,one⟩,hits,?_⟩
  intro a b ne h
  change key a≠key b ∧ ∃ path : G.Walk (f a) (f b),path.length≤3
  rcases h with eq|adj
  · refine ⟨fun e => ne (Prod.ext eq (congrArg (fun t : Bool × Fin k => t.2) e)),?_⟩
    have walk := (edge a).symm
    rw [eq] at walk
    exact ⟨.cons walk (.cons (edge b) .nil),by change 2≤3; decide⟩
  · refine ⟨fun e => proper _ _ adj (congrArg Prod.fst e),?_⟩
    exact ⟨.cons (edge a).symm (.cons (embed _ _ adj) (.cons (edge b) .nil)),by change 3≤3; decide⟩

#print axioms scaffold
end RedTreeScaffold
