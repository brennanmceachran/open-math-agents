import contributions.Erdos559.CycleAnchorMap

namespace CycleCandidateZones
open Finset CycleAnchorMap
variable {W V : Type*} [DecidableEq V]
def pool (G : SimpleGraph V) [DecidableRel G.Adj] (C Z : Finset V) (anchor : V) :=
  (Z∩C).filter (G.Adj anchor)

/-- Old-to-new edges follow from the single preceding neighbor. A candidate
restriction for a vertex with an external anchor is kept for both zones. -/
theorem legal (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj] (D S : Finset W)
    (prev : W → Option W) (external : W → V) (f : W → V) (C Z₀ Z₁ : W → Finset V)
    (previous : ∀ v∈S,∀ u∈D,H.Adj u v → prev v=some u) :
    ∀ v∈S,∀ x∈pool G (C v) (Z₀ v) (anchor prev external f v)∪pool G (C v) (Z₁ v) (anchor prev external f v),
      G.Adj (anchor prev external f v) x ∧ x∈C v ∧ ∀ u∈D,H.Adj u v → G.Adj (f u) x := by
  intro v hv x hx
  have get (Z : Finset V) (h : x∈pool G (C v) Z (anchor prev external f v)) :
      G.Adj (anchor prev external f v) x ∧ x∈C v :=
    ⟨(mem_filter.mp h).2,(mem_inter.mp (mem_filter.mp h).1).2⟩
  obtain ⟨adj,allowed⟩ := (mem_union.mp hx).elim (get _) (get _)
  refine ⟨adj,allowed,?_⟩
  intro u hu edge
  simpa [anchor,previous v hv u hu edge] using adj

theorem room (G : SimpleGraph V) [DecidableRel G.Adj] (C Z : Finset V) (a : V)
    (bound : ℝ) (h : bound≤(Z∩C).card) (allowed : ∀ x∈Z∩C,G.Adj a x) :
    bound≤(pool G C Z a).card := by
  have eq : pool G C Z a=Z∩C := filter_true_of_mem allowed
  rwa [eq]

#print axioms legal
end CycleCandidateZones
