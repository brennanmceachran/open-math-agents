import contributions.Erdos559.SparseRegularCells

namespace RegularPathRows
open Finset SparseRamseySlicing
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Delete sparse-degree rows against a previously cleaned successor list.
Lists may overlap; all degrees and densities are taken in the supplied graph. -/
theorem clean (A B C : Finset V) (sub : C⊆B) (p ε d : ℝ) (dp : 0<d)
    (gap : ε*p≤d/4) (reg : RegularPair G p ε A B) (den : d≤(G.edgeDensity A B:ℝ))
    (large : ε*B.card≤C.card) :
    ∃ D⊆A,(1-ε)*A.card≤D.card ∧ ∀ x∈D,d/2*C.card≤(C.filter (G.Adj x)).card := by
  classical
  let bad := A.filter (fun x => ((C.filter (G.Adj x)).card:ℝ)<d/2*C.card)
  let D := A\bad
  have few : (bad.card:ℝ)<ε*A.card := by
    by_contra! many
    have test := reg bad (filter_subset ..) C sub many large
    have cardBound : (G.interedges bad C).card≤∑ x∈bad,(C.filter (G.Adj x)).card := by
      change (Rel.interedges G.Adj bad C).card≤_
      rw [Rel.interedges_eq_biUnion]
      apply card_biUnion_le.trans
      simp only [card_map,le_refl]
    have avg := sum_le_sum (s:=bad) (fun x hx => (mem_filter.mp hx).2.le)
    simp only [sum_const,nsmul_eq_mul] at avg
    have edge : ((G.interedges bad C).card:ℝ)≤bad.card*(d/2*C.card) :=
      (show ((G.interedges bad C).card:ℝ)≤∑ x∈bad,((C.filter (G.Adj x)).card:ℝ) by exact_mod_cast cardBound).trans avg
    have density : (G.edgeDensity bad C:ℝ)≤d/2 := by
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      apply div_le_of_le_mul₀ (by positivity) (by positivity)
      nlinarith only [edge]
    linarith only [gap,den,density,(neg_le_abs _).trans test,dp]
  have eq : D.card+bad.card=A.card := by
    dsimp only [D]
    rw [card_sdiff_of_subset (filter_subset ..),
      Nat.sub_add_cancel (card_le_card (filter_subset ..))]
  have eq' : (D.card:ℝ)+bad.card=A.card := by exact_mod_cast eq
  refine ⟨D,sdiff_subset,by linarith only [few,eq'],?_⟩
  intro x hx
  exact le_of_not_gt (fun low => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,low⟩))

#print axioms clean
end RegularPathRows
