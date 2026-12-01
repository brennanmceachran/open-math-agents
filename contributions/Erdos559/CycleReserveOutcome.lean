import contributions.Erdos559.CycleBucketHistory
import contributions.Erdos559.CycleBucketScale
import contributions.Erdos559.CyclePalette

namespace CycleReserveOutcome
open Finset Real Filter SteinerSampling SteinerBinomialCoupling CycleReserve

/-- The exceptional fine graphs have mass at most exp(-N), independently of the
choice of the subgraph, the target, the prefix, and its candidate sets. -/
theorem whp (c a δ : ℝ) (cp : 0<c) (c1 : c≤1) (ap : 0<a) (dp : 0<δ) (small : 32*c≤a) :
    ∀ᶠ N : ℕ in atTop,∀ p : ℝ,(N:ℝ)^(-1/2+δ)≤p → p≤1 →
      ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤exp (-(N:ℝ)) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X →
      ∀ (V : Type) [DecidableEq V],∀ (past batch : Finset V), Disjoint past batch →
      ∀ (A B : Finset (Fin N)) (anchor : V → Fin N),
      A.card≤⌊c*N⌋₊ → B.card≤past.card →
      (∀ y∈past.image anchor,(past.filter (fun v => anchor v=y)).card≤3) →
      (∀ v∈past,a*N*p/8≤(A.filter (G.Adj (anchor v))).card) →
      ∀ P Q : V → Finset (Fin N),
      (∀ v∈batch,Disjoint (P v) B) → (∀ v∈batch,Disjoint (Q v) A) →
      (∀ v∈batch,∀ x∈P v,G.Adj (anchor v) x) →
      (∀ v∈batch,a*N*p/4≤(P v).card) → (∀ v∈batch,a*N*p/4≤(Q v).card) →
      ∃ R⊆batch,∃ L : V → Finset (Fin N),
        (∀ v∈batch,(L v).card=⌊a*N*p/20⌋₊ ∧ Disjoint (L v) (A∪B) ∧
          (if v∈R then L v⊆Q v else L v⊆P v)) ∧
        ∀ f : V → Fin N,(∀ v∈batch,f v∈L v) →
          let A' := A∪(batch\R).image f
          let B' := B∪R.image f
          A'∪B'=A∪B∪batch.image f ∧ B'.card≤(past∪R).card ∧
            ∀ v∈past∪R,a*N*p/8≤(A'.filter (G.Adj (anchor v))).card := by
  classical
  filter_upwards [CycleBucketScale.parameters c a δ cp c1 ap dp small] with N scales
  intro p lower upper
  obtain ⟨p0,kn,scale,enough,h⟩ := scales p lower
  obtain ⟨E,inc,mass,cut⟩ := BinomialLargeCuts.uniform N p p0 upper
  refine ⟨E,inc,mass,?_⟩
  intro X hx G _ sub V _ past batch dis A B anchor size sc fib busy P Q noB noA adj lp lq
  exact CycleBucketHistory.extend G sub p _ p0 (cut X hx) A B past batch dis anchor _ _ size kn scale enough sc
    fib busy P Q noB noA adj (fun v hv => h.trans (lp v hv)) (fun v hv => h.trans (lq v hv))

#print axioms whp
end CycleReserveOutcome
