import contributions.Erdos559.TwentyZoneEmbedding

namespace TwentyZonePacking
open Finset Real Filter SteinerSampling SteinerBinomialCoupling TwentyZones CycleDecompositionData TwentyZoneEmbedding

/-- Simultaneous packing of all sufficiently long prescribed cycle batches
in the sparse binomial host. Only fixed neighborhood, degree, and inherited
regularity tests on the twenty classes are required of the subgraph. -/
theorem whp (a γ ξ : ℝ) (ap : 0<a) (gp : 0<γ) (g1 : γ≤1) (xp : 0<ξ) (half : ξ<1/2) :
    ∃ ell : ℕ,∃ c ε : ℝ,0<c ∧ 0<ε ∧ ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤
        (2/(N:ℝ)^2+(N+1:ℝ)^2*exp (-6*log N))+exp (-(N:ℝ)) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ (W : Type) [Fintype W] [DecidableEq W]
        (H : SimpleGraph W) [DecidableRel H.Adj],(∀ v,H.degree v≤3) → (Fintype.card W:ℝ)≤c*N →
        ∀ (T : Ordered H ell) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X →
        ∀ (Z : Key → Finset (Fin N)) (ext : W → Fin N) (C : W → Finset (Fin N)),
        Conditions G Z T.prev ext C (a*N*p/4) p ε γ ⌊a*N*p/20⌋₊ →
        ∃ f : W ↪ Fin N,(∀ v,f v∈side Z false∪side Z true ∧ (T.prev v=none → f v∈C v)) ∧
          ∀ u v,H.Adj u v → G.Adj (f u) (f v) := by
  obtain ⟨ell,c,ε,cp,ep,host⟩ := SequentialCycleHost.whp a γ ξ ap gp g1 xp half
  refine ⟨ell,c,ε,cp,ep,?_⟩
  filter_upwards [host,eventually_ge_atTop 1] with N host pos
  letI : Nonempty (Fin N) := ⟨⟨0,pos⟩⟩
  let p := (N:ℝ)^(-1/2+ξ)
  obtain ⟨pp,kn,scale,enough,room,lo,hi,E,sub,mass,good⟩ := host
  refine ⟨E,sub,mass,?_⟩
  intro X hx W _ _ H _ degree size T G _ sg Z ext C cond
  obtain ⟨cut,cycles⟩ := good X hx
  exact TwentyZoneEmbedding.embed H degree G X sg p (a/40) (a/20) γ c ε (a*N*p/8) (a*N*p/4)
    ell ⌊c*N⌋₊ ⌊a*N*p/20⌋₊ pp.le cut cycles kn scale enough ⟨lo,hi⟩ room T (Nat.le_floor size) size Z ext C cond

#print axioms whp
end TwentyZonePacking
