import contributions.Erdos559.ReservedZoneEmbedding
import contributions.Erdos559.SubcubicDecomposition
import contributions.Erdos559.CubeColoredTrees
namespace MonochromaticSubcubic
open Finset ReservedZoneEmbedding CubeColoredTrees SteinerBinomialCoupling CycleReserve CycleBatchOracle
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [DecidableEq B] {N : ℕ} [Nonempty (Fin N)]
/-- Deterministic end of the Ramsey argument: a universal tree-blow-up
color in the reserved cell extends to the whole target when its sampled
subgraph supplies the regular cycle cells in the same color. -/
theorem embed (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ v,G.degree v ≤ 3)
    (H F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (color : F ≤ H) (X : Finset (Finset (Fin N))) (sub : F ≤ graph X)
    (p α A γ c ε τ low : ℝ) (ell k h : ℕ) (el : 3 ≤ ell) (pp : 0 ≤ p)
    (cut : Cuts X p) (cycles : Cycles X p α A γ c ε ell) (kn : k ≤ N) (scale : 4*p*k ≤ τ)
    (enough : 36*(N:ℝ) ≤ p*τ*k) (sz : α*N*p ≤ h ∧ (h:ℝ) ≤ A*N*p) (room : (h:ℝ)+τ ≤ low)
    (Z : Cell → Finset (Fin N)) (ready : Ready F Z h low p ε γ) (reserve : Fintype.card V ≤ (Z none).card)
    (budget : Fintype.card V ≤ k) (bound : (Fintype.card V:ℝ) ≤ c*N)
    (U : Finset B) (L : B → Finset (Fin N)) (zone : ∀ i∈U,L i⊆Z none)
    (cap : ℕ) (fits : max 1 (Fintype.card V) ≤ cap)
    (universal : Universal H U L (4^(ell+2)) cap (3*4^(ell+2)+2)) :
    ∃ f : V ↪ Fin N,∀ u v,G.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨core,layers,_,t,small,Q,tree,d,f,coreEdges⟩ := SubcubicDecomposition.decompose G ell el deg
  have tc : Fintype.card (Fin t) ≤ cap := by
    rw [Fintype.card_fin]
    exact small.trans ((max_le_max_left 1 (card_le_univ core)).trans fits)
  obtain ⟨b,inside,edges⟩ := universal (Fin t) Q tc tree d
  obtain ⟨time⟩ := LayerTimeline.schedule G layers
  apply ReservedZoneEmbedding.extend G deg H F color X sub p α A γ c ε τ low ell k h (by omega) pp
    cut cycles kn scale enough sz room Z ready reserve budget bound core time (f.trans b)
  · intro x
    obtain ⟨i,hi,hx⟩ := inside (f x)
    exact zone i hi hx
  · intro u v adj
    obtain ⟨ne,step⟩ := coreEdges u v adj
    exact edges _ _ ne step
end MonochromaticSubcubic
