import contributions.Erdos559.SharpEntropyCuts
import contributions.Erdos559.SamplingGraphRows
namespace PreciseGraphDensity
open Finset Real SharpEntropyCuts DisjointCutEdges SteinerBinomialCoupling BinomialLargeCuts
variable {N : ℕ}
def Fine (Γ : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] (p δ m : ℝ) :=
  ∀ A B : Finset (Fin N),Disjoint A B → m≤A.card → m≤B.card → |(Γ.edgeDensity A B:ℝ)-p|≤δ*p

theorem fine (X : Finset (Finset (Fin N))) [DecidableRel (graph X).Adj] (p δ m : ℝ)
    (pp : 0≤p) (mp : 6 ≤ m) (np : 0<N) (scale : 12*log N≤δ^2*p*m) (cut : Precise X p δ) : Fine (graph X) p δ m := by
  intro A B dis am bm
  have A0 : 0<(A.card:ℝ) := by linarith
  have B0 : 0<(B.card:ℝ) := by linarith
  have np' : 1≤(N:ℝ) := by exact_mod_cast np
  have logp := log_nonneg np'
  have rate : 0≤δ^2*p := by positivity
  have t1 := mul_le_mul_of_nonneg_right (scale.trans (mul_le_mul_of_nonneg_left bm rate)) A0.le
  have t2 := mul_le_mul_of_nonneg_right (scale.trans (mul_le_mul_of_nonneg_left am rate)) B0.le
  have t3 := mul_le_mul_of_nonneg_right (mp.trans am) logp
  have bounds := cut A B dis (by linarith only [t1,t2,t3])
  have adj : ((A ×ˢ B).filter (fun z => pairOf z∈X))=(graph X).interedges A B := by
    ext z
    rw [SimpleGraph.interedges_def]
    simp only [mem_filter]
    apply and_congr_right
    intro hz
    have ne : z.1≠z.2 := fun eq => disjoint_left.mp dis (mem_product.mp hz).1 (eq ▸ (mem_product.mp hz).2)
    change _ ↔ _ ∧ _
    tauto
  rw [observed X A B dis,adj] at bounds
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  rw [abs_le]
  have low := (lt_div_iff₀ (mul_pos A0 B0)).mpr (by linarith only [bounds.1] : ((1-δ)*p)*(A.card*B.card)<((graph X).interedges A B).card)
  have high := (div_lt_iff₀ (mul_pos A0 B0)).mpr (by linarith only [bounds.2] : (((graph X).interedges A B).card:ℝ)<((1+δ)*p)*(A.card*B.card))
  constructor <;> linarith only [low,high]
end PreciseGraphDensity
