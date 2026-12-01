import contributions.Erdos559.SamplingComplement
import contributions.Erdos559.PreciseGraphDensity
namespace FineSamplingRows
open Finset InheritanceTypicalRows SamplingGraphRows SamplingComplement PreciseGraphDensity SparseRamseySlicing
variable {N : ℕ} (Γ G C : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] [DecidableRel G.Adj] [DecidableRel C.Adj]

theorem rows (p δ m : ℝ) (host : Fine Γ p δ m)
    (part : ∀ x y,Γ.Adj x y ↔ G.Adj x y ∨ C.Adj x y) (sep : ∀ x y,G.Adj x y → ¬C.Adj x y)
    (A B : Finset (Fin N)) (dis : Disjoint A B) (e d : ℝ) (reg : RegularPair G p e A B)
    (mean : (G.edgeDensity A B:ℝ)=d) (al : m≤e*A.card) (bl : m≤e*B.card) :
    Lower A B (row C) e (p-d-(δ+e)*p) := by
  intro X xa xl Y yb yl
  have density := host X Y (dis.mono xa yb) (al.trans xl) (bl.trans yl)
  have reg' := reg X xa Y yb xl yl
  rw [mean] at reg'
  have eq := split Γ G C part sep X Y
  have lower : p-d-(δ+e)*p≤(C.edgeDensity X Y:ℝ) := by
    linarith only [eq,(neg_le_abs _).trans density,(le_abs_self _).trans reg']
  rw [←density_mul,mul_right_comm (p-d-(δ+e)*p)]
  gcongr

theorem upper (p δ m : ℝ) (host : Fine Γ p δ m) (sg : G≤Γ) (A B : Finset (Fin N)) (dis : Disjoint A B)
    (e : ℝ) (al : m≤e*A.card) (bl : m≤B.card) (p0 : 0≤p) (e1 : δ≤1) :
    Upper A B (row G) e (2*p) := by
  intro X xa xl
  have h := host X B (dis.mono_left xa) (al.trans xl) bl
  have edges : G.interedges X B⊆Γ.interedges X B := by
    intro z hz
    obtain ⟨a,b,g⟩ := G.mem_interedges_iff.mp hz
    exact Γ.mem_interedges_iff.mpr ⟨a,b,sg g⟩
  rw [count]
  apply (Nat.cast_le.mpr (card_le_card edges)).trans
  rw [←count Γ,←density_mul Γ,mul_right_comm (2*p)]
  gcongr
  linarith only [mul_le_mul_of_nonneg_right e1 p0,(le_abs_self _).trans h]
end FineSamplingRows
