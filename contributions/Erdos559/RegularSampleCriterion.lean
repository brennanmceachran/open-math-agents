import contributions.Erdos559.FineSamplingRows
import contributions.Erdos559.SamplingLoss
namespace RegularSampleCriterion
open Finset InheritanceTypicalRows SamplingGraphRows PreciseGraphDensity SparseRamseySlicing
variable {N : ℕ} (Γ G C : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] [DecidableRel G.Adj] [DecidableRel C.Adj]

theorem good (p k m θ e g d : ℝ) (host : Fine Γ p k m) (pp : 0<p) (mp : 0 < m)
    (kp : 0≤k) (tp : 0<θ) (t1 : θ≤1) (width : 2*(e+g+2*k)≤θ)
    (part : ∀ x y,Γ.Adj x y ↔ G.Adj x y ∨ C.Adj x y) (sep : ∀ x y,G.Adj x y → ¬C.Adj x y)
    (A B : Finset (Fin N)) (dis : Disjoint A B) (al : m≤θ*A.card) (bl : m≤θ*B.card)
    (lo : Lower A B (row G) θ (d-e*p-g*p)) (co : Lower A B (row C) θ (p-d-(k+e)*p-g*p)) :
    RegularPair G p θ A B ∧ |(G.edgeDensity A B:ℝ)-d|≤θ*p := by
  have posA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (mp.trans_le al) tp.le))
  have posB : B.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (mp.trans_le bl) tp.le))
  let err := (e+g+2*k)*p
  have interval (X) (hx : X⊆A) (Y) (hy : Y⊆B) (xl : θ*A.card≤X.card) (yl : θ*B.card≤Y.card) :
      d-err≤(G.edgeDensity X Y:ℝ) ∧ (G.edgeDensity X Y:ℝ)≤d+err := by
    have xp := mp.trans_le (al.trans xl)
    have yp := mp.trans_le (bl.trans yl)
    have lower := SamplingComplement.target G A B _ θ lo X Y hx hy xl yl xp yp
    have comp := SamplingComplement.target C A B _ θ co X Y hx hy xl yl xp yp
    have fine := host X Y (dis.mono hx hy) (al.trans xl) (bl.trans yl)
    have split := SamplingComplement.split Γ G C part sep X Y
    dsimp [err]
    constructor <;> linarith only [lower,comp,(le_abs_self _).trans fine,split,mul_nonneg kp pp.le]
  have width' : 2*err≤θ*p := by dsimp [err]; linarith only [mul_le_mul_of_nonneg_right width pp.le]
  have center := interval A Subset.rfl B Subset.rfl (by simpa using mul_le_mul_of_nonneg_right t1 (Nat.cast_nonneg (α:=ℝ) A.card))
    (by simpa using mul_le_mul_of_nonneg_right t1 (Nat.cast_nonneg (α:=ℝ) B.card))
  refine ⟨(sandwich G A B θ p d err posA posB tp t1 width' interval).1,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [center.1,center.2,width',mul_pos tp pp]
end RegularSampleCriterion
