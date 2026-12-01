import contributions.Erdos559.SparseRegularCells

namespace CycleListSlicing
open Finset SparseRamseySlicing
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Slicing using actual integer list sizes, for the disjoint sublists used
in the bounded-length cycle argument. -/
theorem slice (A B A' B' : Finset V) (sA : A'⊆A) (sB : B'⊆B)
    (p ε t : ℝ) (pp : 0≤p) (t1 : t≤1) (double : 2*ε≤t)
    (ha : ε*A.card≤t*A'.card) (hb : ε*B.card≤t*B'.card)
    (reg : RegularPair G p ε A B) :
    RegularPair G p t A' B' ∧
      |(G.edgeDensity A' B':ℝ)-(G.edgeDensity A B:ℝ)|≤ε*p := by
  have sz (S : Finset V) : t*S.card≤(S.card:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right t1 (Nat.cast_nonneg (α:=ℝ) S.card)
  have dense := reg A' sA B' sB (ha.trans (sz _)) (hb.trans (sz _))
  refine ⟨?_,dense⟩
  intro X xs Y ys hx hy
  have localReg := reg X (xs.trans sA) Y (ys.trans sB) (ha.trans hx) (hb.trans hy)
  have tri := abs_sub_le ((G.edgeDensity X Y):ℝ) (G.edgeDensity A B:ℝ) (G.edgeDensity A' B':ℝ)
  rw [abs_sub_comm (G.edgeDensity A B:ℝ) (G.edgeDensity A' B':ℝ)] at tri
  linarith only [tri,localReg,dense,mul_le_mul_of_nonneg_right double pp]

#print axioms slice
end CycleListSlicing
