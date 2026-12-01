import contributions.Erdos559.SamplingGraphRows
import contributions.Erdos559.RegularTupleCleaning
namespace SuperRegularZones
open Finset SamplingGraphRows InheritanceTypicalRows SparseRamseySlicing
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Clean a tuple after arbitrary prior deletions, retaining the original
density scale and minimum degree into the surviving target classes. -/
theorem clean (P A : I → Finset V) (p e d : ℝ) (ep : 0 ≤ e) (dp : 0 ≤ d)
    (n b m : ℕ) (size : ∀ i,(P i).card=n) (sub : ∀ i,A i⊆P i)
    (large : ∀ i,m+1+Fintype.card I*b ≤ (A i).card)
    (test : e*n ≤ m) (budget : e*n ≤ b) (reg : ∀ i j,i≠j → RegularPair G p e (P i) (P j))
    (den : ∀ i j,i≠j → d+e*p ≤ (G.edgeDensity (P i) (P j):ℝ)) :
    ∃ R : I → Finset V,(∀ i,R i⊆A i ∧ m+1 ≤ (R i).card) ∧
      ∀ i j,i≠j → ∀ x∈R i,d*m ≤ (((R j).filter (G.Adj x)).card:ℝ) := by
  apply RegularTupleCleaning.clean A G (d*m) b m large
  intro i j ne U ua um
  have lo := fromRegular G (P i) (P j) p e d (reg i j ne) (den i j ne)
  have ub := fewLow (P i) (P j) U (row G) e d lo (ua.trans (sub j))
    (by simpa only [size] using test.trans (Nat.cast_le.mpr um)) ep
  have inclusion : ((A i).filter (fun x => (((U.filter (G.Adj x)).card:ℝ) < d*m))) ⊆ lowBad (P i) U (row G) d := by
    intro x hx
    obtain ⟨ha,poor⟩ := mem_filter.mp hx
    have eq : row G x∩U=U.filter (G.Adj x) := by ext; simp [row,and_comm]
    apply mem_filter.mpr
    exact ⟨sub i ha,by rw [eq]; exact poor.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr um) dp)⟩
  rw [size] at ub
  exact Nat.cast_le.mp ((Nat.cast_le.mpr (card_le_card inclusion)).trans (ub.trans budget))
end SuperRegularZones
