import contributions.Erdos559.InheritanceTypicalRows
namespace LowerPairTranspose
open Finset InheritanceTypicalRows
variable {U V : Type*} [DecidableEq U] [DecidableEq V]
private theorem expand {I : Type*} [DecidableEq I] (A B : Finset I) :
    ((A∩B).card:ℝ)=∑ i∈B,if i∈A then (1:ℝ) else 0 := by
  rw [inter_comm A B,←filter_mem_eq_inter]
  simp [filter_mem_eq_inter]

theorem edges (T : U → Finset V) (S : V → Finset U) (X : Finset U) (Y : Finset V)
    (symm : ∀ x∈X,∀ y∈Y,y∈T x ↔ x∈S y) :
    (∑ x∈X,((T x∩Y).card:ℝ))=∑ y∈Y,((S y∩X).card:ℝ) := by
  classical
  simp_rw [expand]
  rw [sum_comm]
  exact sum_congr rfl (fun y hy => sum_congr rfl (fun x hx => by simp only [symm x hx y hy]))

theorem swap (A : Finset U) (B : Finset V) (T : U → Finset V) (S : V → Finset U) (η d : ℝ)
    (symm : ∀ x∈A,∀ y∈B,y∈T x ↔ x∈S y) (reg : Lower A B T η d) : Lower B A S η d := by
  intro Y yb yl X xa xl
  rw [←edges T S X Y (fun x hx y hy => symm x (xa hx) y (yb hy))]
  simpa only [mul_right_comm d (X.card:ℝ) (Y.card:ℝ)] using reg X xa xl Y yb yl
end LowerPairTranspose
