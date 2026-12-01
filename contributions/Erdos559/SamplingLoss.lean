import contributions.Erdos559.TwoSidedSampling
namespace SamplingLoss
open Finset InheritanceTypicalRows
variable {U V : Type*} [DecidableEq U] [DecidableEq V]
theorem nonpositive (A : Finset U) (B : Finset V) (T : U → Finset V) (θ d : ℝ) (neg : d≤0) : Lower A B T θ d := by
  intro X _ _ Y _ _
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg neg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
    (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
theorem mono {A : Finset U} {B : Finset V} {T : U → Finset V} {e f d a : ℝ}
    (h : Lower A B T e d) (relax : e≤f) (drop : a≤d) : Lower A B T f a := by
  intro X xa xl Y yb yl
  apply le_trans _ (h X xa ((mul_le_mul_of_nonneg_right relax (Nat.cast_nonneg _)).trans xl)
    Y yb ((mul_le_mul_of_nonneg_right relax (Nat.cast_nonneg _)).trans yl))
  gcongr
end SamplingLoss
