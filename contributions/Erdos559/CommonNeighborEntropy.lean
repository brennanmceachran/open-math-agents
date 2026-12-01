import Mathlib

namespace CommonNeighborEntropy
open Finset Real
theorem families (N m j : ℕ) :
    (((univ : Finset (Fin N)).powersetCard m).powersetCard j).card≤N^(m*j) := by
  simp only [card_powersetCard,card_univ,Fintype.card_fin]
  exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (Nat.choose_le_pow ..) _).trans_eq (pow_mul ..).symm)

theorem entropy (N m j : ℕ) (np : 1≤N) (jp : 1≤j) (t : ℝ)
    (room : (m+3:ℝ)*log N≤t) :
    (N:ℝ)^(m*j)*exp (-((j:ℝ)*t))≤exp (-3*log N) := by
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr np
  have lj := log_nonneg (show (1:ℝ)≤N by exact_mod_cast np)
  have id : (N:ℝ)^(m*j)=exp (((m*j:ℕ):ℝ)*log N) := by rw [exp_nat_mul,exp_log hn]
  rw [id,←exp_add]
  apply exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right (show (1:ℝ)≤j by exact_mod_cast jp) lj]

#print axioms entropy
end CommonNeighborEntropy
