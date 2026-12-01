import Mathlib
namespace InheritanceEntropy
open Finset Real

/-- Paying for the prescribed q edges cancels the binomial entropy of a
q-list up to exp(n p), uniformly in its cardinality. -/
theorem choose_cost (n q : ℕ) (p : ℝ) (pp : 0≤p) :
    (n.choose q:ℝ)*p^q≤exp ((n:ℝ)*p) := by
  by_cases h : q≤n
  · have term : p^q*1^(n-q)*(n.choose q:ℝ)≤(p+1)^n := by
      rw [add_pow]
      exact single_le_sum (f:=fun i : ℕ => p^i*(1:ℝ)^(n-i)*(n.choose i:ℝ)) (fun i _ => by positivity)
        (show q∈range (n+1) from mem_range.mpr (by omega))
    simp only [one_pow,mul_one] at term
    calc (n.choose q:ℝ)*p^q ≤ (p+1)^n := by simpa only [mul_comm (n.choose q:ℝ) (p^q)] using term
         _ ≤ (exp p)^n := pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp p]) _
         _ = _ := (exp_nat_mul ..).symm
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<q),le_of_lt (exp_pos _)]

theorem pair_cost (n q : ℕ) (p κ M : ℝ) (pp : 0≤p)
    (small : M≤exp (-κ*q)*(n.choose q:ℝ)^2) :
    M*p^(q+q)≤exp (-κ*q+2*n*p) := by
  calc M*p^(q+q) ≤ (exp (-κ*q)*(n.choose q:ℝ)^2)*p^(q+q) :=
          mul_le_mul_of_nonneg_right small (by positivity)
       _ = exp (-κ*q)*((n.choose q:ℝ)*p^q)^2 := by rw [pow_add]; ring
       _ ≤ exp (-κ*q)*(exp ((n:ℝ)*p))^2 := by
         gcongr
         exact choose_cost n q p pp
       _ = _ := by rw [←exp_nat_mul,←exp_add]; congr 1; push_cast; ring
end InheritanceEntropy
