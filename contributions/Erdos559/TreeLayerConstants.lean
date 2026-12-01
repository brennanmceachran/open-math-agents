import Mathlib

namespace TreeLayerConstants

theorem sizes (N C K m ℓ n : ℕ) (γ ρ : ℝ) (rp : 0≤ρ)
    (many : γ*N/2≤(C:ℝ)*m) (budget : 10^11*(n:ℝ)*ℓ^2*K≤γ*ρ*N) :
    2*(K:ℝ)*(20*n*(400*(ℓ:ℝ))^2*1000) ≤ m*(ρ*C) ∧
    (∀ t : ℕ, (m:ℝ)*(ρ*C)≤10*(400*(ℓ:ℝ))^2*1000*K*t →
      γ*ρ*N≤10^10*(ℓ:ℝ)^2*K*t) ∧
    (∀ z : ℕ, m≤2*z → γ*N≤8*(C:ℝ)*z) := by
  have cover := mul_le_mul_of_nonneg_right many rp
  refine ⟨?_,?_,?_⟩
  · nlinarith only [cover,budget,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (ℓ:ℝ))) (Nat.cast_nonneg (α:=ℝ) K)]
  · intro t bound
    nlinarith only [cover,bound,mul_nonneg (mul_nonneg (sq_nonneg (ℓ:ℝ)) (Nat.cast_nonneg (α:=ℝ) K)) (Nat.cast_nonneg (α:=ℝ) t)]
  · intro z bound
    have h : (m:ℝ)≤2*z := by exact_mod_cast bound
    nlinarith only [many,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) C),mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Nat.cast_nonneg (α:=ℝ) z)]

#print axioms sizes
end TreeLayerConstants
