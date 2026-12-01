import Mathlib

namespace SteinerFailureRate
open Real Filter Topology

/-- Once pN exceeds the displayed constants, all three failure terms
are bounded by an exponentially decreasing function, uniformly in the design. -/
theorem bound (N T C M : ℕ) (p β g : ℝ) (pp : 0≤p) (bp : 0≤β) (cp : 0<C)
    (mass : (N:ℝ)^2 ≤ M*(C:ℝ)^2) (host : 20*(C:ℝ)^2 ≤ p*N*g^2)
    (total : 10*(C:ℝ)^2 ≤ p*N) (rich : ((T:ℝ)+2)*C^2 ≤ β*p*N) :
    (4:ℝ)^N*exp (-(p*(g*N)^2)/(4*(C:ℝ)^2)) +
    ((T:ℝ)+1)*(N+1)*(exp (-(p*M)/10)+((T:ℝ)+1)^N*exp (-(β*p*M))) ≤
    exp (-(N:ℝ)) + ((T:ℝ)+1)*(N+1)*(2*exp (-(N:ℝ))) := by
  have powexp (x : ℝ) (xn : 0≤x) : x^N ≤ exp (N*x) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ xn ((by linarith only [add_one_le_exp x] : x≤exp x)) _
  have hh : -(p*(g*N)^2)/(4*(C:ℝ)^2) ≤ -5*N := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right host (Nat.cast_nonneg (α:=ℝ) N)]
  have h1 : (4:ℝ)^N*exp (-(p*(g*N)^2)/(4*(C:ℝ)^2)) ≤ exp (-(N:ℝ)) := by
    have h := mul_le_mul (powexp 4 (by norm_num)) (exp_le_exp.mpr hh) (exp_pos _).le (exp_pos _).le
    rwa [← exp_add,show (N:ℝ)*4+-5*N = -N by ring] at h
  have ht : 10*(N:ℝ) ≤ p*M := by
    apply le_of_mul_le_mul_right _ (show 0<(C:ℝ)^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right total (Nat.cast_nonneg (α:=ℝ) N),mul_le_mul_of_nonneg_left mass pp]
  have hr : ((T:ℝ)+2)*N ≤ β*p*M := by
    apply le_of_mul_le_mul_right _ (show 0<(C:ℝ)^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right rich (Nat.cast_nonneg (α:=ℝ) N),mul_le_mul_of_nonneg_left mass (mul_nonneg bp pp)]
  have h2 : exp (-(p*M)/10) ≤ exp (-(N:ℝ)) := exp_le_exp.mpr (by linarith only [ht])
  have h3 : ((T:ℝ)+1)^N*exp (-(β*p*M)) ≤ exp (-(N:ℝ)) := by
    have h := mul_le_mul (powexp ((T:ℝ)+1) (by positivity)) (exp_le_exp.mpr (neg_le_neg hr)) (exp_pos _).le (exp_pos _).le
    rwa [← exp_add,show (N:ℝ)*(T+1)+-(((T:ℝ)+2)*N) = -N by ring] at h
  exact add_le_add h1 (mul_le_mul_of_nonneg_left (by linarith only [h2,h3]) (by positivity))

theorem tends_zero (T : ℕ) :
    Tendsto (fun N : ℕ => exp (-(N:ℝ)) + ((T:ℝ)+1)*(N+1)*(2*exp (-(N:ℝ)))) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have j := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop
  have j' : Tendsto (fun n : ℕ => (n:ℝ)*exp (-(n:ℝ))) atTop (𝓝 0) := by simpa [Function.comp_def] using j
  have h' : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) := h
  have sum := h'.add ((j'.add h').const_mul (2*((T:ℝ)+1)))
  simp only [add_zero,mul_zero] at sum
  apply sum.congr
  intro n
  ring
#print axioms bound
#print axioms tends_zero
end SteinerFailureRate
