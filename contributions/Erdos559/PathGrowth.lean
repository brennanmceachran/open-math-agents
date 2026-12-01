import Mathlib

namespace PathGrowth
open Real Filter Topology

theorem growth (ξ : ℝ) (xp : 0<ξ) (half : ξ<1/2) :
    ∃ z : ℕ,∀ K b η : ℝ,0<K → 0<b → 0<η → ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      2≤N ∧ 0<p ∧ p≤1 ∧ p^2≤η ∧ K*log N≤N*p^2 ∧ K≤N*p ∧
        (N:ℝ)≤(b*N*p^2)^z := by
  let z := ⌈1/ξ⌉₊
  have big : 1≤ξ*z := by linarith only [(div_le_iff₀ xp).mp (Nat.le_ceil (1/ξ))]
  refine ⟨z,?_⟩
  intro K b η kp bp ep
  let cast := fun N : ℕ => (N:ℝ)
  have castTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have powGrowth := (tendsto_rpow_atTop xp).comp castTop
  have logGrowth := ((isLittleO_log_rpow_atTop (show 0<2*ξ by linarith)).comp_tendsto castTop).bound (show 0<1/K by positivity)
  have decay := (tendsto_rpow_neg_atTop (show 0<1/2-ξ by linarith)).comp castTop
  filter_upwards [eventually_ge_atTop 2,powGrowth.eventually_ge_atTop (1/b),powGrowth.eventually_ge_atTop K,
    logGrowth,decay.eventually_le_const (show (0:ℝ)<η from ep)] with N n2 lb lk lg sm
  let p := (N:ℝ)^(-1/2+ξ)
  have np : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have n1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have pp : 0<p := rpow_pos_of_pos np _
  have p1 : p≤1 := rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have power : (N:ℝ)*p^2=(N:ℝ)^(2*ξ) := by
    dsimp [p]; rw [sq,←rpow_add np,mul_comm,←rpow_add_one np.ne']; congr 1; ring
  have power1 : (N:ℝ)*p=(N:ℝ)^(1/2+ξ) := by
    dsimp [p]; rw [mul_comm,←rpow_add_one np.ne']; congr 1; ring
  have ns : 0≤(N:ℝ) := np.le
  change (N:ℝ)^(-(1/2-ξ))≤η at sm
  have sm' : p≤η := by simpa only [neg_sub,show ξ-1/2= -1/2+ξ by ring] using sm
  change (1/b)≤(N:ℝ)^ξ at lb
  change K≤(N:ℝ)^ξ at lk
  change ‖log (N:ℝ)‖ ≤ 1/K*‖(N:ℝ)^(2*ξ)‖ at lg
  rw [Real.norm_of_nonneg (log_nonneg n1),Real.norm_of_nonneg (rpow_nonneg ns _),one_div,←div_eq_inv_mul] at lg
  refine ⟨n2,pp,p1,?_,?_,?_,?_⟩
  · change p^2≤η
    nlinarith only [mul_le_mul_of_nonneg_left p1 pp.le,sm']
  · change K*log N≤N*p^2
    rw [power]; linarith only [(le_div_iff₀ kp).mp lg]
  · change K≤N*p
    rw [power1]; exact lk.trans (rpow_le_rpow_of_exponent_le n1 (by linarith))
  · have d : (N:ℝ)^ξ≤b*((N:ℝ)*p^2) := by
      rw [power,show 2*ξ=ξ+ξ by ring,rpow_add np]
      nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ bp).mp lb) (rpow_nonneg ns ξ)]
    calc (N:ℝ) ≤ (N:ℝ)^(ξ*z) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le n1 big
         _ = ((N:ℝ)^ξ)^z := by rw [rpow_mul ns,rpow_natCast]
         _ ≤ _ := by rw [mul_assoc b]; exact pow_le_pow_left₀ (rpow_nonneg ns _) d z

#print axioms growth
end PathGrowth
