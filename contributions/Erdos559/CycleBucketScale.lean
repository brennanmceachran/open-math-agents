import Mathlib

namespace CycleBucketScale
open Filter Real

/-- Both bucket inequalities at the sparse-cycle density, uniformly for every
larger p. Integer rounding is included at the host and candidate scales. -/
theorem parameters (c a δ : ℝ) (cp : 0<c) (c1 : c≤1) (ap : 0<a) (dp : 0<δ) (small : 32*c≤a) :
    ∀ᶠ N : ℕ in atTop,∀ p : ℝ,(N:ℝ)^(-1/2+δ)≤p →
      let k := ⌊c*N⌋₊
      let h := ⌊a*N*p/20⌋₊
      let τ := a*N*p/8
      0≤p ∧ k≤N ∧ 4*p*k≤τ ∧ 36*(N:ℝ)≤p*τ*k ∧ (h:ℝ)+τ≤a*N*p/4 := by
  have growth := ((tendsto_rpow_atTop (show 0<2*δ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (576/(a*c))
  filter_upwards [growth,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/c),eventually_ge_atTop 1] with N g hN n1
  intro p bound
  dsimp only
  have np : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  change 576/(a*c)≤(N:ℝ)^(2*δ) at g
  change 2/c≤(N:ℝ) at hN
  have cn : 2≤c*N := by linarith only [(div_le_iff₀ cp).mp hN]
  let k := ⌊c*N⌋₊
  have lo : c*N/2≤(k:ℝ) := by linarith only [cn,Nat.lt_floor_add_one (c*N)]
  have hi : (k:ℝ)≤c*N := Nat.floor_le (by positivity)
  have p0 : 0≤p := (rpow_pos_of_pos np _).le.trans bound
  let u := (N:ℝ)^(-1/2+δ)
  have u0 : 0≤u := (rpow_pos_of_pos np _).le
  have powId : (N:ℝ)*u^2=(N:ℝ)^(2*δ) := by
    dsimp [u]
    rw [sq,←rpow_add np,mul_comm,←rpow_add_one np.ne']
    congr 1
    ring
  have density : 576≤a*c*((N:ℝ)*p^2) := by
    have strong := (div_le_iff₀ (mul_pos ap cp)).mp g
    rw [←powId] at strong
    have mono := pow_le_pow_left₀ u0 bound 2
    nlinarith only [strong,mul_le_mul_of_nonneg_left mono (show 0≤a*c*(N:ℝ) by positivity)]
  refine ⟨p0,?_,?_,?_,?_⟩
  · have limit := hi.trans (show c*N≤(N:ℝ) by nlinarith only [mul_le_mul_of_nonneg_right c1 np.le])
    exact_mod_cast limit
  · nlinarith only [mul_le_mul_of_nonneg_left hi p0,mul_le_mul_of_nonneg_right small (mul_nonneg np.le p0)]
  · have m1 := mul_le_mul_of_nonneg_right lo (show 0≤a*N*p^2 by positivity)
    have m2 := mul_le_mul_of_nonneg_right density np.le
    nlinarith only [m1,m2]
  · have nn : 0≤a*N*p/20 := by positivity
    linarith only [Nat.floor_le nn,nn]

#print axioms parameters
end CycleBucketScale
