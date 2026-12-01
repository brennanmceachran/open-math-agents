import contributions.Erdos559.PathGrowth

namespace LongArmScale
open Filter Real
theorem parameters (α γ ξ : ℝ) (ap : 0 < α) (gp : 0 < γ) (xp : 0 < ξ) (half : ξ < 1/2) :
    ∃ k : ℕ,∃ β : ℝ,0 < β ∧ ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      0 < p ∧ p ≤ 1 ∧ 0 < log N ∧ ∃ r : ℕ,4 ≤ r ∧ ((2*(k+1)+2:ℕ):ℝ)*r ≤ α*N*p ∧
      β*N*p ≤ r ∧ 56*log N≤(γ*p/2)*r/4 ∧
      β*N*p ≤ min (((γ*p/2)*r/4)/(8*p)) ((((γ*p/2)*r/4)/(8*log N))^(k+1)) := by
  let k := ⌈1/ξ⌉₊
  let C : ℝ := ((2*(k+1)+2:ℕ):ℝ)
  have cp : 0 < C := by dsimp [C]; positivity
  let v := α/(2*C)
  let a := γ*v/8
  let β := min (1/2) (min v (a/8))
  have vp : 0 < v := by dsimp [v]; positivity
  have av : 0 < a := by dsimp [a]; positivity
  have bp : 0 < β := lt_min (by norm_num) (lt_min vp (by positivity))
  have b1 : β ≤ 1/2 := min_le_left ..
  have bv : β ≤ v := (min_le_right ..).trans (min_le_left ..)
  have ba : β ≤ a/8 := (min_le_right ..).trans (min_le_right ..)
  have high : 1 ≤ ξ*(k+1:ℕ) := by push_cast; nlinarith only [(div_le_iff₀ xp).mp (Nat.le_ceil (1/ξ)),xp]
  obtain ⟨z,growth⟩ := PathGrowth.growth ξ xp half
  let K := max (4/v) (56/a)
  have Kpos : 0 < K := lt_of_lt_of_le (by positivity : 0 < 4/v) (le_max_left ..)
  have logpow := ((isLittleO_log_rpow_atTop xp).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (show 0 < a/8 by positivity)
  refine ⟨k,β,bp,?_⟩
  filter_upwards [growth K 1 1 Kpos one_pos one_pos,logpow] with N g logpow
  let p := (N:ℝ)^(-1/2+ξ)
  obtain ⟨n2,pp,p1,_,lg,big,_⟩ := g
  change 0 < p at pp
  change p ≤ 1 at p1
  change K*log N ≤ N*p^2 at lg
  change K ≤ N*p at big
  have np : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have n1 : (1:ℝ)<N := by exact_mod_cast (show 1 < N by omega)
  have lp := log_pos n1
  let r := ⌊α*N*p/C⌋₊
  have m4 : 4 ≤ v*(N*p) := by linarith only [(div_le_iff₀ vp).mp ((le_max_left ..).trans big : 4/v ≤ N*p)]
  have eq : α*N*p/C=2*(v*(N*p)) := by dsimp [v]; field_simp
  have lo : v*(N*p)≤(r:ℝ) := by
    have lb := Nat.lt_floor_add_one (α*N*p/C)
    change α*N*p/C<(r:ℝ)+1 at lb
    linarith only [lb,eq,m4]
  have room : C*r ≤ α*N*p := by
    linarith only [(le_div_iff₀ cp).mp (Nat.floor_le (show 0 ≤ α*N*p/C by positivity))]
  have gain : a*(N*p^2)≤(γ*p/2)*r/4 := by
    dsimp [a]
    nlinarith only [mul_le_mul_of_nonneg_right lo (mul_pos gp pp).le]
  have logG : 56*log N ≤ a*(N*p^2) := by
    have eq := (mul_le_mul_of_nonneg_right (le_max_right (4/v) (56/a)) lp.le).trans lg
    rw [div_mul_eq_mul_div] at eq; linarith only [(div_le_iff₀ av).mp eq]
  have nr : (N:ℝ)*p^2=(N:ℝ)^ξ*(N:ℝ)^ξ := by
    dsimp [p]; rw [sq,←rpow_add np,←rpow_add np,mul_comm,←rpow_add_one np.ne']; congr 1; ring
  change ‖log (N:ℝ)‖≤a/8*‖(N:ℝ)^ξ‖ at logpow
  rw [Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (rpow_nonneg np.le _)] at logpow
  have ratio : (N:ℝ)^ξ≤((γ*p/2)*r/4)/(8*log N) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [nr] at gain
    nlinarith only [gain,mul_le_mul_of_nonneg_right logpow (rpow_nonneg np.le ξ)]
  refine ⟨pp,p1,lp,r,by exact_mod_cast m4.trans lo,room,?_,logG.trans gain,le_min ?_ ?_⟩
  · change β*N*p≤(r:ℝ)
    nlinarith only [lo,mul_le_mul_of_nonneg_right bv (mul_pos np pp).le]
  · change β*N*p≤((γ*p/2)*r/4)/(8*p)
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [gain,mul_le_mul_of_nonneg_right ba (mul_pos np (sq_pos_of_pos pp)).le]
  · calc β*N*p ≤ (N:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right b1 (mul_pos np pp).le,
                                mul_le_mul_of_nonneg_left p1 np.le,np.le]
         _ ≤ (N:ℝ)^(ξ*(k+1:ℕ)) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le n1.le high
         _ = ((N:ℝ)^ξ)^(k+1) := by rw [rpow_mul np.le,rpow_natCast]
         _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg np.le _) ratio _

#print axioms parameters
end LongArmScale
