import Mathlib
namespace RowSamplingScales
open Real
/-- Numerical budget for the four error terms: discarded rows, mesh error,
initial distance, and squared gradient cost. -/
theorem budget (t : ℕ) (p d u a θ s b e : ℝ) (pp : 0≤p) (p1 : p≤1) (dp : 0≤d) (dc : d≤2*p)
    (uc : u≤2*p) (sp : 0<s) (bp : 0≤b) (ep : 0≤e) (ρ : ℝ) (rp : 0<ρ)
    (loss : ρ*p≤(d-a)*θ) (bb : b≤ρ/16) (eb : e≤ρ/16) (sb : s≤ρ/16)
    (large : 1 ≤ s*t*(ρ*p)/2) :
    let k := ⌊b*t⌋₊
    2*s*((k:ℝ)*d+t*d*e)+1+s^2*t*(u+d^2)≤2*s*t*(d-a)*θ := by
  have dn : d≤2 := by linarith
  have sq : u+d^2≤6*p := by nlinarith only [uc,mul_le_mul_of_nonneg_left dn dp,dc]
  have fk := Nat.floor_le (mul_nonneg bp (Nat.cast_nonneg (α:=ℝ) t))
  have m : (⌊b*t⌋₊:ℝ)*d≤(ρ/16*t)*(2*p) := mul_le_mul (fk.trans (mul_le_mul_of_nonneg_right bb (Nat.cast_nonneg _))) dc dp (by positivity)
  have mesh : e*d≤(ρ/16)*(2*p) := mul_le_mul eb dc dp (by positivity)
  have both := mul_le_mul_of_nonneg_left (add_le_add m (mul_le_mul_of_nonneg_left mesh (Nat.cast_nonneg (α:=ℝ) t)))
    (show 0≤2*s by positivity)
  have energy := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq (show 0 ≤ s by positivity))
    (show 0 ≤ s*t by positivity)
  have ssmall := mul_le_mul_of_nonneg_right sb (show 0≤6*p*(s*t) by positivity)
  have rl := mul_le_mul_of_nonneg_left loss (show 0≤2*s*t by positivity)
  dsimp only
  linarith only [both,large,energy,ssmall,rl]

theorem entropy (t q : ℕ) (θ b κ L : ℝ) (tp : θ*q≤t) (tq : t≤q) (bp : 0<b) (lp : 0≤L)
    (big : 2≤b*(t:ℝ)) (beat : κ+3≤L*(b*θ)/2) :
    (2:ℝ)^t*4^q≤exp (-κ*q)*(exp L)^⌊b*t⌋₊ := by
  have fl := Nat.lt_floor_add_one (b*(t:ℝ))
  have enough : b*θ*q/2≤(⌊b*t⌋₊:ℝ) := by linarith only [mul_le_mul_of_nonneg_left tp bp.le,big,fl]
  have k := mul_le_mul_of_nonneg_left enough lp
  have loss := mul_le_mul_of_nonneg_right beat (Nat.cast_nonneg (α:=ℝ) q)
  have h2 : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  calc (2:ℝ)^t*4^q ≤ (exp 1)^q*((exp 1)^2)^q := by
           apply mul_le_mul ((pow_le_pow_right₀ (by norm_num) tq).trans (pow_le_pow_left₀ (by norm_num) h2 _)) _ (by positivity) (by positivity)
           apply pow_le_pow_left₀ (by norm_num)
           nlinarith only [h2,sq_nonneg (exp 1-2)]
       _ = exp (3*q) := by rw [←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add]; congr 1; push_cast; ring
       _ ≤ _ := by rw [←exp_nat_mul,←exp_add]; apply exp_le_exp.mpr; linarith only [loss,k]
end RowSamplingScales
