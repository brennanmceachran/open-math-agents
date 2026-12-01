import contributions.Erdos559.UniformClassInheritance
namespace UniformInheritanceRate
open Filter Real UniformClassInheritance
open scoped Topology
theorem tendsToZero : Tendsto rate atTop (𝓝 0) := by
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have inv1 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp natTop
  have inv : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^3) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 3≠0)] using inv1.pow 3
  have tail := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp natTop
  have upper : Tendsto (fun n : ℕ => 16*((n:ℝ)⁻¹)^3+4*((n:ℝ)*exp (-(n:ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (inv.const_mul 16).add (tail.const_mul 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall (fun n => by dsimp [rate]; positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have pos : 0 < (n:ℝ) := zero_lt_one.trans_le one
    have logExp : exp (-6*log (n:ℝ))=((n:ℝ)^6)⁻¹ := by
      rw [neg_mul,exp_neg,show (6:ℝ)*log n=(6:ℕ)*log n by norm_num,exp_nat_mul,exp_log pos]
    have add : (n:ℝ)+1 ≤ 2*n := by linarith
    calc rate n = ((n:ℝ)+1)^3*(2*((n:ℝ)^6)⁻¹)+2*((n:ℝ)+1)*exp (-(n:ℝ)) := by unfold rate; rw [logExp]; ring
         _ ≤ (2*(n:ℝ))^3*(2*((n:ℝ)^6)⁻¹)+2*(2*(n:ℝ))*exp (-(n:ℝ)) := by gcongr
         _ = _ := by field_simp; ring
end UniformInheritanceRate
