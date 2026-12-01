import contributions.Erdos559.SteinerBinomialCoupling
namespace SteinerCoupledScale
open Real Filter Topology

theorem activation (m : ℕ) (hm : 1 ≤ m) (u : ℝ) (u0 : 0≤u) (u1 : u≤1) :
    u ≤ 1-(1-u)^m ∧ 1-(1-u)^m ≤ m*u ∧ 1-(1-u)^m ≤ 1 := by
  have lo := pow_le_pow_of_le_one (show 0≤1-u by linarith) (show 1-u≤1 by linarith) hm
  rw [pow_one] at lo
  have up := one_add_mul_le_pow (show -2≤-u by linarith) m
  rw [←sub_eq_add_neg] at up
  exact ⟨by linarith only [lo],by linarith only [up],by linarith only [pow_nonneg (show 0≤1-u by linarith) m]⟩
#print axioms activation
end SteinerCoupledScale
