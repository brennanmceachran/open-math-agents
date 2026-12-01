import contributions.Erdos559.InheritanceEntropy
import contributions.Erdos559.RegularWitnessPool
namespace InheritanceRate
open Finset Real FlexibleSampling RegularWitnessPool
variable {N : ℕ}

theorem lists (A B : Finset (Fin N)) (n q : ℕ) (an : A.card=n) (bn : B.card=n) (p κ : ℝ) (pp : 0≤p)
    (two : Bool) : (4*exp (-κ*q)*(pairs A B two q).card)*p^(sizes two q false+sizes two q true)≤
      4*exp (-κ*q+2*n*p) := by
  cases two
  · simp only [pairs,seconds,sizes,Bool.false_eq_true,if_false,Bool.not_false,Bool.false_and,Bool.true_and,if_true,
      Nat.add_zero,card_product,card_singleton,mul_one,card_powersetCard,an]
    have h := InheritanceEntropy.choose_cost n q p pp
    have growth : exp ((n:ℝ)*p)≤exp (2*n*p) := exp_le_exp.mpr (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pp])
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left (h.trans growth) (show 0≤4*exp (-κ*q) by positivity)]
  · simp only [pairs,seconds,sizes,if_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,
      card_product,card_powersetCard,an,bn,Nat.cast_mul]
    have h := InheritanceEntropy.pair_cost n q p κ (exp (-κ*q)*(n.choose q:ℝ)^2) pp le_rfl
    linarith only [h]

theorem cancel (h N r m : ℕ) (p M L : ℝ) (pp : 0≤p) (mp : 0≤M) (np : 0<N)
    (localCost : M*p^m≤exp (-L))
    (margin : (h:ℝ)+2*r*log N+3*N≤r*L) :
    (2:ℝ)^h*((N:ℝ)^2)^r*M^r*p^(r*m)≤exp (-(3*(N:ℝ))) := by
  have h2 : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have nval : (N:ℝ)=exp (log N) := (exp_log (Nat.cast_pos.mpr np)).symm
  have Nc : ((N:ℝ)^2)^r=exp ((r:ℝ)*(2*log N)) := by rw [exp_nat_mul,show (2:ℝ)*log N=(2:ℕ)*log N by norm_num, exp_nat_mul,←nval]
  calc _ = (2:ℝ)^h*((N:ℝ)^2)^r*(M*p^m)^r := by rw [mul_pow,←pow_mul p m r,Nat.mul_comm m r]; ring
       _ ≤ (exp 1)^h*((N:ℝ)^2)^r*(exp (-L))^r := by gcongr
       _ = exp (h+ r*(2*log N)+(r:ℝ)*(-L)) := by rw [Nc,←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add]; congr 1; ring
       _ ≤ _ := exp_le_exp.mpr (by linarith only [margin])
end InheritanceRate
