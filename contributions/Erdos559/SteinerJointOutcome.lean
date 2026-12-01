import contributions.Erdos559.SteinerLayerScale

namespace SteinerJointOutcome
open Real Finset SteinerFrequentHost SteinerSampling

theorem error_lt_one (N z : ℕ) (hi : 16≤N) (small : (z:ℝ)≤2*N) :
    2/(N:ℝ)^4+z*exp (-(N:ℝ))<1 := by
  have nn : (16:ℝ)≤N := by exact_mod_cast hi
  have pos : (0:ℝ)<N := by linarith
  have expPos := exp_pos (N:ℝ)
  have half := add_one_le_exp ((N:ℝ)/2)
  have sq := mul_self_le_mul_self (show 0≤(N:ℝ)/2+1 by positivity) half
  rw [←exp_add,show (N:ℝ)/2+N/2=N by ring] at sq
  have lower : 4*(N:ℝ)≤exp N := by nlinarith only [sq,mul_nonneg (show 0≤(N:ℝ)-16 by linarith) pos.le,nn]
  have expSmall : (z:ℝ)*exp (-(N:ℝ))≤1/2 := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ expPos).mpr
    linarith only [lower,small]
  have hd : (16:ℝ)^4≤(N:ℝ)^4 := pow_le_pow_left₀ (by norm_num) nn _
  have frac : 2/(N:ℝ)^4<1/2 := by
    apply (div_lt_iff₀ (pow_pos pos _)).mpr
    norm_num at hd
    linarith
  linarith

theorem choose {I : Type*} [DecidableEq I] (S : Finset I) (p : ℝ) (pp : 0≤p) (p1 : p≤1)
    (A B : Finset (Finset I)) (asub : A⊆S.powerset) (bsub : B⊆S.powerset)
    (small : (∑ X∈A,wt S X p)+(∑ X∈B,wt S X p)<1) :
    ∃ X⊆S,X∉A ∧ X∉B := by
  classical
  have low := (union_bound S A B p pp p1).trans_lt small
  by_contra! bad
  have all : A∪B=S.powerset := by
    apply Subset.antisymm (union_subset asub bsub)
    intro X hx
    by_cases ha : X∈A
    · exact mem_union_left _ ha
    · exact mem_union_right _ (bad X (mem_powerset.mp hx) ha)
  rw [all,total] at low
  exact lt_irrefl _ low

#print axioms error_lt_one
#print axioms choose
end SteinerJointOutcome
