import Mathlib

namespace PathBudget
open Real
theorem entropy (N l : ℕ) (n2 : 2≤N) (small : l≤N) (a r : ℝ) (lg : 128*log N≤a*N*r) :
    (1+(l:ℝ)*N)*(2*exp (-(a*N*r)/32))<1 := by
  have np : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have four : exp (-4*log (N:ℝ))=((N:ℝ)^4)⁻¹ := by
    rw [show -4*log (N:ℝ)= -(4*log N) by ring,exp_neg]
    congr 1
    simpa [exp_log np] using exp_nat_mul (log (N:ℝ)) 4
  have e : exp (-(a*N*r)/32)≤((N:ℝ)^4)⁻¹ := four ▸ exp_le_exp.mpr (by linarith only [lg])
  have two : (2:ℝ)≤N := by exact_mod_cast n2
  calc _ ≤ (1+(N:ℝ)*N)*(2*((N:ℝ)^4)⁻¹) := by gcongr <;> exact_mod_cast small
       _ < 1 := by
         rw [show (1+(N:ℝ)*N)*(2*((N:ℝ)^4)⁻¹)=(2+2*(N:ℝ)^2)/(N:ℝ)^4 by ring]
         apply (div_lt_one (pow_pos np _)).mpr
         have sq : (2:ℝ)^2≤(N:ℝ)^2 := pow_le_pow_left₀ (by norm_num) two 2
         norm_num at sq
         nlinarith only [sq,mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) sq,
           mul_le_mul_of_nonneg_right sq (sq_nonneg (N:ℝ))]

theorem constants (M a : ℝ) (mp : 0<M) (ap : 0<a) :
    ∃ η b c : ℝ,0<η ∧ 8*η≤1 ∧ 0<b ∧ 0<c ∧ c≤1/2 ∧
    ∀ (N l : ℕ) (r : ℝ),0<N → 0<r → r≤η → (l:ℝ)≤c*N →
      ∃ k : ℕ,k*r≤8*η ∧ b*N*r*M≤a*N*r-16*η*(r*N) ∧
        M*l<(a*N*r-16*η*(r*N))*k := by
  let η := min (1/8) (a/32)
  let b := a/(2*M)
  let c := min (1/2) (a*η/(4*M))
  have ep : 0<η := lt_min (by norm_num) (by positivity)
  have cp : 0<c := lt_min (by norm_num) (by positivity)
  have gap : 16*η≤a/2 := by linarith only [min_le_right (1/8:ℝ) (a/32)]
  refine ⟨η,b,c,ep,by linarith only [min_le_left (1/8:ℝ) (a/32)],by dsimp [b]; positivity,cp,min_le_left ..,?_⟩
  intro N l r np rp small len
  have pos : (0:ℝ)<N := Nat.cast_pos.mpr np
  let k := ⌊8*η/r⌋₊
  have upper : (k:ℝ)*r≤8*η := (le_div_iff₀ rp).mp (Nat.floor_le (by positivity))
  have lower : η≤(k:ℝ)*r := by linarith only [(div_lt_iff₀ rp).mp (Nat.lt_floor_add_one (8*η/r)),small,ep]
  have gain : a/2*(N*r)≤a*N*r-16*η*(r*N) := by nlinarith only [mul_le_mul_of_nonneg_right gap (mul_pos pos rp).le]
  have bM : b*M=a/2 := by dsimp [b]; field_simp
  have cM : c*M≤a*η/4 := by
    have eq := (le_div_iff₀ (show 0<4*M by positivity)).mp (min_le_right (1/2:ℝ) (a*η/(4*M)))
    dsimp [c]; linarith only [eq]
  refine ⟨k,upper,?_,?_⟩
  · nlinarith only [gain,congrArg (fun x => x*((N:ℝ)*r)) bM]
  · have strict := mul_pos (mul_pos ap ep) pos
    nlinarith only [mul_le_mul_of_nonneg_right cM pos.le,mul_le_mul_of_nonneg_left len mp.le,
      mul_le_mul_of_nonneg_right gain (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left lower (mul_pos ap pos).le,strict]

#print axioms constants
#print axioms entropy
end PathBudget
