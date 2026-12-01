import contributions.Erdos559.SampledLowerPairs
import contributions.Erdos559.RowSamplingScales
namespace OneSidedSampling
open Finset Real AdaptiveRowWalk InheritanceTypicalRows SampledLowerPairs
open scoped Classical
variable {V U : Type*} [DecidableEq V] [DecidableEq U]

/-- Exponentially few q-subsets lose lower regularity on one side. The input
regularity tolerance is independent of class size and sampling density. -/
theorem universal (θ g κ : ℝ) (hp : 0<θ) (gp : 0<g) (cp : 0<κ) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (U V : Type*) [DecidableEq U] [DecidableEq V] (A : Finset U) (B : Finset V) (T : U → Finset V)
      (p d : ℝ) (q : ℕ),0<p → p≤1 → 0≤d → d≤2*p → C≤p*q → 2*q≤A.card →
      Lower A B T η d → Upper A B T η (2*p) →
      let bad := (A.powersetCard q).filter (fun S => ¬Lower S B T θ (d-g*p))
      (bad.card:ℝ)≤exp (-κ*q)*(A.card.choose q:ℝ) := by
  classical
  let ρ := g*θ
  let b := ρ/32
  have rp : 0<ρ := mul_pos gp hp
  have bp : 0<b := by dsimp [b]; positivity
  let K := ⌊32/ρ⌋₊+1
  have Kp : 0<K := Nat.succ_pos _
  have Kp' : 0<(K:ℝ) := Nat.cast_pos.mpr Kp
  have mesh : 1/(K:ℝ)≤ρ/32 := by
    have bound : 32/ρ<(K:ℝ) := by simpa [K] using Nat.lt_floor_add_one (32/ρ)
    apply (div_le_iff₀ Kp').mpr
    linarith only [(div_lt_iff₀ rp).mp bound]
  let L := 2*(κ+3)/(b*θ)
  have lp : 0<L := by dsimp [L]; positivity
  let η := min (ρ/32) (1/((K+1:ℝ)*exp L))
  have ep : 0<η := lt_min (by positivity) (by positivity)
  let C := max (2/(b*θ)) (2/(b*θ*ρ))
  have cpos : 0<C := lt_of_lt_of_le (by positivity : 0<2/(b*θ)) (le_max_left ..)
  refine ⟨η,C,ep,cpos,?_⟩
  intro U V _ _ A B T p d q pp p1 dp dc size half lo hi
  let R : Rules V U := ⟨A,B,T,η,d,2*p,b,K⟩
  change ((badSets R q θ (d-g*p)).card:ℝ)≤_
  have z : 1≤exp L := one_le_exp lp.le
  have cap : 1+((K:ℝ)+1)*η*(exp L-1)≤2 := by
    have h : η*(((K:ℝ)+1)*exp L)≤1 := (le_div_iff₀ (show 0<((K:ℝ)+1)*exp L by positivity)).mp (min_le_right (ρ/32) _)
    nlinarith only [h,mul_nonneg (by positivity : 0≤(K:ℝ)+1) ep.le]
  have frac : 0≤exp (-κ*q)/(4:ℝ)^q := by positivity
  apply (transfer R q half θ (d-g*p) _ frac ?_).trans_eq
  · field_simp <;> rfl
  · intro t tq large
    have small := (div_le_iff₀ (mul_pos bp hp)).mp ((le_max_left _ _).trans size)
    have enough := (div_le_iff₀ (mul_pos (mul_pos bp hp) rp)).mp ((le_max_right _ _).trans size)
    have bt : 2≤b*(t:ℝ) := by
      nlinarith only [small,mul_le_mul_of_nonneg_right p1 (show 0≤q*(b*θ) by positivity),
        mul_le_mul_of_nonneg_left large bp.le]
    have tp : 0<t := by
      by_contra! h
      have hz : t=0 := by omega
      rw [hz,Nat.cast_zero,mul_zero] at bt
      norm_num at bt
    have budget := RowSamplingScales.budget t p d (2*p) (d-g*p) θ b b (η+1/(K:ℝ))
      pp.le p1 dp dc le_rfl bp bp.le (by positivity) ρ rp (by dsimp [ρ]; linarith only)
      (by dsimp [b]; linarith) (by linarith only [min_le_left (ρ/32) (1/((K+1:ℝ)*exp L)),mesh])
      (by dsimp [b]; linarith) (by
        linarith only [enough,mul_le_mul_of_nonneg_left large (show 0≤b*p*ρ by positivity)])
    have mass := PoorRowWords.count R t ⌊b*t⌋₊ tp θ (d-g*p) (exp L) (by change d-g*p≤d; nlinarith only [mul_pos gp pp])
      z ep.le dp (by change 0≤2*p; positivity) bp Kp lo hi budget
    have entropy := RowSamplingScales.entropy t q θ b κ L large tq bp lp.le bt (by dsimp [L]; field_simp; linarith)
    have bound : (A.card*(1+((K:ℝ)+1)*η*(exp L-1)))^t≤(A.card:ℝ)^t*2^t := by
      rw [←mul_pow]; apply pow_le_pow_left₀ (by positivity); exact mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)
    have a1 := mul_le_mul_of_nonneg_right (mass.trans bound) (show 0≤(4:ℝ)^q by positivity)
    have a2 := mul_le_mul_of_nonneg_left entropy (show 0≤(A.card:ℝ)^t by positivity)
    change _≤(exp (-κ*q)/4^q*(A.card:ℝ)^t)
    rw [div_mul_eq_mul_div,le_div_iff₀ (show 0<(4:ℝ)^q by positivity)]
    apply le_of_mul_le_mul_right _ (show 0<(exp L)^⌊b*t⌋₊ by positivity)
    linarith only [a1,a2]
theorem sample (θ g κ : ℝ) (hp : 0<θ) (gp : 0<g) (cp : 0<κ) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (A : Finset U) (B : Finset V) (T : U → Finset V)
      (p d : ℝ) (q : ℕ),0<p → p≤1 → 0≤d → d≤2*p → C≤p*q → 2*q≤A.card →
      Lower A B T η d → Upper A B T η (2*p) →
      let bad := (A.powersetCard q).filter (fun S => ¬Lower S B T θ (d-g*p))
      (bad.card:ℝ)≤exp (-κ*q)*(A.card.choose q:ℝ) := by
  obtain ⟨η,C,ep,Cp,all⟩ := universal θ g κ hp gp cp
  exact ⟨η,C,ep,Cp,all U V⟩
end OneSidedSampling
