import contributions.Erdos559.SteinerMatchExist
import contributions.Erdos559.SteinerJointHost

namespace SteinerMatchExist
open Finset Filter Topology Real SteinerMatchingLaw
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bound uniform in the design for the density range pN ≥ √N. -/
theorem scaled_event (S : Finset (Finset V)) (q : ℕ) (q2 : 2≤q) (qN : q≤Fintype.card V)
    (size : ∀ B∈S, B.card=q) (unique : ∀ x y : V, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (p η : ℝ) (pp : 0<p) (p1 : p≤1) (ep : 0<η) (e1 : η≤1) (den : sqrt (Fintype.card V) ≤ p*Fintype.card V)
    (large : 2*(q:ℝ) ≤ tolerance q η*sqrt (Fintype.card V)) :
    let N := Fintype.card V
    let D := p*(((N-1)/(q-1):ℕ):ℝ)
    let a := (tolerance q η)^2/(8*q)
    ∃ E⊆S.powerset, (∑ Y∈E, SteinerSampling.wt S Y p) ≤ N*(2*exp (-(a*sqrt N))) ∧
        ∀ Y∈S.powerset\E, HasMatchings Y D η := by
  let N := Fintype.card V
  let d := (N-1)/(q-1)
  let β := tolerance q η
  have bp : 0<β := (tolerance_bounds q η ep e1).1
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have npos : 0<N := by dsimp [N]; omega
  have dp : 0<d := Nat.div_pos (by dsimp [N]; omega) (by omega)
  have floor := SteinerRegularConstants.floor_mass (N-1) (q-1) (by dsimp [N]; omega) (by omega)
  change N-1≤2*(q-1)*d at floor
  have nn : N≤2*q*d := by
    have eq : q=(q-1)+1 := by omega
    calc N ≤ 2*(q-1)*d+1 := by omega
         _ ≤ 2*((q-1)+1)*d := by nlinarith only [dp]
         _ = 2*q*d := by rw [←eq]
  have nr : (N:ℝ)≤2*(q:ℝ)*d := by exact_mod_cast nn
  have mean : sqrt N≤2*q*(p*d) := by
    change sqrt N≤p*N at den
    linarith only [den,mul_le_mul_of_nonneg_left nr pp.le]
  have grow : 1≤β*(p*d) := by
    apply le_of_mul_le_mul_left _ (show 0<2*(q:ℝ) by positivity)
    change 2*(q:ℝ)≤β*sqrt N at large
    linarith only [large,mul_le_mul_of_nonneg_left mean bp.le]
  obtain ⟨E,sub,rate,ok⟩ := matching_event S q q2 qN size unique p η pp p1 ep e1 grow
  refine ⟨E,sub,rate.trans ?_,ok⟩
  gcongr
  change -(β^2*(p*d))/4 ≤ -(β^2/(8*q)*sqrt N)
  rw [div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ (show 0<8*(q:ℝ) by positivity)
  field_simp
  nlinarith only [mean,mul_le_mul_of_nonneg_left mean (sq_nonneg β)]

theorem whp (q : ℕ) (q2 : 2≤q) (η : ℝ) (ep : 0<η) (e1 : η≤1) (z : ℝ) (zp : 0<z) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset (Finset (Fin n))) (p : ℝ), 0<p → p≤1 → sqrt n≤p*n →
      (∀ B∈S, B.card=q) → (∀ x y : Fin n, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) →
      ∃ E⊆S.powerset, (∑ Y∈E, SteinerSampling.wt S Y p)<z ∧
      ∀ Y∈S.powerset\E, HasMatchings Y (p*(((n-1)/(q-1):ℕ):ℝ)) η := by
  let β := tolerance q η
  have bp : 0<β := (tolerance_bounds q η ep e1).1
  have positive : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have rate := SteinerJointHost.degree_rate (β^2/(8*q)) (by positivity)
  have grows := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop q, rate.eventually_lt_const zp,grows.eventually_ge_atTop (2*q/β)] with n nbig err room
  change 2*(q:ℝ)/β≤ sqrt n at room
  intro S p pp p1 den size uniq
  obtain ⟨E,sub,h,ok⟩ := scaled_event S q q2 (by simpa using nbig) size uniq p η pp p1 ep e1
    (by simpa using den) (by simp only [Fintype.card_fin]; change 2*(q:ℝ)≤β*sqrt n; linarith only [(div_le_iff₀ bp).mp room])
  simp only [Fintype.card_fin] at h ok
  exact ⟨E,sub,h.trans_lt err,ok⟩
#print axioms whp
end SteinerMatchExist
