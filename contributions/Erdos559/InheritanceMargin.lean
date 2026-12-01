import Mathlib
namespace InheritanceMargin
open Real
/-- The exponential penalty is independent of the ambient class fraction.
That fraction enters only through how large the host must be. -/
theorem rates (N n r q h : ℕ) (p β γ κ : ℝ) (pp : 0≤p) (bp : 0<β) (gp : 0<γ)
    (ql : γ*n*p/40≤q) (rl : β*n/8≤r) (hu : (h:ℝ)≤3*n^2*p)
    (growth : 3*(N:ℝ)≤n^2*p) (logs : 8*log N≤48/β*n*p) (four : log 4≤n*p)
    (choice : 40*(3+48/β)/γ≤κ) :
    let L := 48/β*n*p
    4*exp (-κ*q+2*n*p)≤exp (-L) ∧ (h:ℝ)+2*r*log N+3*N≤r*L := by
  let L := 48/β*n*p
  have coeff : 0≤40*(3+48/β)/γ := by positivity
  have κp := coeff.trans choice
  have work := mul_le_mul ql choice coeff (Nat.cast_nonneg (α:=ℝ) q)
  have simplify : (γ*n*p/40)*(40*(3+48/β)/γ)=(3+48/β)*n*p := by field_simp <;> ring
  rw [simplify] at work
  have reserve := mul_le_mul_of_nonneg_right rl (show 0≤L by dsimp [L]; positivity)
  have reserve' : β*n/8*L=6*n^2*p := by dsimp [L]; field_simp; ring
  rw [reserve'] at reserve
  have lg := mul_le_mul_of_nonneg_right logs (Nat.cast_nonneg (α:=ℝ) r)
  constructor
  · calc 4*exp (-κ*q+2*n*p) = exp (log 4+(-κ*q+2*n*p)) := by rw [exp_add (log 4),exp_log (by norm_num : (0:ℝ)<4)]
         _ ≤ _ := exp_le_exp.mpr (by linarith only [work,four])
  · change _≤r*L
    change 8*log N*r≤L*r at lg
    linarith only [hu,growth,reserve,lg]
end InheritanceMargin
