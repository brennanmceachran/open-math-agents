import OMAReductions.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1
import Mathlib

/-! Finite excursions and deterministic scale selection for the planar cover-time lower bound.
Credit: @brennanmceachran. -/

namespace OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H1_R1

open MeasureTheory Filter
open scoped Topology
/-- Finite excursion estimate. Each of the m rounds gets two legs of at most t steps.
The radial potential at distance d is log(1024(d²−1)) on all boundaries used below. -/
def H1 : Prop :=
  ∀ (n m t T : ℕ) (R S b u : ℝ), 2≤n → 4*(n:ℝ)<R → R+1<S → 0<t → m*(2*t)≤T →
    0≤1-b → 0≤u →
    let F := fun d : ℝ => Real.log (1024*(d^2-1))
    (F (R+1)-F (2*n-1))/(F S-F (2*n-1)) + ((R+1)^2+(S+1)^2)/t ≤ b →
    F (3*n)/F (R-n) ≤ u →
    (1-b)^m-9*(n:ℝ)^2*u^m ≤ (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)
        {s : ℕ → ℤ × ℤ | Erdos1164.Covers (fun k (s : ℕ → ℤ × ℤ) => s k)
          T s (Erdos1164.openDisc n)}).toReal

/-- Pure radius/time selection. A workable choice is R=exp((1+h+h²)log n),
S=exp(q(log n)²/(2(1+h))) and t=floor(T/(2m)). -/
def H2 : Prop :=
  ∀ q : ℚ, 0<q → ∀ h : ℝ, 0<h → h<1 → ∀ᶠ n : ℕ in atTop,
    let m := ⌈((2+h)*(1+h)/h)*Real.log (n:ℝ)⌉₊
    let b := (2*h*(1+2*h)^2/(q:ℝ))/Real.log (n:ℝ)
    let T := ⌊Real.exp ((q:ℝ)*Real.log n^2)⌋₊
    let F := fun d : ℝ => Real.log (1024*(d^2-1))
    ∃ (R S : ℝ) (t : ℕ), 2≤n ∧ 4*(n:ℝ)<R ∧ R+1<S ∧ 0<t ∧ m*(2*t)≤T ∧ 0≤1-b ∧
      (F (R+1)-F (2*n-1))/(F S-F (2*n-1)) + ((R+1)^2+(S+1)^2)/t ≤ b ∧
      F (3*n)/F (R-n) ≤ 1/(1+h)

theorem missed (a D : ℝ) (m : ℕ) (ha : a≤1) (hD : 0≤D) :
    D*(1-a)^m ≤ D*Real.exp (-(m:ℝ)*a) := by
  have h := Real.add_one_le_exp (-a)
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr ha) (show 1-a ≤ Real.exp (-a) by linarith) m
  rw [← Real.exp_nat_mul] at hp
  rw [show -(m:ℝ)*a = (m:ℝ)*(-a) by ring]
  exact mul_le_mul_of_nonneg_left hp hD

theorem survival (b : ℝ) (m : ℕ) (hb : b<1) :
    Real.exp (-((m:ℝ)*b/(1-b))) ≤ (1-b)^m := by
  have h : 0<1-b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hlog
  have L : -(b/(1-b)) ≤ Real.log (1-b) := by
    have eqv : (1-b)⁻¹-1=b/(1-b) := by field_simp; ring
    linarith
  have p := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left L (Nat.cast_nonneg m))
  rw [Real.exp_nat_mul (Real.log (1-b)),Real.exp_log h] at p
  rwa [show -((m:ℝ)*b/(1-b))=(m:ℝ)*(-(b/(1-b))) by ring]

theorem scaling (D b u cover : ℕ → ℝ) (M : ℕ → ℕ) (L : ℝ)
    (pos : ∀ᶠ n in atTop, 0<D n) (below : ∀ᶠ n in atTop, b n<1)
    (misspos : ∀ᶠ n in atTop, 0≤u n)
    (small : Tendsto b atTop (𝓝 0))
    (scale : Tendsto (fun n => (M n:ℝ)*b n) atTop (𝓝 L))
    (vanish : Tendsto (fun n => (M n:ℝ)*(1-u n)-Real.log (D n)) atTop atTop)
    (finite : ∀ᶠ n in atTop, (1-b n)^(M n)-D n*(u n)^(M n)≤cover n)
    (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop, Real.exp (-L)-ε ≤ cover n := by
  have denom : Tendsto (fun n => 1-b n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub small
  have good := Real.continuous_exp.continuousAt.tendsto.comp ((scale.div denom one_ne_zero).neg)
  have surv : Tendsto (fun n => Real.exp (-((M n:ℝ)*b n/(1-b n)))) atTop (𝓝 (Real.exp (-L))) := by
    simpa only [div_one,Function.comp_def,Pi.div_apply,Pi.neg_apply] using good
  have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp vanish
  have lim := surv.sub decay
  have ev : ∀ᶠ n : ℕ in atTop, Real.exp (-L)-ε <
      Real.exp (-((M n:ℝ)*b n/(1-b n)))-Real.exp (-((M n:ℝ)*(1-u n)-Real.log (D n))) := by
    exact lim.eventually_const_lt (by simpa using hε)
  filter_upwards [pos,below,misspos,finite,ev] with n hD hb hu hfin hlow
  have hit := survival (b n) (M n) hb
  have miss := missed (1-u n) (D n) (M n) (by linarith) hD.le
  rw [sub_sub_cancel] at miss
  have E : Real.exp (-((M n:ℝ)*(1-u n)-Real.log (D n))) =
      D n*Real.exp (-(M n:ℝ)*(1-u n)) := by
    rw [show -((M n:ℝ)*(1-u n)-Real.log (D n))=Real.log (D n)+(-(M n:ℝ)*(1-u n)) by ring,
      Real.exp_add,Real.exp_log hD]
  rw [E] at hlow
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1.H1 := by
  intro hfinite hradii q hq ε hε
  let rounds (A : ℝ) (n : ℕ) := ⌈A*Real.log (n:ℝ)⌉₊
  have fixed (A B u : ℝ) (hA : 0 < A) (hu : 0≤u) (hu1 : u≤1) (gap : 2 < A*(1-u))
      (cover : ℕ → ℝ) (fin : ∀ᶠ n : ℕ in atTop,
        (1-B/Real.log n)^(rounds A n)-9*(n:ℝ)^2*u^(rounds A n) ≤ cover n)
      (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop, Real.exp (-(A*B))-ε ≤ cover n := by
    have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have small : Tendsto (fun n : ℕ => B/Real.log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
    have rat := (tendsto_nat_ceil_mul_div_atTop hA.le).comp hl
    have prod : Tendsto (fun n : ℕ => (rounds A n:ℝ)*(B/Real.log n)) atTop (𝓝 (A*B)) := by
      convert rat.mul_const B using 1 <;> try rfl
      funext n
      dsimp [rounds,Function.comp_def]
      ring
    have nn : ∀ᶠ n : ℕ in atTop, (0:ℝ)<n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact_mod_cast (show 0<n by omega)
    have drift := (hl.const_mul_atTop (sub_pos.mpr gap)).atTop_add (tendsto_const_nhds (x:=-Real.log 9))
    have growth : Tendsto (fun n : ℕ => (rounds A n:ℝ)*(1-u)-Real.log (9*(n:ℝ)^2)) atTop atTop := by
      apply tendsto_atTop_mono' _ _ drift
      filter_upwards [nn] with n hn
      have lo := mul_le_mul_of_nonneg_right (Nat.le_ceil (A*Real.log (n:ℝ))) (sub_nonneg.mpr hu1)
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hn.ne'),Real.log_pow]
      change (A*(1-u)-2)*Real.log n-Real.log 9 ≤ _
      change A*Real.log n*(1-u) ≤ (rounds A n:ℝ)*(1-u) at lo
      push_cast
      linarith only [lo]
    exact scaling (fun n => 9*(n:ℝ)^2) (fun n => B/Real.log n) (fun _ => u) cover (rounds A) (A*B)
      (nn.mono (fun n hn => by positivity))
      (small.eventually_lt_const (by norm_num)) (Eventually.of_forall fun _ => hu)
      small prod growth fin ε hε
  let A := fun h : ℝ => (2+h)*(1+h)/h
  let B := fun h q : ℝ => 2*h*(1+2*h)^2/q
  have calibrate (q : ℝ) (hq : 0<q) (cover : ℕ → ℝ)
      (fin : ∀ h : ℝ, 0<h → h<1 → ∀ᶠ n : ℕ in atTop,
        (1-B h q/Real.log n)^(rounds (A h) n)-9*(n:ℝ)^2*(1/(1+h))^(rounds (A h) n) ≤ cover n)
      (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop, Real.exp (-4/q)-ε ≤ cover n := by
    let g := fun h : ℝ => Real.exp (-(2*(2+h)*(1+h)*(1+2*h)^2/q))
    have cont : ContinuousAt g 0 := by dsimp [g]; fun_prop
    have g0 : g 0 = Real.exp (-4/q) := by dsimp [g]; congr 1; ring
    obtain ⟨d,hd,rad⟩ := Metric.continuousAt_iff.mp cont (ε/2) (by linarith)
    obtain ⟨h,hpos,hle⟩ := exists_between (lt_min hd zero_lt_one)
    have close := rad (show dist h 0 < d by simpa [Real.dist_eq,abs_of_pos hpos] using (lt_min_iff.mp hle).1)
    rw [g0,Real.dist_eq,abs_lt] at close
    have h1 : 0<1+h := by linarith
    have Mpos : 0<A h := by unfold A; positivity
    have identity : A h*(1-1/(1+h))=2+h := by unfold A; field_simp; ring
    have factor : Real.exp (-(A h*B h q))=g h := by dsimp [A,B,g]; congr 1; field_simp <;> ring
    have e := fixed (A h) (B h q) (1/(1+h)) Mpos (by positivity)
      ((div_le_one h1).mpr (by linarith)) (by rw [identity]; linarith)
      _ (fin h hpos (lt_min_iff.mp hle).2) (ε/2) (by linarith)
    rw [factor] at e
    filter_upwards [e] with n hn
    linarith [close.1]
  refine calibrate (q:ℝ) (by exact_mod_cast hq) _ ?_ ε hε
  intro h hp hlt
  filter_upwards [hradii q hq h hp hlt] with n hn
  obtain ⟨R,S,t,hn,hR,hS,ht,hT,hb,hfail,havoid⟩ := hn
  exact hfinite n _ t _ R S _ _ hn hR hS ht hT hb (by positivity) hfail havoid

end OMA.R_Erdos1164_erdos_1164_variants_dembo_peres_rosen_zeitouni_R1_H1_R1
