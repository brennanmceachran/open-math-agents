import contributions.Erdos559.AdaptiveRowWalk
import contributions.Erdos559.AdaptiveRowTrace
namespace RowWordLaw
open Finset AdaptiveRowWalk AdaptiveRowCounting AdaptiveRowTrace InheritanceTypicalRows
variable {V U : Type*} [DecidableEq V] [DecidableEq U] (R : Rules V U)
noncomputable def reject (w : V → ℝ) := (R.bad w).subtype (fun x => x∈R.rows)
noncomputable def advance (w : V → ℝ) (x : R.rows) := R.next w x.val
noncomputable def skipped (n : ℕ) (f : Fin n → R.rows) := misses (reject R) (advance R) n (fun _ => 0) f

theorem mgf (z : ℝ) (zp : 1≤z) (ep : 0≤R.eta)
    (lo : Lower R.rows R.cols R.neighbors R.eta R.density)
    (hi : Upper R.rows R.cols R.neighbors R.eta R.upper) (n t : ℕ) :
    let F := univ.filter (fun f : Fin n → R.rows => t ≤ skipped R n f)
    (F.card:ℝ)*z^t≤((R.rows.card:ℝ)*(1+(R.mesh+1:ℝ)*R.eta*(z-1)))^n := by
  have nz : 0≤z-1 := by linarith
  apply tail (reject R) (advance R) z _ zp (by positivity)
  intro s
  have count : (reject R s).card≤(R.bad s).card := by
    unfold reject; rw [card_subtype]; exact card_le_card (filter_subset ..)
  have cap := (Nat.cast_le.mpr count : ((reject R s).card:ℝ)≤(R.bad s).card).trans
    (few R.rows R.cols R.neighbors R.eta R.density R.upper lo hi ep R.mesh s)
  simp only [Fintype.card_coe]
  linarith only [mul_le_mul_of_nonneg_right cap nz]

theorem deficit (f : ℕ → R.rows) (t : ℕ)
    (ep : 0≤R.eta) (dp : 0≤R.density) (up : 0≤R.upper) (sp : 0≤R.step) (kp : 0<R.mesh)
    (E : Finset V) (eb : E⊆R.cols) :
    let m := skipped R t (fun i => f i.val)
    2*R.step*((t:ℝ)*R.density*E.card-∑ i∈range t,((R.neighbors (f i).val∩E).card:ℝ))≤
      (2*R.step*((m:ℝ)*R.density+t*R.density*(R.eta+1/R.mesh))+1+R.step^2*t*(R.upper+R.density^2))*R.cols.card := by
  let a := fun i => (f i).val
  let w := R.walk a
  let m := skipped R t (fun j => f j.val)
  have ident (i : ℕ) : state (advance R) (fun _ => 0) f i=w i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [state,ih]; rfl
  have cnt : (m:ℝ)=∑ i∈range t,if a i∈R.bad (w i) then (1:ℝ) else 0 := by
    have h := AdaptiveRowTrace.count (reject R) (advance R) (fun _ => 0) f t
    simp only [ident,reject,mem_subtype] at h
    exact_mod_cast h
  have rates : (∑ i∈range t,R.rate (w i) (a i))=(t:ℝ)*R.density-(m:ℝ)*R.density := by
    have term (i) : R.rate (w i) (a i)=R.density-(if a i∈R.bad (w i) then (1:ℝ) else 0)*R.density := by
      unfold Rules.rate; split <;> simp_all only [if_pos,if_neg,one_mul,zero_mul,sub_self,sub_zero]
    simp_rw [term,sum_sub_distrib,←sum_mul,←cnt,sum_const,card_range,nsmul_eq_mul]
  have h := R.inequality a t (fun i _ => (f i).property) ep dp up sp kp E eb
  change 2*R.step*((∑ i∈range t,R.rate (w i) (a i))*E.card-_)≤_ at h
  rw [rates] at h
  have b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card eb) : (E.card:ℝ)≤R.cols.card)
    (show 0≤2*R.step*(m:ℝ)*R.density by positivity)
  dsimp only
  change _≤(2*R.step*((m:ℝ)*R.density+_)+_+_)*_
  linarith only [h,b]
end RowWordLaw
