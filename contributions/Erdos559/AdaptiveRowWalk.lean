import contributions.Erdos559.InheritanceTypicalRows
import contributions.Erdos559.AdaptiveRowCounting
namespace AdaptiveRowWalk
open Finset InheritanceDescent InheritanceTypicalRows InheritanceLevelTests SampledRowDiscrepancy
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
structure Rules (V U : Type*) [DecidableEq V] [DecidableEq U] where
  rows : Finset U
  cols : Finset V
  neighbors : U → Finset V
  eta : ℝ
  density : ℝ
  upper : ℝ
  step : ℝ
  mesh : ℕ

namespace Rules
variable (R : Rules V U)
noncomputable def bad (w : V → ℝ) := rejects R.rows R.cols R.neighbors R.eta R.density R.upper R.mesh w
noncomputable def seen (w : V → ℝ) (x : U) := if x∈R.bad w then ∅ else R.neighbors x
noncomputable def rate (w : V → ℝ) (x : U) := if x∈R.bad w then 0 else R.density
noncomputable def next (w : V → ℝ) (x : U) (y : V) :=
  clip (w y-R.step*gradient (R.seen w x) (R.rate w x) y)
noncomputable def walk (f : ℕ → U) : ℕ → V → ℝ
  | 0,_ => 0
  | n+1,y => R.next (walk f n) (f n) y

theorem inequality (f : ℕ → U) (t : ℕ) (input : ∀ i<t,f i∈R.rows)
    (ep : 0≤R.eta) (dp : 0≤R.density) (up : 0≤R.upper) (sp : 0≤R.step) (kp : 0<R.mesh) :
    let B := R.cols
    let D := fun i => R.rate (R.walk f i) (f i)
    ∀ E⊆B,2*R.step*((∑ i∈range t,D i)*E.card-∑ i∈range t,((R.neighbors (f i)∩E).card:ℝ))≤
      2*R.step*t*(R.density*((R.eta+1/R.mesh)*B.card))+B.card+R.step^2*t*((R.upper+R.density^2)*B.card) := by
  classical
  let w := R.walk f
  let D := fun i => R.rate (w i) (f i)
  let T := fun i => R.seen (w i) (f i)
  have ident (i : ℕ) : weights (fun j => gradient (T j) (D j)) R.step i=w i := by
    induction i with
    | zero => rfl
    | succ i ih => funext y; simp only [weights,ih]; rfl
  have ok (i) (hi : i<t) (h : f i∉R.bad (w i)) :
      ((R.neighbors (f i)∩R.cols).card:ℝ)≤R.upper*R.cols.card ∧
      ∀ k,R.eta*R.cols.card≤(levels R.cols R.mesh (w i) k).card →
        R.density*(levels R.cols R.mesh (w i) k).card≤(R.neighbors (f i)∩levels R.cols R.mesh (w i) k).card := by
    constructor
    · by_contra! no
      exact h (mem_union_left _ (mem_filter.mpr ⟨input i hi,no⟩))
    · intro k big
      by_contra! no
      apply h
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨k,mem_univ _,by simp only [if_pos big]; exact mem_filter.mpr ⟨input i hi,no⟩⟩
  have go := SampledRowDiscrepancy.lower R.cols T D R.step (R.density*((R.eta+1/R.mesh)*R.cols.card))
    ((R.upper+R.density^2)*R.cols.card) sp R.mesh t kp R.eta ep
    (fun i => by dsimp [D,rate]; split <;> positivity)
    (fun i _ => by dsimp [D,rate]; split <;> first | exact le_rfl | simp; positivity)
    (fun i hi => by
      by_cases b : f i∈R.bad (w i)
      · simp only [T,D,seen,rate,if_pos b,empty_inter,card_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero]; positivity
      · simp only [T,D,seen,rate,if_neg b]
        linarith only [(ok i hi b).1])
    (fun i hi => by
      rw [ident]
      by_cases b : f i∈R.bad (w i)
      · simp [D,rate,b]
      · simpa only [D,T,rate,seen,if_neg b] using (ok i hi b).2)
  dsimp only
  intro E eb
  apply le_trans _ (go E eb)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  apply sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply card_le_card
  apply inter_subset_inter_right
  dsimp [T,seen]; split <;> simp

end Rules
end AdaptiveRowWalk
