import contributions.Erdos559.InheritanceDescent
import contributions.Erdos559.InheritanceLevelTests

namespace SampledRowDiscrepancy
open Finset InheritanceDescent InheritanceLevelTests
variable {V : Type*} [DecidableEq V]

def gradient (T : Finset V) (d : ℝ) (x : V) := (if x∈T then 1 else 0)-d

theorem dot (B T : Finset V) (d : ℝ) (w : V → ℝ) :
    (∑ x∈B,gradient T d x*w x)=(∑ x∈T∩B,w x)-d*(∑ x∈B,w x) := by
  simp only [gradient,sub_mul,sum_sub_distrib,←mul_sum,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,inter_comm B T]

theorem energy (B T : Finset V) (d : ℝ) (dp : 0≤d) :
    (∑ x∈B,(gradient T d x)^2)≤(T∩B).card+B.card*d^2 := by
  calc _ ≤ ∑ x∈B,((if x∈T then (1:ℝ) else 0)+d^2) := by
            apply sum_le_sum
            intro x _
            unfold gradient
            split <;> nlinarith
       _ = _ := by simp [sum_add_distrib,←filter_mem_eq_inter,inter_comm B T]

/-- Uniform test against every column subset after observing a row sequence.
For a skipped row use T=∅ and d=0. All parameter errors are explicit. -/
theorem lower (B : Finset V) (T : ℕ → Finset V) (d : ℕ → ℝ) (step err cap : ℝ) (sp : 0 ≤ step)
    (K t : ℕ) (kp : 0<K) (η : ℝ) (ep : 0≤η)
    (dp : ∀ i,0≤d i) (small : ∀ i<t,d i*((η+1/K)*B.card)≤err)
    (degree : ∀ i<t,((T i∩B).card:ℝ)+B.card*(d i)^2≤cap)
    (good : ∀ i<t,let w := weights (fun j => gradient (T j) (d j)) step i
      ∀ k,η*B.card≤(levels B K w k).card → d i*(levels B K w k).card≤(T i∩levels B K w k).card) :
    ∀ E⊆B,2*step*((∑ i∈range t,d i)*E.card-∑ i∈range t,((T i∩E).card:ℝ))≤
      2*step*t*err+B.card+step^2*t*cap := by
  intro E eb
  let g := fun i => gradient (T i) (d i)
  let w := weights g step
  let a (x : V) : ℝ := if x∈E then 1 else 0
  have cmp : ∀ x∈B,0≤a x ∧ a x≤1 := by intro x _; dsimp [a]; split <;> norm_num
  have reg := regret B g step t a cmp
  have cost := sum_le_sum (s:=range t) (fun i hi => (energy B (T i) (d i) (dp i)).trans (degree _ (mem_range.mp hi)))
  have cost' : ∑ i∈range t,∑ x∈B,(g i x)^2≤t*cap := by simpa using cost
  have test (i) (hi : i∈range t) : -err≤∑ x∈B,g i x*w i x := by
    obtain ht := mem_range.mp hi
    have hh := InheritanceLevelTests.lower B (T i) K kp (w i) (fun x _ => bounded ..) (d i) η (dp i) ep (good i ht)
    rw [dot]
    linarith only [hh,small i ht]
  have test' : -(t*err)≤∑ i∈range t,∑ x∈B,g i x*w i x := by
    simpa using sum_le_sum (s:=range t) test
  have comp (i) : (∑ x∈B,g i x*a x)=((T i∩E).card:ℝ)-d i*E.card := by
    rw [dot]
    have h1 : (T i∩B)∩E=T i∩E := by rw [inter_assoc,inter_eq_right.mpr eb]
    simp [a,←filter_mem_eq_inter,inter_eq_right.mpr eb,←h1]
  have dist : (∑ x∈B,(a x)^2)≤(B.card:ℝ) := by
    calc _ ≤ ∑ _x∈B,(1:ℝ) := sum_le_sum (fun x _ => by dsimp [a]; split <;> norm_num)
         _ = _ := by simp
  change 2*step*(∑ i∈range t,∑ x∈B,g i x*(w i x-a x))≤_ at reg
  simp_rw [mul_sub,sum_sub_distrib,comp] at reg
  rw [sum_sub_distrib,←sum_mul] at reg
  linarith only [reg,mul_le_mul_of_nonneg_left test' (show 0≤2*step by positivity),dist,
    mul_le_mul_of_nonneg_left cost' (sq_nonneg step)]
end SampledRowDiscrepancy
