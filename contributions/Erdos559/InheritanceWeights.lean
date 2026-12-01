import Mathlib

namespace InheritanceWeights
open Finset
variable {V : Type*} [DecidableEq V]

/-- Simultaneous typicality on finitely many level sets controls an arbitrary
quantized nonnegative test. Small level sets cost an additive η fraction. -/
theorem weighted (B T : Finset V) (K : ℕ) (kpos : 0<K) (D : Fin K → Finset V)
    (d η : ℝ) (dp : 0≤d) (ep : 0≤η) (sub : ∀ i,D i⊆B)
    (good : ∀ i,η*B.card≤(D i).card → d*(D i).card≤(T∩D i).card) :
    let w := fun x => (univ.filter (fun i => x∈D i)).card/(K:ℝ)
    d*((∑ x∈B,w x)-η*B.card)≤∑ x∈T∩B,w x := by
  classical
  let n (x : V) := ((univ : Finset (Fin K)).filter (fun i => x∈D i)).card
  have eqn (U : Finset V) : (∑ x∈U,(n x:ℝ))=∑ i : Fin K,((U∩D i).card:ℝ) := by
    have h (x : V) : (n x:ℝ)=∑ i : Fin K,if x∈D i then (1:ℝ) else 0 := by simp [n]
    simp_rw [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [←filter_mem_eq_inter]
  have one (i : Fin K) : d*((D i).card-η*B.card)≤((T∩D i).card:ℝ) := by
    by_cases h : η*B.card≤(D i).card
    · apply le_trans _ (good i h)
      gcongr
      exact sub_le_self _ (mul_nonneg ep (Nat.cast_nonneg _))
    · exact (mul_nonpos_of_nonneg_of_nonpos dp (by linarith)).trans (Nat.cast_nonneg _)
  have boxes := sum_le_sum (s:=univ) (fun i _ => one i)
  have base : ∑ x∈B,(n x:ℝ)=∑ i : Fin K,((D i).card:ℝ) := by
    rw [eqn]; simp only [inter_eq_right.mpr (sub _)]
  have hits : ∑ x∈T∩B,(n x:ℝ)=∑ i : Fin K,((T∩D i).card:ℝ) := by
    rw [eqn]; simp only [inter_assoc,inter_eq_right.mpr (sub _)]
  dsimp only
  change d*((∑ x∈B,(n x:ℝ)/(K:ℝ))-η*B.card)≤∑ x∈T∩B,(n x:ℝ)/(K:ℝ)
  rw [←sum_div,←sum_div,base,hits]
  apply (le_div_iff₀ (Nat.cast_pos.mpr kpos)).mpr
  simp only [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at boxes
  calc _ = d*((∑ i : Fin K,((D i).card:ℝ))-(K:ℝ)*(η*B.card)) := by field_simp
       _ ≤ _ := by simpa only [mul_left_comm (K:ℝ) η] using boxes

end InheritanceWeights
