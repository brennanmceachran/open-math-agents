import contributions.Erdos559.SampledRowDiscrepancy

namespace InheritanceTypicalRows
open Finset InheritanceLevelTests
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
def Lower (A : Finset U) (B : Finset V) (T : U → Finset V) (η d : ℝ) :=
  ∀ X⊆A,η*A.card≤X.card → ∀ C⊆B,η*B.card≤C.card →
    d*C.card*X.card≤∑ x∈X,((T x∩C).card:ℝ)
def Upper (A : Finset U) (B : Finset V) (T : U → Finset V) (η u : ℝ) :=
  ∀ X⊆A,η*A.card≤X.card → (∑ x∈X,((T x∩B).card:ℝ))≤u*B.card*X.card

noncomputable def lowBad (A : Finset U) (C : Finset V) (T : U → Finset V) (d : ℝ) :=
  A.filter (fun x => ((T x∩C).card:ℝ)<d*C.card)
noncomputable def highBad (A : Finset U) (B : Finset V) (T : U → Finset V) (u : ℝ) :=
  A.filter (fun x => u*B.card<((T x∩B).card:ℝ))

theorem fewLow (A : Finset U) (B C : Finset V) (T : U → Finset V) (η d : ℝ)
    (reg : Lower A B T η d) (cb : C⊆B) (big : η*B.card≤C.card) (ep : 0≤η) :
    ((lowBad A C T d).card:ℝ)≤η*A.card := by
  by_contra! many
  let X := lowBad A C T d
  have xp : 0<(X.card:ℝ) := (mul_nonneg ep (Nat.cast_nonneg _)).trans_lt many
  have ne : X.Nonempty := card_pos.mp (Nat.cast_pos.mp xp)
  have h := sum_lt_sum_of_nonempty ne (fun x hx => (mem_filter.mp hx).2)
  have h' := reg X (filter_subset ..) many.le C cb big
  simp only [sum_const,nsmul_eq_mul] at h
  linarith only [h,h']

theorem fewHigh (A : Finset U) (B : Finset V) (T : U → Finset V) (η u : ℝ)
    (reg : Upper A B T η u) (ep : 0≤η) : ((highBad A B T u).card:ℝ)≤η*A.card := by
  by_contra! many
  let X := highBad A B T u
  have xp : 0<(X.card:ℝ) := (mul_nonneg ep (Nat.cast_nonneg _)).trans_lt many
  have ne : X.Nonempty := card_pos.mp (Nat.cast_pos.mp xp)
  have h := sum_lt_sum_of_nonempty ne (fun x hx => (mem_filter.mp hx).2)
  have h' := reg X (filter_subset ..) many.le
  simp only [sum_const,nsmul_eq_mul] at h
  linarith only [h,h']

noncomputable def rejects (A : Finset U) (B : Finset V) (T : U → Finset V) (η d u : ℝ)
    (K : ℕ) (w : V → ℝ) := highBad A B T u ∪ (univ:Finset (Fin K)).biUnion (fun i =>
      if η*B.card≤(levels B K w i).card then lowBad A (levels B K w i) T d else ∅)

theorem few (A : Finset U) (B : Finset V) (T : U → Finset V) (η d u : ℝ)
    (reg : Lower A B T η d) (cap : Upper A B T η u) (ep : 0≤η) (K : ℕ) (w : V → ℝ) :
    ((rejects A B T η d u K w).card:ℝ)≤(K+1:ℝ)*(η*A.card) := by
  unfold rejects
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  push_cast
  have bounded : (↑((univ:Finset (Fin K)).biUnion (fun i =>
      if η*B.card≤(levels B K w i).card then lowBad A (levels B K w i) T d else ∅)).card:ℝ)≤K*(η*A.card) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    push_cast
    calc _ ≤ ∑ _i : Fin K,η*A.card := by
              apply sum_le_sum
              intro i _
              split
              · exact fewLow A B _ T η d reg (filter_subset ..) ‹_› ep
              · simpa using mul_nonneg ep (Nat.cast_nonneg (α:=ℝ) A.card)
         _ = _ := by simp
  linarith only [bounded,fewHigh A B T η u cap ep]
end InheritanceTypicalRows
