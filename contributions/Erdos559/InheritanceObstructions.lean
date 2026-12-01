import Mathlib

namespace InheritanceObstructions
open Finset
variable {V : Type*} [DecidableEq V]
def ends (e : V × V) : Finset V := {e.1,e.2}

/-- When no set of at most 2(r−1) vertices hits all bad ordered pairs,
choose r obstructions with disjoint endpoints. Diagonal pairs are allowed. -/
theorem matching (bad : V × V → Prop) (r : ℕ)
    (survive : ∀ B : Finset V,B.card<2*r-1 → ∃ e,bad e ∧ Disjoint (ends e) B) :
    ∃ F : Finset (V × V),F.card=r ∧ (∀ e∈F,bad e) ∧ (F:Set (V × V)).PairwiseDisjoint ends := by
  classical
  have build (i) (le : i≤r) : ∃ F : Finset (V × V),F.card=i ∧ (∀ e∈F,bad e) ∧ (F:Set (V × V)).PairwiseDisjoint ends := by
    induction i with
    | zero => exact ⟨∅,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨F,sz,ok,dis⟩ := ih (by omega)
      let B := F.biUnion ends
      have cap : B.card≤2*i := by
        apply card_biUnion_le.trans
        calc ∑ e∈F,(ends e).card ≤ ∑ _e∈F,2 := sum_le_sum (fun e _ => card_le_two)
             _ = _ := by simp [sz,Nat.mul_comm]
      obtain ⟨e,eb,clear⟩ := survive B (by omega)
      have each (f) (hf : f∈F) : Disjoint (ends e) (ends f) :=
        clear.mono_right (fun x hx => mem_biUnion.mpr ⟨f,hf,hx⟩)
      have fresh : e∉F := fun he => disjoint_left.mp (each e he) (show e.1∈ends e by simp [ends]) (by simp [ends])
      refine ⟨insert e F,by simp [fresh,sz],fun f hf => (mem_insert.mp hf).elim (fun eq => eq ▸ eb) (ok f),?_⟩
      intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|ha
      · exact each _ ((mem_insert.mp hb).resolve_left ne.symm)
      · have aF : a∈F := ha
        rcases mem_insert.mp hb with rfl|hb
        · exact (each _ aF).symm
        · exact dis aF hb ne
  exact build r le_rfl
end InheritanceObstructions
