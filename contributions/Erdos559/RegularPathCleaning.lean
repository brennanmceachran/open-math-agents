import contributions.Erdos559.RegularPathRows

namespace RegularPathCleaning
open Finset SparseRamseySlicing
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem clean_path (n : ℕ) (L : ℕ → Finset V) (s : ℕ → V) (p ε d : ℝ) (dp : 0<d)
    (ep : ε≤1/4) (gap : ε*p≤d/4) (size : ∀ i,i≤n → 4≤(L i).card)
    (reg : ∀ i,i<n → RegularPair G p ε (L i) (L (i+1)))
    (den : ∀ i,i<n → d≤(G.edgeDensity (L i) (L (i+1)):ℝ)) :
    ∃ D : ℕ → Finset V,(∀ i,i≤n → D i⊆L i ∧ ((L i).card:ℝ)/2≤(D i).card) ∧
      ∀ i,i<n → s (i+1)∉D i ∧
        ∀ y∈D i,d/4*(L (i+1)).card≤((D (i+1)).filter (G.Adj y)).card := by
  classical
  induction n generalizing L s with
  | zero =>
    exact ⟨L,fun i _ => ⟨Subset.rfl,by have := Nat.cast_nonneg (α:=ℝ) (L i).card; linarith⟩,by simp⟩
  | succ n ih =>
    obtain ⟨T,inc,edge⟩ := ih (fun i => L (i+1)) (fun i => s (i+1))
      (fun i hi => size _ (by omega)) (fun i hi => reg _ (by omega)) (fun i hi => den _ (by omega))
    obtain ⟨C,sub,ret,deg⟩ := RegularPathRows.clean G (L 0) (L 1) (T 0) (inc 0 (Nat.zero_le _)).1
      p ε d dp gap (reg 0 (by omega)) (den 0 (by omega))
      (by nlinarith only [(inc 0 (Nat.zero_le _)).2,mul_le_mul_of_nonneg_right ep (Nat.cast_nonneg (α:=ℝ) (L 1).card),
        Nat.cast_nonneg (α:=ℝ) (L 1).card])
    let D : ℕ → Finset V
      | 0 => C.erase (s 1)
      | j+1 => T j
    refine ⟨D,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        have card : C.card≤(C.erase (s 1)).card+1 := by
          by_cases h : s 1∈C
          · rw [card_erase_of_mem h]; omega
          · simp [erase_eq_of_notMem h]
        refine ⟨(erase_subset ..).trans sub,?_⟩
        change ((L 0).card:ℝ)/2≤((C.erase (s 1)).card:ℝ)
        have le : (C.card:ℝ)≤((C.erase (s 1)).card:ℝ)+1 := by exact_mod_cast card
        have four : (4:ℝ)≤(L 0).card := by exact_mod_cast size 0 (Nat.zero_le _)
        nlinarith only [le,four,ret,mul_le_mul_of_nonneg_right ep (Nat.cast_nonneg (α:=ℝ) (L 0).card)]
      | succ j => exact inc j (by omega)
    · intro i hi
      cases i with
      | zero =>
        refine ⟨by simp [D],?_⟩
        intro y hy
        have h := deg y (mem_erase.mp hy).2
        have l := (inc 0 (Nat.zero_le _)).2
        nlinarith only [h,mul_le_mul_of_nonneg_left l dp.le]
      | succ j => exact edge j (by omega)

#print axioms clean_path
end RegularPathCleaning
