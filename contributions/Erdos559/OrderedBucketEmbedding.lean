import Mathlib

namespace OrderedBucketEmbedding
open Finset
variable {V : Type*} [DecidableEq V]
def used (f : ℕ → V) (n : ℕ) := (range n).image f

/-- The placement at index i respects the current candidate list, and every
earlier bucket for this same request was already exhausted when i was placed. -/
structure Prefix (E : ℕ → (ℕ → V) → ℕ → Finset V) (z n : ℕ) (f : ℕ → V) (b : ℕ → ℕ) : Prop where
  inj : Set.InjOn f (range n : Finset ℕ)
  layer : ∀ i,i < n → b i ≤ z
  fits : ∀ i,i < n → f i∈E i f (b i)
  full : ∀ i,i < n → ∀ j,j < b i → E i f j⊆used f i

theorem embed [Nonempty V] (E : ℕ → (ℕ → V) → ℕ → Finset V) (z n : ℕ)
    (past : ∀ i f g,(∀ t,t < i → f t=g t) → ∀ j,E i f j=E i g j)
    (advance : ∀ i,i < n → ∀ f b,Prefix E z i f b → ∃ j,j ≤ z ∧ ¬E i f j⊆used f i) :
    ∃ f b,Prefix E z n f b := by
  classical
  have go (k) (kn : k ≤ n) : ∃ f b,Prefix E z k f b := by
    induction k with
    | zero => exact ⟨fun _ => Classical.arbitrary V,fun _ => 0,by constructor <;> simp⟩
    | succ i ih =>
      obtain ⟨f,b,old⟩ := ih (by omega)
      obtain ⟨a,az,free⟩ := advance i (by omega) f b old
      let ok (j : ℕ) := ¬E i f j⊆used f i
      have ex : ∃ j,ok j := ⟨a,free⟩
      let j := Nat.find ex
      have jz : j ≤ z := (Nat.find_min' ex free).trans az
      obtain ⟨x,xe,fresh⟩ := Finset.not_subset.mp (Nat.find_spec ex)
      let g := Function.update f i x
      let c := Function.update b i j
      have prev (t) (lt : t < i) : g t=f t := Function.update_of_ne (by omega) ..
      have cb (t) (lt : t < i) : c t=b t := Function.update_of_ne (by omega) ..
      have atI : g i=x := Function.update_self ..
      have atJ : c i=j := Function.update_self ..
      have same (k) (ki : k ≤ i) (l) : E k g l=E k f l := past k g f (fun t ht => prev t (by omega)) l
      have occ (k) (ki : k ≤ i) : used g k=used f k := image_congr (fun t ht => prev t (by have := mem_range.mp ht; omega))
      have neq (t) (ti : t < i) : x≠f t := fun eq => fresh (eq ▸ mem_image_of_mem _ (mem_range.mpr ti))
      refine ⟨g,c,?_⟩
      constructor
      · intro s hs t ht eq
        have si := mem_range.mp hs
        have ti := mem_range.mp ht
        by_cases se : s=i
        · subst s
          by_contra ne
          exact neq t (by omega) (atI.symm.trans (eq.trans (prev t (by omega))))
        by_cases te : t=i
        · subst t
          exact (neq s (by omega) (atI.symm.trans (eq.symm.trans (prev s (by omega))))).elim
        exact old.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
          ((prev s (by omega)).symm.trans (eq.trans (prev t (by omega))))
      · intro k hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
        · rw [cb _ h]; exact old.layer k h
        · rwa [atJ]
      · intro k hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
        · rw [prev _ h,cb _ h,same _ h.le]; exact old.fits k h
        · rwa [atI,atJ,same _ le_rfl]
      · intro k hk l hl
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
        · rw [same _ h.le,occ _ h.le]; exact old.full k h l (by rwa [cb _ h] at hl)
        · rw [same _ le_rfl,occ _ le_rfl]
          rw [atJ] at hl
          exact not_not.mp (Nat.find_min ex hl)
  exact go n le_rfl

#print axioms embed
end OrderedBucketEmbedding
