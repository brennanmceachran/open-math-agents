import Mathlib
namespace RegularTupleCleaning
open Finset
variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
open scoped Classical
/-- Delete deficient individual vertices to achieve simultaneous minimum
degree. At every step, all vertices removed from a class can be charged
to low-degree sets for the surviving target classes. -/
theorem clean (A : I → Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] (low : ℝ) (b m : ℕ)
    (room : ∀ i,m+1+Fintype.card I*b ≤ (A i).card)
    (few : ∀ i j,i≠j → ∀ U⊆A j,m ≤ U.card →
      ((A i).filter (fun x => (((U.filter (G.Adj x)).card:ℝ) < low))).card ≤ b) :
    ∃ R : I → Finset V,(∀ i,R i⊆A i ∧ m+1 ≤ (R i).card) ∧
      ∀ i j,i≠j → ∀ x∈R i,low ≤ (((R j).filter (G.Adj x)).card:ℝ) := by
  classical
  let bad (R : I → Finset V) (i j : I) := if i=j then ∅ else
    (A i).filter (fun x => (((R j).filter (G.Adj x)).card:ℝ) < low)
  have go (n : ℕ) (R : I → Finset V) (budget : ∑ i,(R i).card ≤ n)
      (sub : ∀ i,R i ⊆ A i) (large : ∀ i,m+1 ≤ (R i).card)
      (charges : ∀ i,A i\R i ⊆ univ.biUnion (bad R i)) :
      ∃ S : I → Finset V,(∀ i,S i⊆A i ∧ m+1 ≤ (S i).card) ∧
        ∀ i j,i≠j → ∀ x∈S i,low ≤ (((S j).filter (G.Adj x)).card:ℝ) := by
    induction n using Nat.strong_induction_on generalizing R with
    | h n ih =>
      by_cases finished : ∀ i j,i≠j → ∀ x∈R i,low ≤ (((R j).filter (G.Adj x)).card:ℝ)
      · exact ⟨R,fun i => ⟨sub i,large i⟩,finished⟩
      push Not at finished
      obtain ⟨i,j,ij,x,hx,poor⟩ := finished
      let S (t : I) := if t=i then (R t).erase x else R t
      have sr (t) : S t ⊆ R t := by
        unfold S; split
        · exact erase_subset ..
        · exact Subset.rfl
      have sa (t) := (sr t).trans (sub t)
      have diff : (S i).card+1=(R i).card := by simp [S,card_erase_add_one hx]
      have coarse (t) : m ≤ (S t).card := by
        by_cases eq : t=i
        · subst t; have := large i; omega
        · simpa only [S,if_neg eq] using (Nat.le_succ m).trans (large t)
      have badmono (a t) : bad R a t ⊆ bad S a t := by
        by_cases eq : a=t
        · simp [bad,eq]
        simp only [bad,if_neg eq]
        intro w hw
        obtain ⟨h1,h2⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨h1,(Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (sr t)))).trans_lt h2⟩
      have newcharges (a) : A a\S a ⊆ univ.biUnion (bad S a) := by
        intro w hw
        obtain ⟨wa,miss⟩ := mem_sdiff.mp hw
        by_cases keep : w∈R a
        · have pair : a=i ∧ w=x := by
            by_contra! fail
            by_cases eq : a=i
            · exact miss (by simpa only [S,if_pos eq] using mem_erase.mpr ⟨fail eq,keep⟩)
            · exact miss (by simpa [S,eq] using keep)
          obtain ⟨rfl,rfl⟩ := pair
          exact mem_biUnion.mpr ⟨j,mem_univ _,badmono a j (by simp [bad,ij,wa,poor])⟩
        · obtain ⟨t,ht,wt⟩ := mem_biUnion.mp (charges a (mem_sdiff.mpr ⟨wa,keep⟩))
          exact mem_biUnion.mpr ⟨t,ht,badmono a t wt⟩
      have regained (a) : m+1 ≤ (S a).card := by
        have lim (t) (_ : t∈(univ:Finset I)) : (bad S a t).card ≤ b := by
          by_cases eq : a=t
          · simp [bad,eq]
          · simpa only [bad,if_neg eq] using few a t eq (S t) (sa t) (coarse t)
        have cap := (card_le_card (newcharges a)).trans (card_biUnion_le_card_mul _ _ _ lim)
        rw [card_sdiff_of_subset (sa a),card_univ] at cap
        have := room a
        omega
      have smaller : ∑ t,(S t).card < ∑ t,(R t).card := sum_lt_sum
        (fun t _ => card_le_card (sr t)) ⟨i,mem_univ _,by omega⟩
      exact ih _ (smaller.trans_le budget) S le_rfl sa regained newcharges
  exact go _ A le_rfl (fun _ => Subset.rfl) (fun i => by have := room i; omega) (by simp)
end RegularTupleCleaning
