import contributions.Erdos559.CommonNeighborExpansion

namespace PathBucketRecurrence
open Finset CommonNeighborFixed CommonNeighborLaw SteinerBinomialCoupling
/-- Testing a capped subset rules out all oversized request families. One
global occupancy budget therefore suffices at every depth of the recursion. -/
theorem uncap {I : Type*} [DecidableEq I] (S : Finset I) (k : ℕ) (gain capacity : ℝ)
    (budget : capacity<gain*k)
    (limited : ∀ T⊆S,T.card≤k → gain*T.card≤capacity) :
    S.card<k ∧ gain*S.card≤capacity := by
  have small : S.card<k := by
    by_contra! many
    obtain ⟨T,ts,eq⟩ := exists_subset_card_eq many
    have no := limited T ts eq.le
    rw [eq] at no
    exact (not_lt_of_ge no) budget
  exact ⟨small,limited S Subset.rfl small.le⟩

theorem recur {N : ℕ} {I : Type*} [DecidableEq I] (S : Finset I)
    (A L : I → Finset (Fin N)) (B : Finset (Fin N)) (X : Finset (Finset (Fin N)))
    (m d k : ℕ) (mp : 0 < m) (r η g : ℝ) (r0 : 0≤r)
    (hit : ∀ P : Finset (Finset (Fin N)),(P:Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ a∈P,a.card=m) → P.card*r≤8*η → Good P X r η)
    (sz : ∀ i∈S,(A i).card=m) (mult : ∀ x,(S.filter (fun i => x∈A i)).card≤d)
    (cap : k*r≤8*η) (sub : ∀ i∈S,L i⊆hits (graph X) {A i} univ)
    (busy : ∀ i∈S,L i⊆B) (room : ∀ i∈S,g≤(L i).card)
    (pos : 0≤g-16*η*(r*N))
    (budget : (m*d:ℕ)*(B.card:ℝ)<(g-16*η*(r*N))*k) :
    (g-16*η*(r*N))*S.card≤(m*d:ℕ)*(B.card:ℝ) := by
  apply (uncap S k _ _ budget ?_).2
  intro T ts small
  apply CommonNeighborExpansion.bucket T A L B X m d mp r η g r0 hit (fun i hi => sz i (ts hi))
    (fun x => (card_le_card (filter_subset_filter _ ts)).trans (mult x))
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) r0).trans cap)
    (fun i hi => sub i (ts hi)) (fun i hi => busy i (ts hi)) (fun i hi => room i (ts hi)) pos

theorem empty_last (x : ℕ → ℕ) (z : ℕ) (q budget : ℝ) (q0 : 0≤q)
    (start : (x 0:ℝ)≤budget) (step : ∀ j,j<z → q*x (j+1)≤x j)
    (large : budget<q^z) : x z=0 := by
  have bound (j : ℕ) (hj : j≤z) : q^j*x j≤budget := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have h := mul_le_mul_of_nonneg_left (step j (by omega)) (pow_nonneg q0 j)
      rw [pow_succ,mul_assoc]
      exact h.trans (ih (by omega))
  by_contra nz
  have pos : (1:ℝ)≤x z := Nat.one_le_cast.mpr (by omega)
  have no := mul_le_mul_of_nonneg_left pos (pow_nonneg q0 z)
  linarith only [no,bound z le_rfl,large]

#print axioms recur
#print axioms empty_last
end PathBucketRecurrence
