import contributions.Erdos559.PathBucketRecurrence
import contributions.Erdos559.OrderedBucketEmbedding

namespace PathBucketAdvance
open Finset CommonNeighborFixed CommonNeighborLaw SteinerBinomialCoupling OrderedBucketEmbedding
variable {N : ℕ}
def requests (b : ℕ → ℕ) (n j : ℕ) := (range n).filter (fun i => b i=j)

theorem advance (E : ℕ → (ℕ → Fin N) → ℕ → Finset (Fin N)) (U : ℕ → Finset (Fin N))
    (X : Finset (Finset (Fin N))) (z n : ℕ) (f : ℕ → Fin N) (b : ℕ → ℕ) (pre : Prefix E z n f b)
    (region : ∀ i,i ≤ n → ∀ j,j ≤ z → E i f j⊆U j) (dis : ∀ j ≤ z,∀ l ≤ z,j≠l → Disjoint (U j) (U l))
    (A : ℕ → Finset (Fin N)) (m d k : ℕ) (mp : 0 < m) (dp : 0 < d) (r η g q : ℝ) (r0 : 0 ≤ r)
    (hit : ∀ P : Finset (Finset (Fin N)),(P:Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ a∈P,a.card=m) → P.card*r ≤ 8*η → Good P X r η)
    (sz : ∀ i,i < n → 0 < b i → (A i).card=m)
    (mult : ∀ x,((range n).filter (fun i => x∈A i)).card ≤ d)
    (cap : k*r ≤ 8*η) (sub : ∀ i,i < n → ∀ j,j < b i → E i f j⊆hits (graph X) {A i} univ)
    (room : ∀ i,i < n → ∀ j,j < b i → g≤(E i f j).card)
    (q0 : 0 ≤ q) (rate : q*(m*d:ℕ)≤g-16*η*(r*N))
    (budget : (m*d:ℕ)*(n:ℝ)<(g-16*η*(r*N))*k)
    (depth : (n:ℝ)<q^z) (next : (E n f z).Nonempty) :
    ∃ j,j ≤ z ∧ ¬E n f j⊆used f n := by
  classical
  let S := requests b n
  let B (j : ℕ) := (S j).image f
  have inside (j) : S j⊆range n := filter_subset ..
  have sizes (j) : (B j).card=(S j).card :=
    card_image_of_injOn (pre.inj.mono (by intro a ha; exact inside j ha))
  have lim (j) : (S j).card ≤ n := (card_le_card (inside j)).trans_eq (card_range _)
  have level (j) (hj : j ≤ z) (x) (xu : x∈U j) (taken : x∈used f n) : x∈B j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp taken
    have past := mem_range.mp hi
    have loc := region i past.le (b i) (pre.layer i past) (pre.fits i past)
    have eq : b i=j := by
      by_contra ne
      exact disjoint_left.mp (dis (b i) (pre.layer i past) j hj ne) loc xu
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,eq⟩)
  have units : (0:ℝ)<((m*d:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos mp dp)
  have gain := (mul_nonneg q0 units.le).trans rate
  have step (j) (hj : j < z) : q*(S (j+1)).card≤(S j).card := by
    let T := S (j+1)
    have prop (i) (hi : i∈T) : i < n ∧ b i=j+1 := by
      obtain ⟨past,eq⟩ := mem_filter.mp hi
      exact ⟨mem_range.mp past,eq⟩
    have earlier (i) (hi : i∈T) : j < b i := by rw [(prop i hi).2]; omega
    have occupied (i) (hi : i∈T) : E i f j⊆B j := by
      intro x hx
      have lt := (prop i hi).1
      obtain ⟨a,ha,eq⟩ := mem_image.mp (pre.full i lt j (earlier i hi) hx)
      apply level j hj.le x (region i lt.le j hj.le hx)
      exact mem_image.mpr ⟨a,mem_range.mpr ((mem_range.mp ha).trans lt),eq⟩
    have bt : (B j).card ≤ n := (sizes j).le.trans (lim j)
    have bound := PathBucketRecurrence.recur T A (fun i => E i f j) (B j) X m d k mp r η g r0 hit
      (fun i hi => sz i (prop i hi).1 (by have := earlier i hi; omega))
      (fun x => (card_le_card (filter_subset_filter _ (inside (j+1)))).trans (mult x))
      cap (fun i hi => sub i (prop i hi).1 j (earlier i hi)) occupied
      (fun i hi => room i (prop i hi).1 j (earlier i hi)) gain
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bt) units.le).trans_lt budget)
    rw [sizes] at bound
    apply (mul_le_mul_iff_right₀ units).mp
    change (g-16*η*(r*N))*(S (j+1)).card ≤ _ at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) (S (j+1)).card)]
  have empty := PathBucketRecurrence.empty_last (fun j => (S j).card) z q n q0 (Nat.cast_le.mpr (lim 0)) step depth
  obtain ⟨x,hx⟩ := next
  refine ⟨z,le_rfl,fun stuck => ?_⟩
  have pos := card_pos.mpr (show (B z).Nonempty from ⟨x,level z le_rfl x (region n le_rfl z le_rfl hx) (stuck hx)⟩)
  rw [sizes,empty] at pos
  exact (lt_irrefl _ pos)

#print axioms advance
end PathBucketAdvance
