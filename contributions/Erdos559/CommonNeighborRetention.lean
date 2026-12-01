import contributions.Erdos559.CommonNeighborFixed
import contributions.Erdos559.PrunedNeighborhoods

namespace CommonNeighborRetention
open Finset CommonNeighborFixed CommonNeighborLaw SteinerBinomialCoupling
variable {N : ℕ}
theorem retained (X : Finset (Finset (Fin N))) (m : ℕ) (r η g : ℝ) (r0 : 0≤r)
    (hit : ∀ P : Finset (Finset (Fin N)),(P:Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ A∈P,A.card=m) → P.card*r≤8*η → Good P X r η)
    (P : Finset (Finset (Fin N))) (dis : (P:Set (Finset (Fin N))).PairwiseDisjoint id)
    (sz : ∀ A∈P,A.card=m) (rare : P.card*r≤8*η)
    (L : Finset (Fin N) → Finset (Fin N))
    (sub : ∀ A∈P,L A⊆hits (graph X) {A} univ) (room : ∀ A∈P,g≤(L A).card) :
    (g-16*η*(r*N))*P.card≤(P.biUnion L).card := by
  classical
  let nbr (A : Finset (Fin N)) := hits (graph X) {A} univ
  have all : P.biUnion nbr=hits (graph X) P univ := by ext x; simp [nbr,hits]
  have lower : ((1-8*η)*(r*N))*P.card≤(P.biUnion nbr).card := by
    rw [all]
    convert (hit _ dis sz rare).1 using 1 <;> ring
  have upper (A) (ha : A∈P) : ((nbr A).card:ℝ)≤(1+8*η)*(r*N) := by
    have single : (1:ℝ)≤P.card := Nat.one_le_cast.mpr (card_pos.mpr ⟨A,ha⟩)
    have little : r≤8*η := by nlinarith only [mul_le_mul_of_nonneg_right single r0,rare]
    have one := (hit {A} (by simp) (by simpa using sz A ha) (by simpa using little)).2
    simpa only [card_singleton,Nat.cast_one,one_mul] using one
  have bound := PrunedNeighborhoods.union_lower P nbr L sub _ _ g lower upper room
  nlinarith only [bound]

#print axioms retained
end CommonNeighborRetention
