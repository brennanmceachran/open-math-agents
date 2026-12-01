import Mathlib

/-! Elementary red transversal embedding for bounded degree targets. The
hypothesis on two lists means every pair of s-subsets has a red edge. -/
namespace BicliqueLists
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Joined (A B : Finset V) (s : ℕ) :=
  ∀ X⊆A,∀ Y⊆B,s≤X.card → s≤Y.card → ∃ x∈X,∃ y∈Y,G.Adj x y

def hits (Y : Finset V) (x : V) := Y.filter (G.Adj x)

theorem few_bad (A B X Y : Finset V) (s r : ℕ) (sp : 0 < s) (rp : 0<r)
    (joint : Joined G A B s) (subX : X⊆A) (subY : Y⊆B) (large : 2*s*r≤Y.card) :
    (X.filter (fun x => (hits G Y x).card<r)).card < s := by
  classical
  by_contra! h
  obtain ⟨Z,zt,zs⟩ := exists_subset_card_eq h
  let H := Z.biUnion (hits G Y)
  have cap : H.card ≤ s*r := by
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _x∈Z,r := sum_le_sum (fun x hx => (mem_filter.mp (zt hx)).2.le)
         _ = _ := by simp [zs]
  have hu : H⊆Y := biUnion_subset.mpr (fun _ _ => filter_subset ..)
  have residual : s≤(Y\H).card := by
    rw [card_sdiff_of_subset hu]
    have sr := Nat.le_mul_of_pos_right s rp
    rw [Nat.mul_assoc] at large
    omega
  obtain ⟨x,hx,y,hy,e⟩ := joint Z ((zt.trans (filter_subset ..)).trans subX) (Y\H)
    (sdiff_subset.trans subY) zs.ge residual
  exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩⟩)

#print axioms few_bad
end BicliqueLists
