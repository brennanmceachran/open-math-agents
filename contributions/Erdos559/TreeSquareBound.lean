import Mathlib

namespace TreeSquareBound
open Finset
variable {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]

def near (a : W) := T.neighborFinset a ∪ (T.neighborFinset a).biUnion (fun b => (T.neighborFinset b).erase a)

theorem size (a : W) (d : ℕ) (dp : 0<d) (deg : ∀ x,T.degree x≤d) :
    (near T a).card≤d^2 := by
  let N := T.neighborFinset a
  have nc : N.card≤d := (T.card_neighborFinset_eq_degree a).le.trans (deg a)
  have tails (b : W) (hb : b∈N) : ((T.neighborFinset b).erase a).card≤d-1 := by
    have e := (T.mem_neighborFinset a b).mp hb
    rw [card_erase_of_mem ((T.mem_neighborFinset b a).mpr e.symm),T.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (deg _) _
  have lim : (N.biUnion (fun b => (T.neighborFinset b).erase a)).card≤d*(d-1) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum tails).trans
    simpa using Nat.mul_le_mul_right (d-1) nc
  have union := card_union_le N (N.biUnion (fun b => (T.neighborFinset b).erase a))
  change (near T a).card≤_ at union
  have mul := congrArg (fun t => d*t) (Nat.sub_add_cancel (show 1≤d by omega))
  nlinarith only [nc,lim,union,mul]

theorem of_adj {a b : W} (h : T.Adj a b) : b∈near T a :=
  mem_union_left _ ((T.mem_neighborFinset ..).mpr h)

theorem of_two {a b c : W} (ab : T.Adj a b) (bc : T.Adj b c) (ne : c≠a) : c∈near T a :=
  mem_union_right _ (mem_biUnion.mpr ⟨b,(T.mem_neighborFinset ..).mpr ab,
    mem_erase.mpr ⟨ne,(T.mem_neighborFinset ..).mpr bc⟩⟩)

#print axioms size
end TreeSquareBound
