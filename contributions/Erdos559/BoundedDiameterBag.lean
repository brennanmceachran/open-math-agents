import Mathlib
namespace BoundedDiameterBag
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All vertices reachable from u in at most r steps, allowing a waiting step. -/
def balls : ℕ → V → Finset V
  | 0, u => {u}
  | r+1, u => (insert u (G.neighborFinset u)).biUnion (balls r)

theorem walk_mem {u v : V} (w : G.Walk u v) (r : ℕ) (hr : w.length ≤ r) : v ∈ balls G r u := by
  induction r generalizing u v with
  | zero =>
    cases w with
    | nil => simp [balls]
    | cons e t => simp at hr
  | succ r ih =>
    change _ ∈ (insert u (G.neighborFinset u)).biUnion (balls G r)
    cases w with
    | nil => exact mem_biUnion.mpr ⟨_,mem_insert_self ..,ih Walk.nil (Nat.zero_le _)⟩
    | cons e t =>
      exact mem_biUnion.mpr ⟨_,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e),
        ih t (by simp only [Walk.length_cons] at hr; omega)⟩

theorem size (d : ℕ) (degree : ∀ u,G.degree u ≤ d) (r : ℕ) (u : V) :
    (balls G r u).card ≤ (d+1)^r := by
  induction r generalizing u with
  | zero => simp [balls]
  | succ r ih =>
    have c : (insert u (G.neighborFinset u)).card ≤ d+1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (degree u) 1)
    calc _ ≤ (insert u (G.neighborFinset u)).card * (d+1)^r :=
              card_biUnion_le_card_mul _ _ _ (fun x _ => ih x)
         _ ≤ (d+1)*(d+1)^r := Nat.mul_le_mul_right _ c
         _ = _ := (pow_succ' ..).symm

theorem bag (d r : ℕ) (degree : ∀ u,G.degree u ≤ d) (B : Finset V) (u : V)
    (near : ∀ v∈B,G.Reachable u v ∧ G.dist u v ≤ r) : B.card ≤ (d+1)^r := by
  apply (card_le_card (t:=balls G r u) ?_).trans (size G d degree r u)
  intro v hv
  obtain ⟨reach,dist⟩ := near v hv
  obtain ⟨w,short⟩ := reach.exists_walk_length_eq_dist
  exact walk_mem G w r (short.trans_le dist)
end BoundedDiameterBag
