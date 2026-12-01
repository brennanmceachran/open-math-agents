import contributions.Erdos559.TreeSquareBound

namespace CyclePalette
open Finset TreeSquareBound
variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

private theorem symmetric {x y : W} (h : y∈near G x) : x∈near G y := by
  rcases mem_union.mp h with one | two
  · exact of_adj G ((G.mem_neighborFinset ..).mp one).symm
  · obtain ⟨z,hz,hy⟩ := mem_biUnion.mp two
    obtain ⟨ne,zy⟩ := mem_erase.mp hy
    exact of_two G ((G.mem_neighborFinset ..).mp zy).symm ((G.mem_neighborFinset ..).mp hz).symm ne.symm

theorem color (d : ℕ) (dp : 0<d) (deg : ∀ v,G.degree v≤d) :
    ∃ f : W → Fin (d^2+1),∀ a b,b∈near G a → f a≠f b := by
  classical
  have pick (A : Finset W) : ∃ f : W → Fin (d^2+1),∀ a∈A,∀ b∈A,b∈near G a → f a≠f b := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp⟩
    | @insert a A fresh ih =>
      obtain ⟨f,old⟩ := ih
      let used := (near G a).image f
      have cap : used.card≤d^2 := card_image_le.trans (size G a d dp deg)
      obtain ⟨c,_,unused⟩ := exists_mem_notMem_of_card_lt_card
        (show used.card<(univ:Finset (Fin (d^2+1))).card by simpa using Nat.lt_succ_of_le cap)
      refine ⟨Function.update f a c,?_⟩
      intro x hx y hy close
      have distinct : y≠x := by
        intro eq
        subst y
        rcases mem_union.mp close with edge | path
        · exact (G.loopless.irrefl x) ((G.mem_neighborFinset ..).mp edge)
        · obtain ⟨z,hz,h⟩ := mem_biUnion.mp path
          exact (mem_erase.mp h).1 rfl
      by_cases xa : x=a
      · subst x
        rw [Function.update_self,Function.update_of_ne distinct]
        exact fun eq => unused (eq ▸ mem_image_of_mem f close)
      by_cases ya : y=a
      · subst y
        rw [Function.update_of_ne xa,Function.update_self]
        exact fun eq => unused (eq ▸ mem_image_of_mem f (symmetric G close))
      rw [Function.update_of_ne xa,Function.update_of_ne ya]
      exact old x ((mem_insert.mp hx).resolve_left xa) y ((mem_insert.mp hy).resolve_left ya) close
  obtain ⟨f,h⟩ := pick univ
  exact ⟨f,fun a b => h a (mem_univ _) b (mem_univ _)⟩

#print axioms color
end CyclePalette
