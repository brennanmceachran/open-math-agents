import contributions.Erdos559.TreeStrongProduct
namespace BoundedFiberBlowup
open Finset SimpleGraph
variable {V W : Type*} [DecidableEq V] (G : SimpleGraph V) (T : SimpleGraph W)
theorem embed (k : ℕ) (owner : V → W) (bags : W → Finset V)
    (mem : ∀ v,v∈bags (owner v)) (bound : ∀ w,(bags w).card ≤ k)
    (hom : ∀ v w,G.Adj v w → owner v=owner w ∨ T.Adj (owner v) (owner w)) :
    ∃ f : V ↪ W × Fin k,∀ v w,G.Adj v w → (TreeStrongProduct.blowup T k).Adj (f v) (f w) := by
  let cells (w : W) := (bags w).toList
  have present (v) : v∈cells (owner v) := mem_toList.mpr (mem v)
  let slot (v : V) : Fin k := ⟨(cells (owner v)).idxOf v,(List.idxOf_lt_length_iff.mpr (present v)).trans_le
    ((length_toList _).le.trans (bound _))⟩
  let f (v : V) := (owner v,slot v)
  have inj : Function.Injective f := by
    intro u v eq
    have eq1 : owner u=owner v := congrArg Prod.fst eq
    have eq2 : (cells (owner u)).idxOf u=(cells (owner v)).idxOf v := congrArg (fun z : W × Fin k => z.2.val) eq
    rw [←eq1] at eq2
    exact (List.idxOf_inj (present u)).mp eq2
  exact ⟨⟨f,inj⟩,fun _ _ e => ⟨fun h => e.ne (inj h),hom _ _ e⟩⟩
end BoundedFiberBlowup
