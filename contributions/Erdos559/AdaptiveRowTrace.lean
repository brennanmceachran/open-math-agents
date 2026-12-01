import contributions.Erdos559.AdaptiveRowCounting

namespace AdaptiveRowTrace
open Finset AdaptiveRowCounting
variable {A S : Type*} [DecidableEq A]
def state (next : S → A → S) (s : S) (f : ℕ → A) : ℕ → S
  | 0 => s
  | n+1 => next (state next s f n) (f n)

theorem shift (next : S → A → S) (s : S) (f : ℕ → A) (n) :
    state next (next s (f 0)) (fun i => f (i+1)) n=state next s f (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [state,ih]

theorem count [Fintype A] (bad : S → Finset A) (next : S → A → S) (s : S) (f : ℕ → A) (n) :
    misses bad next n s (fun j => f j.val)=
      ∑ i∈range n,if f i∈bad (state next s f i) then 1 else 0 := by
  induction n generalizing f s with
  | zero => simp [misses]
  | succ n ih =>
    rw [misses,sum_range_succ']
    change (if f 0∈bad s then 1 else 0)+misses bad next n (next s (f 0)) (fun j => f (j.val+1))=_
    rw [ih (next s (f 0)) (fun i => f (i+1))]
    simp only [shift,state]
    ac_rfl
end AdaptiveRowTrace
