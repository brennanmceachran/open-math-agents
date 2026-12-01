import Mathlib
namespace AdaptiveRowCounting
open Finset
variable {A S : Type*} [Fintype A] [DecidableEq A]
def misses (bad : S → Finset A) (next : S → A → S) : (n : ℕ) → S → (Fin n → A) → ℕ
  | 0,_,_ => 0
  | n+1,s,f => (if f 0∈bad s then 1 else 0)+misses bad next n (next s (f 0)) (Fin.tail f)

/-- The set of bad choices may depend on the full observed prefix. -/
theorem moment (bad : S → Finset A) (next : S → A → S) (z M : ℝ) (zp : 1≤z) (mp : 0≤M)
    (cap : ∀ s,(bad s).card*(z-1)+(Fintype.card A:ℝ)≤M) (n : ℕ) (s : S) :
    (∑ f : Fin n → A,z^(misses bad next n s f))≤M^n := by
  classical
  have z0 : 0≤z := by linarith
  induction n generalizing s with
  | zero => simp [misses]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    rw [←Equiv.sum_comp e, Fintype.sum_prod_type]
    have point (a : A) (f : Fin n → A) :
        z^misses bad next (n+1) s (e (a,f))=(if a∈bad s then z else 1)*z^misses bad next n (next s a) f := by
      change z^((if Fin.cons (α:=fun _ : Fin (n+1) => A) a f 0∈bad s then 1 else 0)+misses bad next n (next s (Fin.cons (α:=fun _ : Fin (n+1) => A) a f 0)) (Fin.tail (Fin.cons (α:=fun _ : Fin (n+1) => A) a f)))=_
      simp only [Fin.cons_zero,Fin.tail_cons,pow_add]
      split <;> simp
    simp_rw [point,←mul_sum]
    calc _ ≤ ∑ a : A,(if a∈bad s then z else 1)*M^n := by
              apply sum_le_sum
              intro a _
              exact mul_le_mul_of_nonneg_left (ih _) (by split <;> positivity)
         _ = ((bad s).card*(z-1)+(Fintype.card A:ℝ))*M^n := by
              rw [←sum_mul]
              congr 1
              have one (a : A) : (if a∈bad s then z else 1)=(if a∈bad s then z-1 else 0)+1 := by split <;> ring
              simp_rw [one,sum_add_distrib]
              simp <;> ring
         _ ≤ M^(n+1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right (cap _) (pow_nonneg mp _)

theorem tail (bad : S → Finset A) (next : S → A → S) (z M : ℝ) (zp : 1≤z) (mp : 0≤M)
    (cap : ∀ s,(bad s).card*(z-1)+(Fintype.card A:ℝ)≤M) (n t : ℕ) (s : S) :
    let F := (univ : Finset (Fin n → A)).filter (fun f => t ≤ misses bad next n s f)
    (F.card:ℝ)*z^t≤M^n := by
  classical
  let F := (univ : Finset (Fin n → A)).filter (fun f => t ≤ misses bad next n s f)
  calc (F.card:ℝ)*z^t = ∑ _f∈F,z^t := by simp
       _ ≤ ∑ f∈F,z^misses bad next n s f := sum_le_sum (fun f hf => pow_le_pow_right₀ zp (mem_filter.mp hf).2)
       _ ≤ ∑ f : Fin n → A,z^misses bad next n s f := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg (by linarith) _)
       _ ≤ _ := moment bad next z M zp mp cap n s
end AdaptiveRowCounting
