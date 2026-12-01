import contributions.Erdos559.CubeColoredTrees

namespace CubeRamseyScale
open Finset Real Filter CubeColoredTrees

def factor (d k : ℕ) := max (20*d^2*(2*k+1)) (5*d^2*(2*k+1)*((2*(d+2)+2)+(2*k+1)))

theorem bound (d k j n : ℕ) : order k d j n≤factor d k*max j (2*n) := by
  let b := max j (2*n)
  have nj : n≤b := by dsimp [b]; omega
  have jj : j≤b := le_max_left .. 
  apply max_le
  · calc 20*n*d^2*(2*k+1) = (20*d^2*(2*k+1))*n := by ring
         _ ≤ factor d k*b := Nat.mul_le_mul (le_max_left ..) nj
  · calc _ ≤ 5*d^2*(2*k+1)*((2*(d+2)+2)*b+(2*k+1)*b) := by gcongr
         _ = (5*d^2*(2*k+1)*((2*(d+2)+2)+(2*k+1)))*b := by ring
         _ ≤ factor d k*b := Nat.mul_le_mul_right _ (le_max_right ..)

theorem parameters (C k d : ℕ) (cp : 0<C) (dp : 0<d) (γ : ℝ) (gp : 0<γ) :
    ∃ β : ℝ,0<β ∧ ∀ᶠ N : ℕ in atTop,
      0<⌊β*N⌋₊ ∧ 0<⌈β*N⌉₊ ∧
      ∀ m : ℕ,γ*N/2≤(C:ℝ)*m → 2*order k d ⌈β*N⌉₊ ⌊β*N⌋₊ ≤ m := by
  let L := factor d k
  have lp : 0<L := (show 0<20*d^2*(2*k+1) by positivity).trans_le (le_max_left ..)
  let β := γ/(16*C*(L:ℝ))
  have bp : 0<β := by dsimp [β]; positivity
  refine ⟨β,bp,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/β)] with N h
  change 1/β≤(N:ℝ) at h
  have one : 1≤β*N := by linarith only [(div_le_iff₀ bp).mp h]
  have nn : 0≤β*N := by positivity
  have fl := Nat.floor_le nn
  have ce := Nat.le_ceil (β*N)
  have ub := Nat.ceil_lt_add_one nn
  let j := ⌈β*N⌉₊
  let n := ⌊β*N⌋₊
  have np : 0<n := Nat.floor_pos.mpr one
  have jp : 0<j := Nat.ceil_pos.mpr (by linarith)
  refine ⟨np,jp,?_⟩
  intro m hm
  have mx : max j (2*n)≤2*j := by
    have hnj : n≤j := by exact_mod_cast fl.trans ce
    omega
  have bd := (bound d k j n).trans (Nat.mul_le_mul_left L mx)
  have calcBd : (order k d j n:ℝ)≤L*(2*(j:ℝ)) := by exact_mod_cast bd
  have eq : β*(16*C*(L:ℝ))=γ := div_mul_cancel₀ _ (by positivity)
  have ceil : (j:ℝ)≤2*(β*N) := by change (⌈β*N⌉₊:ℝ)≤_; linarith
  have cp' : (0:ℝ)<C := by exact_mod_cast cp
  have res : (2:ℝ)*order k d j n ≤ m := by
    apply le_of_mul_le_mul_left (a:=(C:ℝ)) _ cp'
    nlinarith only [mul_le_mul_of_nonneg_left calcBd cp'.le,
      mul_le_mul_of_nonneg_left ceil (mul_nonneg cp'.le (Nat.cast_nonneg (α:=ℝ) L)),hm,
      (show β*(16*C*(L:ℝ))*N=γ*N by rw [eq])]
  exact_mod_cast res

#print axioms parameters
end CubeRamseyScale
