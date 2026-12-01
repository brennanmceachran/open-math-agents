import contributions.Erdos559.SteinerRealized

namespace SteinerRealized
open Finset Filter Topology Real SteinerSampledHost

theorem ramsey_scale (s : ℕ) (sp : 0<s) (ε α ρ δ : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (dp : 0<δ) (dh : δ<1/2) (loss : 16*ρ≤α/3200*α) :
    ∃ q : ℕ, q.Prime ∧ ∀ᶠ n in atTop, ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ Y : Finset (Finset (Fin N)),
      (∀ B∈Y, B.card=q) ∧ ((host Y).edgeFinset.card:ℝ)≤(n:ℝ)^(3/2+2*δ) ∧
      hasCells N q s ε α ρ ((N:ℝ)^(-1/2+δ)) Y := by
  obtain ⟨q,hq,main⟩ := realized s sp ε α ρ ep ap a1 loss
  let p (n : ℕ) : ℝ := (n:ℝ)^(-1/2+δ)
  have valid : ∀ᶠ n : ℕ in atTop, 0<p n ∧ p n≤1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    exact ⟨rpow_pos_of_pos (by linarith) _,rpow_le_one_of_one_le_of_nonpos one (by linarith)⟩
  have grows := (tendsto_rpow_atTop (show 0<1/2+δ by linarith)).comp tendsto_natCast_atTop_atTop
  have pn : Tendsto (fun n => p n*n) atTop atTop := by
    apply grows.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
    change (n:ℝ)^(1/2+δ)=(n:ℝ)^(-1/2+δ)*n
    rw [show (1/2+δ:ℝ)=(-1/2+δ)+1 by ring,rpow_add np,rpow_one]
  let h : ℝ := 3/2+δ
  have hpos : 0≤h := by dsimp [h]; linarith
  have big := ((tendsto_rpow_atTop dp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (3*(q:ℝ)^h)
  refine ⟨q,hq,?_⟩
  filter_upwards [main p valid pn,big,eventually_ge_atTop 1] with n ex bn one
  obtain ⟨N,nn,qn,Y,sz,cap,ok⟩ := ex
  have np : (0:ℝ)<n := Nat.cast_pos.mpr one
  have Np : (0:ℝ)<N := Nat.cast_pos.mpr (show 0<N by omega)
  have bound : (N:ℝ)^h ≤ (q:ℝ)^h*(n:ℝ)^h := by
    rw [←mul_rpow (Nat.cast_nonneg _) np.le]
    exact rpow_le_rpow Np.le (by exact_mod_cast qn) hpos
  have eqv : p N*(N:ℝ)^2=(N:ℝ)^h := by
    dsimp [p,h]
    rw [show (3/2+δ:ℝ)=(-1/2+δ)+2 by ring,rpow_add Np (-1/2+δ) 2,rpow_two]
  have eqw : (n:ℝ)^(3/2+2*δ)=(n:ℝ)^δ*(n:ℝ)^h := by
    rw [←rpow_add np]; dsimp [h]; congr 1; ring
  refine ⟨N,nn,qn,Y,sz,cap.trans ?_,ok⟩
  rw [mul_assoc,eqv,eqw]
  change 3*(q:ℝ)^h≤(n:ℝ)^δ at bn
  linarith only [mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤3),
    mul_le_mul_of_nonneg_right bn (rpow_nonneg np.le h)]
#print axioms ramsey_scale
end SteinerRealized
