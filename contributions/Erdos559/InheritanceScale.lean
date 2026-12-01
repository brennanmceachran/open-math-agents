import contributions.Erdos559.PathGrowth
namespace InheritanceScale
open Real Filter
theorem uniform (α β γ ξ e K δ : ℝ) (ap : 0<α) (bp : 0<β) (b1 : β≤1) (gp : 0<γ) (g1 : γ≤1)
    (xp : 0<ξ) (xh : ξ<1/2) (ep : 0<e) (ep1 : e≤1) (dp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ p : ℝ,(N:ℝ)^(-1/2+ξ) ≤ p → p ≤ 1 → ∀ n : ℕ,⌊α*N⌋₊ ≤ n →
      let q := ⌊γ*n*p/20⌋₊
      let r := ⌊β*n/4⌋₊
      let h := ⌈2*(n:ℝ)^2*p⌉₊
      let m := e*q
      0<N ∧ 0<p ∧ p≤1 ∧ 6 ≤ m ∧ 12*log N≤δ^2*p*m ∧ K≤p*q ∧ 2*q≤n ∧
        4*(r:ℝ)≤β*n ∧ γ*n*p/40≤q ∧ β*n/8≤r ∧ (h:ℝ)≤3*n^2*p ∧
        3*(N:ℝ)≤n^2*p ∧ 8*log N≤48/β*n*p ∧ log 4≤n*p := by
  obtain ⟨_,grow⟩ := PathGrowth.growth ξ xp xh
  let L := 10+40/γ+8/β+6/α+240/(e*γ)+40*|K|/γ+480/(δ^2*e*γ)
  have Lp : 0<L := by dsimp [L]; positivity
  have terms : 40/γ≤L ∧ 8/β≤L ∧ 6/α≤L ∧ 240/(e*γ)≤L ∧ 40*|K|/γ≤L ∧ 480/(δ^2*e*γ)≤L ∧ 10≤L := by
    have H0 : 0 ≤ 40/γ := by positivity
    have H1 : 0 ≤ 8/β := by positivity
    have H2 : 0 ≤ 6/α := by positivity
    have H3 : 0 ≤ 240/(e*γ) := by positivity
    have H4 : 0 ≤ 40*|K|/γ := by positivity
    have H5 : 0 ≤ 480/(δ^2*e*γ) := by positivity
    dsimp [L]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [H0,H1,H2,H3,H4,H5]
  filter_upwards [grow (2*L/α) 1 1 (by positivity) one_pos one_pos,eventually_ge_atTop 4] with N param n4
  intro p pLow p1 n nLow
  let u := (N:ℝ)^(-1/2+ξ)
  let q := ⌊γ*n*p/20⌋₊
  let r := ⌊β*n/4⌋₊
  obtain ⟨n2,up,_,_,rawLog,rawNp,_⟩ := param
  change 0 < u at up
  have pp : 0 < p := up.trans_le pLow
  have nu : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have logUp : 2*L/α*log N ≤ N*p^2 := rawLog.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le pLow 2) nu)
  have npUp : 2*L/α ≤ N*p := rawNp.trans (mul_le_mul_of_nonneg_left pLow nu)
  have ln : 1≤log (N:ℝ) := (le_log_iff_exp_le (Nat.cast_pos.mpr (by omega : 0<N))).mpr
    ((show exp 1≤4 by linarith only [exp_one_lt_d9]).trans (by exact_mod_cast n4))
  obtain ⟨tγ,tβ,tα,te,tK,tδ,ten⟩ := terms
  have floor := Nat.lt_floor_add_one (α*N)
  have half : α*N/2≤(n:ℝ) := by
    have floor : α*N<(n:ℝ)+1 := floor.trans_le (add_le_add (Nat.cast_le.mpr nLow) le_rfl)
    linarith only [floor,(div_le_iff₀ ap).mp npUp,ten,
      mul_le_mul_of_nonneg_left p1 (show 0≤(N:ℝ)*α by positivity)]
  have np : L≤n*p := by linarith only [(div_le_iff₀ ap).mp npUp,mul_le_mul_of_nonneg_right half pp.le]
  have dense : L*log N≤n*p^2 := by
    linarith only [mul_le_mul_of_nonneg_right half (sq_nonneg p),mul_le_mul_of_nonneg_right logUp ap.le,
      (show 2*L/α*log N*α=2*L*log N by field_simp)]
  have npl : L≤n*p^2 := (by simpa using mul_le_mul_of_nonneg_left ln Lp.le : L≤L*log N) |>.trans dense
  have floorQ := Nat.lt_floor_add_one (γ*n*p/20)
  have ql : γ*n*p/40≤(q:ℝ) := by change _<(q:ℝ)+1 at floorQ; linarith only [floorQ,(div_le_iff₀ gp).mp (tγ.trans np)]
  have qu := Nat.floor_le (show 0≤γ*n*p/20 by positivity)
  change (q:ℝ)≤_ at qu
  have βn : 8≤β*n := by linarith only [(div_le_iff₀ bp).mp (tβ.trans np),mul_le_mul_of_nonneg_right p1 (show 0≤β*n by positivity)]
  have rlow := Nat.lt_floor_add_one (β*n/4)
  change _<(r:ℝ)+1 at rlow
  have ru := Nat.floor_le (show 0≤β*n/4 by positivity)
  change (r:ℝ)≤_ at ru
  have total : 3*(N:ℝ)≤n^2*p := by
    have n3 := (div_le_iff₀ ap).mp (tα.trans np)
    linarith only [mul_le_mul_of_nonneg_right n3 (Nat.cast_nonneg (α:=ℝ) N),mul_le_mul_of_nonneg_right half (show 0≤n*p by positivity)]
  change 0<N ∧ 0<p ∧ p≤1 ∧ 6 ≤ e*q ∧ 12*log N≤δ^2*p*(e*q) ∧ K≤p*q ∧ 2*q≤n ∧
    4*(r:ℝ)≤β*n ∧ γ*n*p/40≤q ∧ β*n/8≤r ∧ (⌈2*(n:ℝ)^2*p⌉₊:ℝ)≤3*n^2*p ∧
    3*(N:ℝ)≤n^2*p ∧ 8*log N≤48/β*n*p ∧ log 4≤n*p
  refine ⟨by omega,pp,p1,?_,?_,?_,?_,by linarith only [ru],ql,by linarith only [rlow,βn],?_,total,?_,?_⟩
  · linarith only [(div_le_iff₀ (mul_pos ep gp)).mp (te.trans np),mul_le_mul_of_nonneg_left ql ep.le]
  · have prod : 0<δ^2*e*γ := by positivity
    have c := (div_le_iff₀ prod).mp tδ
    have u := mul_le_mul_of_nonneg_right c (show 0≤log (N:ℝ) by linarith)
    have v := mul_le_mul_of_nonneg_right dense prod.le
    linarith only [u,v,mul_le_mul_of_nonneg_left ql (show 0≤δ^2*p*e by positivity)]
  · linarith only [(div_le_iff₀ gp).mp (tK.trans npl),le_abs_self K,mul_le_mul_of_nonneg_right ql pp.le]
  · have raw : 2*(q:ℝ)≤n := by linarith only [qu,mul_le_mul_of_nonneg_right g1 (show 0≤(n:ℝ)*p by positivity),mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast raw
  · linarith only [Nat.ceil_lt_add_one (show 0≤2*(n:ℝ)^2*p by positivity),total,show (4:ℝ)≤N by exact_mod_cast n4]
  · have h1 : 8*log N≤L*log N := mul_le_mul_of_nonneg_right (by linarith only [ten]) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left p1 (show 0≤(n:ℝ)*p by positivity)
    have h3 : 1≤48/β := (le_div_iff₀ bp).mpr (by linarith only [b1])
    linarith only [h1,dense,h2,mul_le_mul_of_nonneg_right h3 (show 0≤(n:ℝ)*p by positivity)]
  · linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),ten,np]
theorem parameters (α β γ ξ e K δ : ℝ) (ap : 0<α) (bp : 0<β) (b1 : β≤1) (gp : 0<γ) (g1 : γ≤1)
    (xp : 0<ξ) (xh : ξ<1/2) (ep : 0<e) (ep1 : e≤1) (dp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      let n := ⌊α*N⌋₊
      let q := ⌊γ*n*p/20⌋₊
      let r := ⌊β*n/4⌋₊
      let h := ⌈2*(n:ℝ)^2*p⌉₊
      let m := e*q
      0<N ∧ 0<p ∧ p≤1 ∧ 6 ≤ m ∧ 12*log N≤δ^2*p*m ∧ K≤p*q ∧ 2*q≤n ∧
        4*(r:ℝ)≤β*n ∧ γ*n*p/40≤q ∧ β*n/8≤r ∧ (h:ℝ)≤3*n^2*p ∧
        3*(N:ℝ)≤n^2*p ∧ 8*log N≤48/β*n*p ∧ log 4≤n*p := by
  filter_upwards [uniform α β γ ξ e K δ ap bp b1 gp g1 xp xh ep ep1 dp,eventually_ge_atTop 1] with N run hn
  exact run _ le_rfl (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)) _ le_rfl
end InheritanceScale
