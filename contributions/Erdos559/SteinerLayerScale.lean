import contributions.Erdos559.SteinerPowerLaw
import contributions.Erdos559.SteinerFirstStage

namespace SteinerLayerScale
open Finset Real Filter Topology SteinerLayerDegrees SteinerSampling SteinerPowerHost SteinerTwentyOne
open SteinerBinomialCoupling SteinerFrequentHost SteinerMarginals

theorem log_budget (q m : ℕ) (δ : ℝ) (dp : 0<δ) :
    ∀ᶠ N : ℕ in atTop, (m:ℝ)*(3+2*q*(8*log N+2)^3) ≤ (N:ℝ)^δ := by
  let A := (m+1:ℝ)*(3+2000*q)
  have Ap : 0<A := by dsimp [A]; positivity
  have h := ((isLittleO_log_rpow_rpow_atTop 3 dp).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<1/A by positivity)
  filter_upwards [h,(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with N hN lg
  change 1≤log (N:ℝ) at lg
  change ‖(log (N:ℝ))^(3:ℝ)‖ ≤ 1/A*‖(N:ℝ)^δ‖ at hN
  rw [Real.rpow_ofNat] at hN
  simp only [Real.norm_of_nonneg (pow_nonneg (by linarith : 0≤log (N:ℝ)) 3),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg N) δ),one_div,←div_eq_inv_mul] at hN
  have p3 := pow_le_pow_left₀ (show 0≤8*log (N:ℝ)+2 by linarith) (show 8*log (N:ℝ)+2≤10*log N by linarith) 3
  have lg3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) lg 3
  have h0 := (le_div_iff₀ Ap).mp hN
  dsimp [A] at h0
  nlinarith only [h0,mul_le_mul_of_nonneg_left p3 (show 0≤2*(m:ℝ)*q by positivity),
    mul_le_mul_of_nonneg_left lg3 (show 0≤3*(m:ℝ) by positivity),
    mul_nonneg (show 0≤(3+2000*(q:ℝ)) by positivity) (pow_nonneg (by linarith : 0≤log (N:ℝ)) 3)]

theorem full_host_above (minimum : ℕ) (s : ℕ) (sp : 0<s) (ε α ρ δ : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (loss : 16*ρ≤α/3200*α) (dp : 0<δ) (dh : δ<1/2) :
    ∃ q : ℕ, minimum≤q ∧ q.Prime ∧ ∀ η : ℝ, 0<η → η≤1 → ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ S : Finset (Finset (Fin N)),
      (∀ B∈S,B.card=q) ∧ (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) ∧
      let u := (N:ℝ)^(-1/2+δ)
      let p := 1-(1-u)^(q.choose 2)
      let D := p*(((N-1)/(q-1):ℕ):ℝ)
      ∀ Bad⊆(allEdges (Fin N)).powerset, (∑ X∈Bad,wt (allEdges (Fin N)) X u)≤1/100 →
        ∃ Y⊆S, Good N q s ε α ρ η p Y ∧ 0<wt S Y p ∧
        (∑ X∈Bad.filter (fun X => active S pairs X=Y),wt (allEdges (Fin N)) X u)≤(1/10)*wt S Y p ∧
        ∃ z : ℕ, (1-η)*D≤z ∧ (z:ℝ)≤(1+η)*D ∧ ∃ M : Fin z → Finset (Finset (Fin N)),
        (∀ i, M i ⊆ Y ∧ (M i:Set (Finset (Fin N))).PairwiseDisjoint id ∧
          (1-η)*N≤((SteinerAlmostMatchings.covers (M i)).card:ℝ)) ∧
        (∀ i j,i≠j → Disjoint (M i) (M j)) ∧
        ∃ E⊆(ground M).powerset, (∑ X∈E,wt (ground M) X (log N/N))≤2/(N:ℝ)^4 ∧
          ∀ X∈(ground M).powerset\E, ((gamma M X Y).edgeFinset.card:ℝ)≤(n:ℝ)^(3/2+2*δ) := by
  classical
  obtain ⟨q,mq,prime,base⟩ := SteinerFirstStage.exists_host_above minimum s sp ε α ρ δ ep ap a1 loss dp dh
  refine ⟨q,mq,prime,?_⟩
  intro η etap eta1
  let a : ℝ := 3/2+δ
  let b := a+δ/2
  have bp : 0≤b := by dsimp [b,a]; linarith
  have hp : 0<δ/2 := by positivity
  obtain ⟨n₀,large⟩ := eventually_atTop.mp (log_budget q (q.choose 2) (δ/2) hp)
  have pad := ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((q:ℝ)^b)
  filter_upwards [base η etap eta1,eventually_ge_atTop (max 2 n₀),pad] with n main hn pad
  obtain ⟨N,nN,Nq,S,sz,uniq,pick⟩ := main
  refine ⟨N,nN,Nq,S,sz,uniq,?_⟩
  dsimp only
  intro Bad sub rare
  let u := (N:ℝ)^(-1/2+δ)
  let p := 1-(1-u)^(q.choose 2)
  have n2 : 2≤N := by omega
  have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have Np : (0:ℝ)<N := by linarith
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (show 0<n by omega)
  have up : 0<u := rpow_pos_of_pos Np _
  obtain ⟨lo,pu,p1⟩ := SteinerCoupledScale.activation (q.choose 2) (Nat.choose_pos prime.two_le) u up.le
    (rpow_le_one_of_one_le_of_nonpos one (by linarith))
  have pp : 0≤p := up.le.trans lo
  obtain ⟨Y,yS,good,_,yp,cond⟩ := pick Bad sub rare
  refine ⟨Y,yS,good,yp,cond,?_⟩
  obtain ⟨z,low,hi,M,ms,dis⟩ := good.2.2
  simp only [Fintype.card_fin] at ms
  refine ⟨z,low,hi,M,ms,dis,?_⟩
  have dN : (N-1)/(q-1)≤N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have layers : (z:ℝ)≤2*p*N := by
    apply hi.trans
    change (1+η)*(p*_) ≤ _
    calc _ ≤ 2*(p*(N:ℝ)) := by gcongr <;> first | linarith | exact_mod_cast dN
         _ = _ := by ring
  obtain ⟨E,subE,err,small⟩ := SteinerPowerLaw.edge_event Y M q prime.pos (by simpa using n2) p pp p1
    (by simpa using layers) (by simpa using good.1) (fun i => (ms i).2.1) (fun i B hb => sz B (yS ((ms i).1 hb)))
  simp only [Fintype.card_fin] at err small
  refine ⟨E,subE,err,fun X hx => (small X hx).trans ?_⟩
  have logN := large N (by omega)
  have eqv : u*(N:ℝ)^2=(N:ℝ)^a := by dsimp [u,a]; rw [show (3/2+δ:ℝ)=(-1/2+δ)+2 by ring,rpow_add Np (-1/2+δ) 2,rpow_two]
  have pos : 0≤(3+2*(q:ℝ)*(8*log N+2)^3) := by have := log_nonneg one; positivity
  calc p*(N:ℝ)^2*(3+2*q*(8*log N+2)^3) ≤ (u*(N:ℝ)^2)*((q.choose 2:ℝ)*(3+2*q*(8*log N+2)^3)) := by
          nlinarith only [mul_le_mul_of_nonneg_right pu (mul_nonneg (sq_nonneg (N:ℝ)) pos)]
       _ ≤ (N:ℝ)^a*(N:ℝ)^(δ/2) := by rw [eqv]; gcongr
       _ = (N:ℝ)^b := (rpow_add Np _ _).symm
       _ ≤ (q:ℝ)^b*(n:ℝ)^b := by rw [←mul_rpow (Nat.cast_nonneg _) np.le]; exact rpow_le_rpow Np.le (by exact_mod_cast Nq) bp
       _ ≤ (n:ℝ)^(δ/2)*(n:ℝ)^b := mul_le_mul_of_nonneg_right pad (rpow_nonneg np.le _)
       _ = _ := by rw [←rpow_add np]; dsimp [b,a]; congr 1; ring
theorem full_host (s : ℕ) (sp : 0<s) (ε α ρ δ : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (loss : 16*ρ≤α/3200*α) (dp : 0<δ) (dh : δ<1/2) :
    ∃ q : ℕ, q.Prime ∧ ∀ η : ℝ, 0<η → η≤1 → ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ S : Finset (Finset (Fin N)),
      (∀ B∈S,B.card=q) ∧ (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) ∧
      let u := (N:ℝ)^(-1/2+δ)
      let p := 1-(1-u)^(q.choose 2)
      let D := p*(((N-1)/(q-1):ℕ):ℝ)
      ∀ Bad⊆(allEdges (Fin N)).powerset, (∑ X∈Bad,wt (allEdges (Fin N)) X u)≤1/100 →
        ∃ Y⊆S, Good N q s ε α ρ η p Y ∧ 0<wt S Y p ∧
        (∑ X∈Bad.filter (fun X => active S pairs X=Y),wt (allEdges (Fin N)) X u)≤(1/10)*wt S Y p ∧
        ∃ z : ℕ, (1-η)*D≤z ∧ (z:ℝ)≤(1+η)*D ∧ ∃ M : Fin z → Finset (Finset (Fin N)),
        (∀ i, M i ⊆ Y ∧ (M i:Set (Finset (Fin N))).PairwiseDisjoint id ∧
          (1-η)*N≤((SteinerAlmostMatchings.covers (M i)).card:ℝ)) ∧
        (∀ i j,i≠j → Disjoint (M i) (M j)) ∧
        ∃ E⊆(ground M).powerset, (∑ X∈E,wt (ground M) X (log N/N))≤2/(N:ℝ)^4 ∧
          ∀ X∈(ground M).powerset\E, ((gamma M X Y).edgeFinset.card:ℝ)≤(n:ℝ)^(3/2+2*δ) := by
  obtain ⟨q,_,prime,rest⟩ := full_host_above 0 s sp ε α ρ δ ep ap a1 loss dp dh
  exact ⟨q,prime,rest⟩
#print axioms full_host_above
#print axioms full_host
end SteinerLayerScale
