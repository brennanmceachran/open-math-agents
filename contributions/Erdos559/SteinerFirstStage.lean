import contributions.Erdos559.SteinerCoupledScale

namespace SteinerFirstStage
open Finset Filter Topology Real SteinerSampling SteinerTwentyOne SteinerSampledRegular
open SteinerFrequentHost SteinerMarginals SteinerBinomialCoupling SteinerSampledHost

/-- A first-stage host at every large target order, retaining a specified
binomial high-probability property after conditional edge thinning. -/
theorem exists_host_above (minimum : ℕ) (s : ℕ) (sp : 0<s) (ε α ρ δ : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (loss : 16*ρ≤α/3200*α) (dp : 0<δ) (dh : δ<1/2) :
    ∃ q : ℕ, minimum≤q ∧ q.Prime ∧ ∀ η : ℝ, 0<η → η≤1 →
      ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ S : Finset (Finset (Fin N)),
      (∀ B∈S, B.card=q) ∧ (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) ∧
      let u := (N:ℝ)^(-1/2+δ)
      let p := 1-(1-u)^(q.choose 2)
      ∀ Bad⊆(allEdges (Fin N)).powerset, (∑ X∈Bad,wt (allEdges (Fin N)) X u)≤1/100 →
        ∃ Y⊆S, Good N q s ε α ρ η p Y ∧ ((host Y).edgeFinset.card:ℝ)≤(n:ℝ)^(3/2+2*δ) ∧ 0<wt S Y p ∧
        (∑ X∈Bad.filter (fun X => active S pairs X=Y),wt (allEdges (Fin N)) X u)≤(1/10)*wt S Y p := by
  let T := limit ε (ramseyBound s)
  let β := α/3200
  have bet : 0<β := by dsimp [β]; positivity
  obtain ⟨q,h,prime⟩ := Nat.exists_infinite_primes (max minimum ⌈16*T/(β^2*α)⌉₊)
  have hq := (le_max_right minimum _).trans h
  have qsize : 16*(T:ℝ)≤β^2*α*q := by
    have hq' : 16*T/(β^2*α)≤(q:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
    linarith only [(div_le_iff₀ (mul_pos (sq_pos_of_pos bet) ap)).mp hq']
  refine ⟨q,(le_max_left ..).trans h,prime,?_⟩
  intro η etap eta1
  obtain ⟨n₀,main⟩ := eventually_atTop.mp (host_selection q s prime.two_le sp ε α ρ η ep ap a1 loss etap eta1 qsize)
  let h : ℝ := 3/2+δ
  have hpos : 0≤h := by dsimp [h]; linarith
  have mpos := Nat.choose_pos prime.two_le
  have big := ((tendsto_rpow_atTop dp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (3*(q.choose 2:ℝ)*(q:ℝ)^h)
  filter_upwards [eventually_ge_atTop (max 1 n₀),big] with n hn bn
  obtain ⟨N,nN,Nq,S,size,unique⟩ := SteinerAffineDesign.orders q n prime (by omega)
  refine ⟨N,nN,Nq,S,size,unique,?_⟩
  let u := (N:ℝ)^(-1/2+δ)
  let p := 1-(1-u)^(q.choose 2)
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (show 0<n by omega)
  have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have Np : (0:ℝ)<N := by linarith
  have up : 0<u := rpow_pos_of_pos Np _
  have u1 : u≤1 := rpow_le_one_of_one_le_of_nonpos one (by linarith)
  obtain ⟨up',pu,p1⟩ := SteinerCoupledScale.activation (q.choose 2) mpos u up.le u1
  have den : sqrt N≤p*N := by
    apply le_trans _ (mul_le_mul_of_nonneg_right up' Np.le)
    rw [sqrt_eq_rpow]
    dsimp [u]
    rw [←rpow_add_one Np.ne']
    exact rpow_le_rpow_of_exponent_le one (by linarith)
  dsimp only
  intro Bad sub rare
  obtain ⟨Y,yS,good,positive,cond⟩ := main N (by omega) S u p up.le u1 rfl (up.trans_le up') p1 den size unique Bad sub rare
  refine ⟨Y,yS,good,good.1.trans ?_,positive,cond⟩
  have eqv : u*(N:ℝ)^2=(N:ℝ)^h := by
    dsimp [u,h]
    rw [show (3/2+δ:ℝ)=(-1/2+δ)+2 by ring,rpow_add Np (-1/2+δ) 2,rpow_two]
  have hN : (N:ℝ)^h ≤ (q:ℝ)^h*(n:ℝ)^h := by rw [←mul_rpow (Nat.cast_nonneg _) np.le]; exact rpow_le_rpow Np.le (by exact_mod_cast Nq) hpos
  have eqn : (n:ℝ)^(3/2+2*δ)=(n:ℝ)^δ*(n:ℝ)^h := by rw [←rpow_add np]; dsimp [h]; congr 1; ring
  rw [eqn]
  change 3*(q.choose 2:ℝ)*(q:ℝ)^h≤(n:ℝ)^δ at bn
  calc 3*p*(N:ℝ)^2 ≤ 3*(q.choose 2:ℝ)*(u*(N:ℝ)^2) := by nlinarith only [mul_le_mul_of_nonneg_right pu (sq_nonneg (N:ℝ))]
       _ ≤ 3*(q.choose 2:ℝ)*((q:ℝ)^h*(n:ℝ)^h) := by rw [eqv]; gcongr
       _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right bn (rpow_nonneg np.le h)]
theorem exists_host (s : ℕ) (sp : 0<s) (ε α ρ δ : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1)
    (loss : 16*ρ≤α/3200*α) (dp : 0<δ) (dh : δ<1/2) :
    ∃ q : ℕ, q.Prime ∧ ∀ η : ℝ, 0<η → η≤1 →
      ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ S : Finset (Finset (Fin N)),
      (∀ B∈S, B.card=q) ∧ (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) ∧
      let u := (N:ℝ)^(-1/2+δ)
      let p := 1-(1-u)^(q.choose 2)
      ∀ Bad⊆(allEdges (Fin N)).powerset, (∑ X∈Bad,wt (allEdges (Fin N)) X u)≤1/100 →
        ∃ Y⊆S, Good N q s ε α ρ η p Y ∧ ((host Y).edgeFinset.card:ℝ)≤(n:ℝ)^(3/2+2*δ) ∧ 0<wt S Y p ∧
        (∑ X∈Bad.filter (fun X => active S pairs X=Y),wt (allEdges (Fin N)) X u)≤(1/10)*wt S Y p := by
  obtain ⟨q,_,prime,rest⟩ := exists_host_above 0 s sp ε α ρ δ ep ap a1 loss dp dh
  exact ⟨q,prime,rest⟩
#print axioms exists_host_above
#print axioms exists_host
end SteinerFirstStage
