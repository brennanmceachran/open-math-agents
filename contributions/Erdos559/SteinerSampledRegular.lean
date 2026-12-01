import contributions.Erdos559.SteinerSampleCells
import contributions.Erdos559.SteinerConstants
import contributions.Erdos559.SteinerUniformHost

namespace SteinerSampledRegular
open Finset SparseRamseySlicing SteinerDensityBridge SteinerRegularConstants
open SteinerRichBlocks SteinerSampledHost SteinerSampling
variable {V : Type*} [DecidableEq V]

noncomputable def tol (ε : ℝ) (r : ℕ) :=
  min (min (ε/2) 1) (1/((2:ℝ)^(r+1)*(r.choose 2)+1))
noncomputable def base (ε : ℝ) (r : ℕ) := cellBase (tol ε r) (4*r)
noncomputable def limit (ε : ℝ) (r : ℕ) := 4*base ε r
noncomputable def scale (ε α : ℝ) (r : ℕ) := (1/(2*(base ε r:ℝ)))*α

/-- Simultaneously for all subgraphs, large vertex sets, and adversarial
block choices and deletions in a sampled Steiner host. The event is measured
in the full Bernoulli product space and the density coefficient is independent
of ε. -/
theorem regular_tuples (U : Finset V) (S : Finset (Finset V)) (C a b s r : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (bp : 2≤b) (sb : s≤b) (rp : 2≤r) (need : (a+b).choose a ≤ r)
    (ε α β ρ κ p : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1) (bet : 0<β) (b1 : β≤1/4)
    (deletions : 16*ρ ≤ β*α) (dp : 0<κ/2-3*β) (pp : 0<p) (p1 : p≤1)
    (room : 2*(limit ε r:ℝ) ≤ α*U.card) (designsize : 16*(limit ε r:ℝ) ≤ β^2*α*C) :
    let T := limit ε r
    let g := scale ε α r
    let τ := (κ/2-3*β)/((2:ℝ)^(r+1)*128*b^2)
    ∃ E⊆S.powerset, (∑ Y∈E, wt S Y p) ≤
       (4:ℝ)^U.card*Real.exp (-(p*(g*U.card)^2)/(4*(C:ℝ)^2)) +
       ((T:ℝ)+1)*(U.card+1)*(Real.exp (-(p*S.card)/10) + ((T:ℝ)+1)^U.card*Real.exp (-(β*p*S.card))) ∧
       ∀ Y∈S.powerset\E, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H≤host Y →
       ∀ R⊆U, α*U.card≤R.card → ∀ Z⊆Y, κ*Y.card≤Z.card → ∀ B' : Finset V → Finset V,
       (∀ B∈Z, B' B⊆B) → (∀ B∈Z, ((B\B' B).card:ℝ) ≤ ρ*C) →
       (∀ B∈Z, ∀ A⊆R∩B' B, s≤A.card → ∃ x∈A, ∃ y∈A, H.Adj x y) →
       ∃ t : ℕ, 4*r≤t ∧ t≤T ∧ ∃ P : Fin t → Finset V, ∃ Q : Finset (Fin t),
       Q.card=a ∧ (∀ i, P i⊆R) ∧ (∀ i, (P i).card=R.card/t) ∧
       α*U.card ≤ 2*T*(R.card/t:ℕ) ∧ (∀ i j, i≠j → Disjoint (P i) (P j)) ∧
       ∀ i∈Q, ∀ j∈Q, i<j → RegularPair H p ε (P i) (P j) ∧ τ*p≤(H.edgeDensity (P i) (P j):ℝ) := by
  classical
  dsimp only
  let T := limit ε r
  let g := scale ε α r
  let e := tol ε r
  let K := (2:ℝ)^(r+1)*(r.choose 2:ℝ)
  have kn : 0≤K := by dsimp [K]; positivity
  have ep' : 0<e := by dsimp [e,tol]; positivity
  have e1 : e≤1 := (min_le_left ..).trans (min_le_right ..)
  have es : e≤ε/2 := (min_le_left ..).trans (min_le_left ..)
  have eb : e*(K+1) ≤ 1 := (le_div_iff₀ (by positivity : 0<K+1)).mp (min_le_right ..)
  have ek : e*K ≤ 1 := by nlinarith only [eb,ep']
  have basep : 0 < base ε r := by
    unfold base cellBase
    exact lt_of_lt_of_le (by change 0 < max 2 (4*r); omega)
      (SparseRamseyScales.size_mono _ _ (Nat.zero_le _))
  have gp : 0<g := by dsimp [g,scale]; positivity
  have tp : 0<T := by dsimp [T,limit]; positivity
  have up : (0:ℝ)<U.card := by exact_mod_cast (show 0<U.card by omega)
  have mass := design_mass U S C c2 cn size inside steiner
  have spos : 0<S.card := by
    by_contra! neg
    have zz : S.card=0 := by omega
    rw [zz,Nat.cast_zero,zero_mul] at mass
    linarith only [mass,sq_pos_of_pos up]
  obtain ⟨E1,ss1,h1,hostok⟩ := all_cuts U S C (by omega) (fun B hB => (size B hB).le) steiner p g pp.le p1 gp.le
  obtain ⟨E2,ss2,h2,resok⟩ := all_sizes U S C T c2 cn size inside steiner β p bet pp.le p1
  refine ⟨E1∪E2,union_subset ss1 ss2,?_,?_⟩
  · have nonneg : 0≤∑ Y∈E1∩E2, wt S Y p := sum_nonneg (fun Y _ => by unfold wt; positivity)
    have eqv : (∑ Y∈E1∪E2, wt S Y p)+(∑ Y∈E1∩E2, wt S Y p) = (∑ Y∈E1, wt S Y p)+(∑ Y∈E2, wt S Y p) := sum_union_inter
    change (∑ Y∈E1∪E2, wt S Y p) ≤ (4:ℝ)^U.card*Real.exp (-(p*(g*U.card)^2)/(4*(C:ℝ)^2)) + _
    linarith only [eqv,h1,h2,nonneg]
  · intro Y hy H inst sub R rU dense Z zY many B' bs loss hit
    obtain ⟨sy,ne⟩ := mem_sdiff.mp hy
    have cutok := hostok Y (mem_sdiff.mpr ⟨sy,fun h => ne (mem_union_left _ h)⟩)
    have YS := mem_powerset.mp sy
    obtain ⟨T',g',Te,ge,_,main⟩ := red_cells (host Y) H e α ep' e1 ap a1 (4*r) (by omega)
    change T'=T at Te
    change g'=g at ge
    subst T' g'
    obtain ⟨t,low,high,P,B,pr,dis,sc,linear,_,few,reg⟩ :=
      main U R (2*p) (by positivity) sub rU dense room (fun A hA W hW d x y =>
        (cutok A hA W hW d x y).trans (by
          have h := mul_nonneg gp.le (show 0≤2*p*A.card*W.card by positivity)
          nlinarith only [h]))
    let m := R.card/t
    have tpos : 0<t := by omega
    have nroom : 2*T≤R.card := by exact_mod_cast room.trans dense
    have mpos : 0 < m := Nat.div_pos (by omega) tpos
    have mU : m≤U.card := (Nat.div_le_self ..).trans (card_le_card rU)
    have tm := floor_mass R.card t (by omega) tpos
    have tm' : (R.card:ℝ) ≤ 2*t*m := by exact_mod_cast tm
    change α*U.card ≤ 2*T*m at linear
    let μ := (C:ℝ)*m/U.card
    have ml : 8≤β^2*μ := by
      dsimp [μ]
      rw [← mul_div_assoc,le_div_iff₀ up]
      change 16*(T:ℝ) ≤ _ at designsize
      have eq1 := mul_le_mul_of_nonneg_right designsize (Nat.cast_nonneg (α:=ℝ) U.card)
      have eq2 := mul_le_mul_of_nonneg_left linear (show 0≤β^2*C by positivity)
      apply le_of_mul_le_mul_left _ (show 0<2*(T:ℝ) by positivity)
      nlinarith only [eq1,eq2]
    have ml' : 8≤μ := by
      have b2 : β^2≤1 := by nlinarith only [mul_nonneg bet.le (show 0≤1-β by linarith),b1]
      exact ml.trans (by simpa using mul_le_mul_of_nonneg_right b2 (show 0≤μ by dsimp [μ]; positivity))
    have reservoir := resok Y (mem_sdiff.mpr ⟨sy,fun h => ne (mem_union_right _ h)⟩) t m tpos high mpos mU ml
    have del (D) (hd : D∈Z) : 8*((D\B' D).card:ℝ) ≤ β*t*μ := by
      dsimp [μ]
      rw [← mul_div_assoc,le_div_iff₀ up]
      have h1 := mul_le_mul_of_nonneg_right (loss D hd) up.le
      have h2 := mul_le_mul_of_nonneg_right deletions (show 0≤(C:ℝ)*U.card by positivity)
      have h3 := mul_le_mul_of_nonneg_left (dense.trans tm') (show 0≤β*C by positivity)
      nlinarith only [h1,h2,h3]
    have uniq (D) (hd : D∈Y) (J) (hj : J∈Y) (x) (hx : x∈D) (y) (hy : y∈D) (xy : x≠y) (xj : x∈J) (yj : y∈J) : D=J := by
      let F := S.filter (fun B => x∈B ∧ y∈B)
      have one : F.card=1 := steiner x (inside _ (YS hd) hx) y (inside _ (YS hd) hy) xy
      obtain ⟨u,hu⟩ := card_eq_one.mp one
      have hd' : D∈F := mem_filter.mpr ⟨YS hd,hx,hy⟩
      have hj' : J∈F := mem_filter.mpr ⟨YS hj,xj,yj⟩
      rw [hu,mem_singleton] at hd' hj'
      exact hd'.trans hj'.symm
    let bad := B.filter (fun z => z.1<z.2)
    obtain ⟨Q,sz,pairs⟩ := sample_cells H U R Y Z B' C S.card m a b s r β κ p p ε P bad
      (by omega) mpos (by omega) pp bet.le b1 dp spos mass reservoir zY many rU pr sc dis bp sb rp low need
      (thin_bad (by omega) e B few ek) (fun z hz => (mem_filter.mp hz).2)
      (fun i j lt ok => transport H p e ε pp.le ep'.le (by linarith only [es]) _ _
        (reg i j lt (fun h => ok (mem_filter.mpr ⟨h,lt⟩)))) uniq bs del hit ml'
    exact ⟨t,low,high,P,Q,sz,pr,sc,linear,dis,pairs⟩
#print axioms regular_tuples
end SteinerSampledRegular
