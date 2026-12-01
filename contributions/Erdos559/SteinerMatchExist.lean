import contributions.Erdos559.SteinerColorCodegree
import contributions.Erdos559.SteinerColorProjection
import contributions.Erdos559.Matching.HadwigerLean.Quantitative.MatchingApplication
import contributions.Erdos559.SteinerDegreeEvent

namespace SteinerMatchExist
open Finset SteinerColorAux HadwigerLean HadwigerLean.Theorem2 SteinerMatchingLaw
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def tolerance (q : ℕ) (η : ℝ) :=
  min (η/4) (matchingMu (q+1) (η^2/8)/8)

theorem tolerance_bounds (q : ℕ) (η : ℝ) (ep : 0<η) (e1 : η≤1) :
    0<tolerance q η ∧ tolerance q η≤1 := by
  constructor
  · unfold tolerance matchingMu
    positivity
  · apply (min_le_left ..).trans; linarith

/-- An almost-perfect matching in the assignment hypergraph simultaneously
provides many almost-perfect matchings of the original blocks. -/
theorem of_degrees (Y : Finset (Finset V)) (q : ℕ) (q2 : 2≤q) (np : 0<Fintype.card V)
    (size : ∀ B∈Y, B.card=q)
    (linear : ∀ B∈Y, ∀ A∈Y, ∀ x∈B, ∀ y∈B, x≠y → x∈A → y∈A → B=A)
    (η D : ℝ) (ep : 0<η) (e1 : η≤1) (dp : 0<D) (grow : 1≤tolerance q η*D)
    (deg : ∀ x : V, (1-tolerance q η)*D ≤ ((Y.filter (fun B => x∈B)).card:ℝ) ∧
       ((Y.filter (fun B => x∈B)).card:ℝ) ≤ (1+tolerance q η)*D) : HasMatchings Y D η := by
  classical
  let ξ := η^2/8
  let μ := matchingMu (q+1) ξ
  let β := tolerance q η
  let k := ⌈(1+β)*D⌉₊
  have bp : 0<β := (tolerance_bounds q η ep e1).1
  have bμ : β≤μ/8 := min_le_right .. 
  have bη : β≤η/4 := min_le_left .. 
  have μp : 0<μ := by linarith
  have ξp : 0<ξ := by dsimp [ξ]; positivity
  have ξ1 : ξ≤1 := by dsimp [ξ]; nlinarith only [mul_nonneg ep.le (show 0≤1-η by linarith),e1]
  have top : (1+β)*D≤(k:ℝ) := Nat.le_ceil _
  have kD : D≤(k:ℝ) := by nlinarith only [top,mul_nonneg bp.le dp.le]
  have kp : 0<k := Nat.cast_pos.mp (dp.trans_le kD)
  have kU : (k:ℝ) ≤ (1+2*β)*D := by
    have near : (k:ℝ)<(1+β)*D+1 := Nat.ceil_lt_add_one (by positivity)
    change 1≤β*D at grow
    linarith only [near,grow]
  have muD := mul_le_mul_of_nonneg_left kD μp.le
  have muB := mul_le_mul_of_nonneg_right bμ dp.le
  have hlow : (1-μ)*(k:ℝ) ≤ (1-β)*D := by linarith only [kU,muD,muB,mul_nonneg bp.le dp.le]
  have cap (x : V) : (Y.filter (fun B => x∈B)).card≤k := Nat.cast_le.mp ((deg x).2.trans top)
  have cardY : Y.card≤k*Fintype.card V := by
    have count := SteinerBlockMoments.switch_count Y (univ:Finset V) (fun B x => x∈B)
    have all (B : Finset V) (hb : B∈Y) : (univ.filter (fun x => x∈B)).card=q := by simpa using size B hb
    rw [sum_const_nat all] at count
    have hi := sum_le_sum (s:=(univ:Finset V)) (fun x _ => cap x)
    rw [←count] at hi
    simp only [sum_const,card_univ,nsmul_eq_mul] at hi
    exact (Nat.le_mul_of_pos_right _ (by omega : 0<q)).trans (by simpa [Nat.mul_comm] using hi)
  obtain ⟨L,matchp,covered⟩ := exists_almostPerfectMatching_of_degree_bounds (aux Y k)
    (r:=q+1) (D₀:=k) (B:=1) (ξ:=ξ) (by omega) ξp ξ1 kp (by decide)
    (by rw [Nat.cast_one]; change (1:ℝ)≤μ*k; change 1≤β*D at grow; linarith only [grow,muB,muD,mul_nonneg bp.le dp.le])
    (uniform Y k q size)
    (fun u _ => by cases u with
                   | inl b => exact (left_degree Y k b).le
                   | inr xc => rw [right_degree]; exact cap _)
    (fun u _ => by cases u with
                   | inl b => rw [left_degree]; change (1-μ)*(k:ℝ) ≤ k; nlinarith only [mul_nonneg μp.le (Nat.cast_nonneg (α:=ℝ) k)]
                   | inr xc => rw [right_degree]; exact hlow.trans (deg _).1)
    (codegree_one Y k linear)
  apply project L matchp D ξ η np ep e1 ξp.le (by dsimp [ξ]; nlinarith only [sq_nonneg η]) kD _ cardY covered
  linarith only [kU,mul_le_mul_of_nonneg_right bη dp.le,mul_nonneg bp.le dp.le]

/-- Lemma 5.13 for the actual block sampling law. No edge-coloring or
matching hypothesis is required. -/
theorem matching_event (S : Finset (Finset V)) (q : ℕ) (q2 : 2≤q) (qN : q≤Fintype.card V)
    (size : ∀ B∈S, B.card=q) (unique : ∀ x y : V, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (p η : ℝ) (pp : 0<p) (p1 : p≤1) (ep : 0<η) (e1 : η≤1)
    (grow : 1≤tolerance q η*(p*(((Fintype.card V-1)/(q-1):ℕ):ℝ))) :
    let D := p*(((Fintype.card V-1)/(q-1):ℕ):ℝ)
    ∃ E⊆S.powerset, (∑ Y∈E, SteinerSampling.wt S Y p) ≤ Fintype.card V*
      (2*Real.exp (-((tolerance q η)^2*D)/4)) ∧ ∀ Y∈S.powerset\E, HasMatchings Y D η := by
  classical
  let d := (Fintype.card V-1)/(q-1)
  have reg (x : V) (_ : x∈(univ:Finset V)) : (S.filter (fun B => x∈B)).card=d := by
    have h := SteinerBlockMoments.degree univ S q size (fun _ _ => subset_univ _) (fun a _ b _ => unique a b) x (mem_univ x)
    simp only [card_univ] at h
    dsimp [d]; rw [←h,Nat.mul_div_cancel _ (by omega : 0<q-1)]
  obtain ⟨bp,b1⟩ := tolerance_bounds q η ep e1
  obtain ⟨E,sub,small,ok⟩ := SteinerDegreeEvent.degree_event univ S d reg p (tolerance q η) pp.le p1 bp b1
  refine ⟨E,sub,by simpa only [card_univ] using small,?_⟩
  intro Y hy
  have yS := mem_powerset.mp (mem_sdiff.mp hy).1
  apply of_degrees Y q q2 (by omega) (fun B hb => size B (yS hb)) _ η _ ep e1
    (mul_pos pp (Nat.cast_pos.mpr (Nat.div_pos (by omega) (by omega)))) grow
    (fun x => ⟨(ok Y hy x (mem_univ _)).1.le,(ok Y hy x (mem_univ _)).2.le⟩)
  intro B hb A ha x xb y yb ne xa ya
  obtain ⟨b,eq⟩ := card_eq_one.mp (unique x y ne)
  have first : B∈S.filter (fun B => x∈B ∧ y∈B) := mem_filter.mpr ⟨yS hb,xb,yb⟩
  have second : A∈S.filter (fun B => x∈B ∧ y∈B) := mem_filter.mpr ⟨yS ha,xa,ya⟩
  rw [eq,mem_singleton] at first second
  exact first.trans second.symm
#print axioms of_degrees
#print axioms matching_event
end SteinerMatchExist
