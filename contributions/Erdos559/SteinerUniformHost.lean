import contributions.Erdos559.SteinerReservoir

namespace SteinerSampling
open Finset
variable {L : Type*} [DecidableEq L]

theorem weighted_mgf (S : Finset L) (w : L → ℝ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (nonneg : ∀ l∈S, 0≤w l) (cap : ∀ l∈S, w l≤1) :
    ∑ T∈S.powerset, wt S T p*Real.exp (∑ i∈T, w i) ≤
      Real.exp ((Real.exp 1-1)*p*∑ i∈S, w i) := by
  let u (l : L) := p*Real.exp (w l)
  have term (T : Finset L) : (∏ l∈T, u l)*(∏ _l∈S\T, (1-p)) = wt S T p*Real.exp (∑ i∈T,w i) := by
    simp only [u,prod_mul_distrib,prod_const,wt,Real.exp_sum]; ring
  simp_rw [← term]
  rw [← prod_add, mul_sum,Real.exp_sum]
  apply prod_le_prod (fun i hi => by dsimp [u]; nlinarith [mul_nonneg p0 (Real.exp_pos (w i)).le])
  intro i hi
  have chord := convexOn_exp.2 (show (0:ℝ)∈Set.univ from trivial) (show (1:ℝ)∈Set.univ from trivial)
    (show 0≤1-w i by linarith only [cap i hi]) (nonneg i hi) (show 1-w i+w i=1 by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.exp_zero] at chord
  dsimp [u]
  linarith only [mul_le_mul_of_nonneg_left chord p0,Real.add_one_le_exp ((Real.exp 1-1)*p*w i)]

theorem weighted_upper (S : Finset L) (w : L → ℝ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (nonneg : ∀ l∈S, 0≤w l) (cap : ∀ l∈S, w l≤1) :
    ∑ T∈S.powerset.filter (fun T => 2*p*(∑ i∈S,w i) ≤ ∑ i∈T,w i), wt S T p ≤
      Real.exp (-(p*(∑ i∈S,w i))/4) := by
  let M := ∑ i∈S,w i
  let E := S.powerset.filter (fun T => 2*p*M ≤ ∑ i∈T,w i)
  have nn (T : Finset L) : 0≤wt S T p := by unfold wt; positivity
  have h := sum_le_sum (s := E) (fun T h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show 2*p*M ≤ ∑ i∈T,w i from (mem_filter.mp h).2)) (nn T))
  have incl := sum_le_sum_of_subset_of_nonneg (filter_subset .. : E ⊆ S.powerset)
    (fun T _ _ => mul_nonneg (nn T) (Real.exp_pos (∑ i∈T,w i)).le)
  rw [← sum_mul] at h
  have mpos : 0≤M := sum_nonneg nonneg
  have mg := weighted_mgf S w p p0 p1 nonneg cap
  change _ ≤ Real.exp ((Real.exp 1-1)*p*M) at mg
  change (∑ T∈E, wt S T p) ≤ _
  apply le_trans ((le_div_iff₀ (Real.exp_pos _)).mpr (h.trans (incl.trans mg)))
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 11/4 by linarith only [Real.exp_one_lt_d9]) (mul_nonneg p0 mpos)]
#print axioms weighted_upper
end SteinerSampling

namespace SteinerSampledHost
open Finset SteinerSampling
variable {V : Type*} [DecidableEq V]

def host (T : Finset (Finset V)) : SimpleGraph V where
  Adj x y := x≠y ∧ ∃ B∈T, x∈B ∧ y∈B
  symm := ⟨fun _ _ ⟨ne,B,hB,hx,hy⟩ => ⟨ne.symm,B,hB,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (T : Finset (Finset V)) : DecidableRel (host T).Adj :=
  fun x y => inferInstanceAs (Decidable (x≠y ∧ ∃ B∈T, x∈B ∧ y∈B))

def area (B A W : Finset V) : ℕ := (A∩B).card*(W∩B).card

theorem edge_count (S T : Finset (Finset V)) (sub : T⊆S) (A W : Finset V) (dis : Disjoint A W)
    (unique : ∀ x∈A, ∀ y∈W, (S.filter (fun B => x∈B ∧ y∈B)).card=1) :
    ((host T).interedges A W).card = ∑ B∈T, area B A W := by
  classical
  let E (B : Finset V) := (A∩B) ×ˢ (W∩B)
  have eqv : (host T).interedges A W = T.biUnion E := by
    ext z
    rw [SimpleGraph.mem_interedges_iff,mem_biUnion]
    constructor
    · rintro ⟨a,w,_,B,hB,hx,hy⟩
      exact ⟨B,hB,mem_product.mpr ⟨mem_inter.mpr ⟨a,hx⟩,mem_inter.mpr ⟨w,hy⟩⟩⟩
    · rintro ⟨B,hB,hz⟩
      obtain ⟨xa,xb⟩ := mem_inter.mp (mem_product.mp hz).1
      obtain ⟨yw,yb⟩ := mem_inter.mp (mem_product.mp hz).2
      exact ⟨xa,yw,(fun eq => disjoint_left.mp dis xa (eq ▸ yw)),B,hB,xb,yb⟩
  have sep : (T : Set (Finset V)).PairwiseDisjoint E := by
    intro B bT D dT ne
    apply disjoint_left.mpr
    intro z hz hd
    obtain ⟨xa,xb⟩ := mem_inter.mp (mem_product.mp hz).1
    obtain ⟨yw,yb⟩ := mem_inter.mp (mem_product.mp hz).2
    obtain ⟨L,ex⟩ := card_eq_one.mp (unique _ xa _ yw)
    have h1 : B∈S.filter (fun J => z.1∈J ∧ z.2∈J) := mem_filter.mpr ⟨sub bT,xb,yb⟩
    have h2 : D∈S.filter (fun J => z.1∈J ∧ z.2∈J) := mem_filter.mpr ⟨sub dT,(mem_inter.mp (mem_product.mp hd).1).2,(mem_inter.mp (mem_product.mp hd).2).2⟩
    exact ne ((mem_singleton.mp (ex ▸ h1)).trans (mem_singleton.mp (ex ▸ h2)).symm)
  rw [eqv,card_biUnion sep]
  simp [E,area]

theorem full_area (S : Finset (Finset V)) (A W : Finset V) (dis : Disjoint A W)
    (unique : ∀ x∈A, ∀ y∈W, (S.filter (fun B => x∈B ∧ y∈B)).card=1) :
    ∑ B∈S, area B A W = A.card*W.card := by
  rw [← edge_count S S (by rfl) A W dis unique,← card_product]
  congr 1
  ext z
  rw [SimpleGraph.mem_interedges_iff,mem_product]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨xa,yw⟩
    have h := unique _ xa _ yw
    obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (S.filter (fun B => z.1∈B ∧ z.2∈B)).card by omega)
    exact ⟨xa,yw,(fun eq => disjoint_left.mp dis xa (eq ▸ yw)),B,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

theorem cut_upper (S : Finset (Finset V)) (A W : Finset V) (dis : Disjoint A W)
    (unique : ∀ x∈A, ∀ y∈W, (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (C : ℕ) (cp : 0 < C) (cap : ∀ B∈S, B.card≤C) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    ∑ T∈S.powerset.filter (fun T => 2*p*A.card*W.card ≤ ((host T).interedges A W).card), wt S T p ≤
      Real.exp (-(p*A.card*W.card)/(4*(C:ℝ)^2)) := by
  classical
  let w (B : Finset V) : ℝ := (area B A W:ℝ)/(C:ℝ)^2
  have cpos : 0 < (C:ℝ)^2 := by positivity
  have le (B : Finset V) (h : B∈S) : w B≤1 := by
    apply (div_le_iff₀ cpos).mpr
    rw [one_mul,sq]; exact_mod_cast Nat.mul_le_mul ((card_le_card inter_subset_right).trans (cap B h) : (A∩B).card≤C)
      ((card_le_card inter_subset_right).trans (cap B h) : (W∩B).card≤C)
  have sumw (T : Finset (Finset V)) : ∑ B∈T, w B = (∑ B∈T, area B A W:ℕ)/(C:ℝ)^2 := by simp [w,sum_div]
  have total : ∑ B∈S, w B = (A.card:ℝ)*W.card/(C:ℝ)^2 := by rw [sumw,full_area S A W dis unique,Nat.cast_mul]
  have h := weighted_upper S w p p0 p1 (fun B _ => by dsimp [w]; positivity) le
  rw [total] at h
  have eqv : S.powerset.filter (fun T => 2*p*((A.card:ℝ)*W.card/(C:ℝ)^2) ≤ ∑ B∈T,w B) =
      S.powerset.filter (fun T => 2*p*A.card*W.card ≤ ((host T).interedges A W).card) := by
    apply filter_congr
    intro T ht
    rw [sumw,← edge_count S T (mem_powerset.mp ht) A W dis unique,← mul_div_assoc,div_le_div_iff_of_pos_right cpos]
    ring_nf
  rw [eqv] at h
  convert h using 2 <;> ring
#print axioms cut_upper
end SteinerSampledHost

namespace SteinerSampledHost
open Finset SteinerSampling
variable {V : Type*} [DecidableEq V]

theorem all_cuts (U : Finset V) (S : Finset (Finset V)) (C : ℕ) (cp : 0<C)
    (size : ∀ B∈S, B.card≤C)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (p g : ℝ) (p0 : 0≤p) (p1 : p≤1) (gp : 0≤g) :
    ∃ fail ⊆ S.powerset, (∑ T∈fail, wt S T p) ≤
      (4:ℝ)^U.card*Real.exp (-(p*(g*U.card)^2)/(4*(C:ℝ)^2)) ∧
      ∀ T∈S.powerset\fail, ∀ A⊆U, ∀ W⊆U, Disjoint A W →
        g*U.card ≤ A.card → g*U.card ≤ W.card →
        ((host T).interedges A W).card ≤ 2*p*A.card*W.card := by
  classical
  let K := (U.powerset ×ˢ U.powerset).filter (fun z => Disjoint z.1 z.2 ∧ g*U.card≤z.1.card ∧ g*U.card≤z.2.card)
  let E (z : Finset V×Finset V) := S.powerset.filter (fun T => 2*p*z.1.card*z.2.card ≤ ((host T).interedges z.1 z.2).card)
  refine ⟨K.biUnion E,biUnion_subset.mpr (fun _ _ => filter_subset ..),?_,?_⟩
  · have h := family_union S p p0 p1 K E (Real.exp (-(p*(g*U.card)^2)/(4*(C:ℝ)^2))) (by
      intro z hz
      obtain ⟨ab,dis,ma,mw⟩ := mem_filter.mp hz
      obtain ⟨au,wu⟩ := mem_product.mp ab
      have unique (x) (hx : x∈z.1) (y) (hy : y∈z.2) :=
        steiner x (mem_powerset.mp au hx) y (mem_powerset.mp wu hy) (fun eq => disjoint_left.mp dis hx (eq ▸ hy))
      apply (cut_upper S z.1 z.2 dis unique C cp size p p0 p1).trans
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      have pp := mul_le_mul ma mw (mul_nonneg gp (Nat.cast_nonneg (α := ℝ) U.card)) (Nat.cast_nonneg (α := ℝ) z.1.card)
      linarith only [mul_le_mul_of_nonneg_left pp p0])
    apply h.trans
    gcongr
    have hn := card_le_card (filter_subset (fun z : Finset V×Finset V => Disjoint z.1 z.2 ∧ g*U.card≤z.1.card ∧ g*U.card≤z.2.card) (U.powerset ×ˢ U.powerset))
    change K.card ≤ _ at hn
    simp only [card_product,card_powerset,← mul_pow] at hn
    exact_mod_cast hn
  · intro T hT A aU W wU dis ma mw
    by_contra! fail
    exact (mem_sdiff.mp hT).2 (mem_biUnion.mpr ⟨(A,W),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr aU,mem_powerset.mpr wU⟩,dis,ma,mw⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hT).1,fail.le⟩⟩)
#print axioms all_cuts
end SteinerSampledHost
