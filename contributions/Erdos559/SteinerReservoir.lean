import Mathlib
/-! Intersection concentration for blocks of a finite Steiner pair design. -/
namespace SteinerBlockMoments
open Finset
variable {V : Type*} [DecidableEq V]

theorem switch_count {J K : Type*} (S : Finset J) (T : Finset K) (P : J → K → Prop)
    [∀ j, DecidablePred (P j)] [∀ k, DecidablePred (fun j => P j k)] :
    ∑ j∈S, (T.filter (P j)).card = ∑ k∈T, (S.filter (fun j => P j k)).card := by
  simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]

theorem first (S : Finset (Finset V)) (A : Finset V) (d : ℕ)
    (deg : ∀ x∈A, (S.filter (fun B => x∈B)).card=d) :
    ∑ B∈S, (B∩A).card = A.card*d := by
  have eqv (B : Finset V) : B∩A = A.filter (fun x => x∈B) := by ext; simp [and_comm]
  simp_rw [eqv]
  rw [switch_count]; exact sum_const_nat deg

theorem pair_sum (S : Finset (Finset V)) (A : Finset V)
    (linear : ∀ B∈S, ∀ D∈S, ∀ x∈B, ∀ y∈B, x≠y → x∈D → y∈D → B=D) :
    ∑ B∈S, (B∩A).offDiag.card ≤ A.offDiag.card := by
  let pairs (B : Finset V) := (B∩A).offDiag
  have dis : (S : Set (Finset V)).PairwiseDisjoint pairs := by
    intro B hB D hD ne
    apply disjoint_left.mpr
    intro z h1 h2
    obtain ⟨x,y,diff⟩ := mem_offDiag.mp h1
    obtain ⟨x',y',_⟩ := mem_offDiag.mp h2
    exact ne (linear B hB D hD _ (mem_inter.mp x).1 _ (mem_inter.mp y).1 diff (mem_inter.mp x').1 (mem_inter.mp y').1)
  change ∑ B∈S, (pairs B).card ≤ _
  rw [← card_biUnion dis]
  apply card_le_card
  intro z hz
  obtain ⟨B,_,hb⟩ := mem_biUnion.mp hz
  obtain ⟨x,y,ne⟩ := mem_offDiag.mp hb
  exact mem_offDiag.mpr ⟨(mem_inter.mp x).2,(mem_inter.mp y).2,ne⟩

theorem degree (U : Finset V) (S : Finset (Finset V)) (C : ℕ)
    (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (x : V) (xu : x∈U) :
    (S.filter (fun B => x∈B)).card*(C-1) = U.card-1 := by
  let D := S.filter (fun B => x∈B)
  have count (B : Finset V) (hB : B∈D) :
      ((U.erase x).filter (fun y => y∈B)).card=C-1 := by
    have h := mem_filter.mp hB
    have eqv : (U.erase x).filter (fun y => y∈B) = B.erase x := by
      ext y
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h' => ⟨⟨h'.1,inside B h.1 h'.2⟩,h'.2⟩⟩
    rw [eqv,card_erase_of_mem h.2,size B h.1]
  rw [← sum_const_nat count,switch_count]
  have one (y : V) (hy : y∈U.erase x) : (D.filter (fun B => y∈B)).card=1 := by
    simpa only [D,filter_filter] using steiner x xu y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  rw [sum_const_nat one,Nat.mul_one,card_erase_of_mem xu]

/-- Bound the total squared deviation for one arbitrary cell of vertices. -/
theorem variance (S : Finset (Finset V)) (A : Finset V) (d : ℕ) (μ : ℝ)
    (deg : ∀ x∈A, (S.filter (fun B => x∈B)).card=d)
    (linear : ∀ B∈S, ∀ D∈S, ∀ x∈B, ∀ y∈B, x≠y → x∈D → y∈D → B=D)
    (mean : (S.card:ℝ)*μ=A.card*(d:ℝ)) (spread : (A.card:ℝ)^2 ≤ S.card*μ^2) :
    ∑ B∈S, (((B∩A).card:ℝ)-μ)^2 ≤ S.card*μ := by
  have h1 : ∑ B∈S, ((B∩A).card:ℝ) = S.card*μ := by rw [mean]; exact_mod_cast first S A d deg
  have ident (T : Finset V) : ((T.offDiag.card:ℕ):ℝ) + T.card = (T.card:ℝ)^2 := by
    have n : T.offDiag.card+T.card=T.card*T.card := by
      rw [offDiag_card]; cases h : T.card with
      | zero => simp
      | succ k => have h := Nat.le_mul_of_pos_right (k+1) (by omega : 0<k+1); omega
    rw [sq]; exact_mod_cast n
  have h2 : ∑ B∈S, (((B∩A).offDiag.card:ℕ):ℝ) ≤ (A.offDiag.card:ℝ) := by exact_mod_cast pair_sum S A linear
  have h3 (B : Finset V) : (((B∩A).card:ℝ)-μ)^2 =
      ((B∩A).offDiag.card:ℝ) + (B∩A).card - 2*((B∩A).card:ℝ)*μ + μ^2 := by nlinarith only [ident (B∩A)]
  simp_rw [h3]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [h1,h2,spread,ident A,congrArg (fun x : ℝ => 2*x*μ) h1]
#print axioms degree
#print axioms variance
end SteinerBlockMoments

namespace SteinerBlockMoments
open Finset
variable {V : Type*} [DecidableEq V]

theorem design_variance (U : Finset V) (S : Finset (Finset V)) (C : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (A : Finset V) (AU : A⊆U) :
    let μ : ℝ := C*(A.card:ℝ)/U.card
    ∑ B∈S, (((B∩A).card:ℝ)-μ)^2 ≤ S.card*μ := by
  classical
  let n := U.card
  let d := (n-1)/(C-1)
  let μ : ℝ := C*(A.card:ℝ)/n
  have dpos : 0<d := Nat.div_pos (by dsimp [n]; omega) (by omega)
  have deg (x : V) (xu : x∈U) : (S.filter (fun B => x∈B)).card=d := by
    have h := degree U S C size inside steiner x xu
    dsimp [d,n]
    rw [← h,Nat.mul_div_cancel _ (by omega : 0<C-1)]
  have Bsum : S.card*C=n*d := by
    have h := first S U d deg
    have all (B : Finset V) (hB : B∈S) : (B∩U).card=C := by rw [inter_eq_left.mpr (inside B hB),size _ hB]
    rwa [sum_const_nat all] at h
  obtain ⟨x,xu⟩ := card_pos.mp (show 0<U.card by omega)
  have dx := degree U S C size inside steiner x xu
  rw [deg x xu] at dx
  change d*(C-1)=n-1 at dx
  have np : 0 < n := by dsimp [n]; omega
  have cp : 0 < C := by omega
  have dm : n ≤ d*C := by rw [Nat.mul_sub,Nat.mul_one] at dx; omega
  have npos : (0:ℝ)<n := by exact_mod_cast np
  have prod : (S.card:ℝ)*C=n*(d:ℝ) := by exact_mod_cast Bsum
  have dom : (n:ℝ) ≤ d*(C:ℝ) := by exact_mod_cast dm
  have mean : (S.card:ℝ)*μ = A.card*(d:ℝ) := by
    dsimp [μ]; field_simp; linarith only [congrArg (fun z : ℝ => z*A.card) prod]
  have md : (A.card:ℝ) ≤ μ*d := by
    dsimp [μ]
    rw [div_mul_eq_mul_div,le_div_iff₀ npos]
    linarith only [mul_le_mul_of_nonneg_right dom (Nat.cast_nonneg (α := ℝ) A.card)]
  have lin (B) (hB : B∈S) (D) (hD : D∈S) (x) (xb : x∈B) (y) (yb : y∈B)
      (ne : x≠y) (xd : x∈D) (yd : y∈D) : B=D := by
    let E := S.filter (fun K => x∈K ∧ y∈K)
    have one : E.card=1 := steiner x (inside _ hB xb) y (inside _ hB yb) ne
    obtain ⟨K,hK⟩ := card_eq_one.mp one
    have hb : B∈E := mem_filter.mpr ⟨hB,xb,yb⟩
    have hd : D∈E := mem_filter.mpr ⟨hD,xd,yd⟩
    rw [hK,mem_singleton] at hb hd
    exact hb.trans hd.symm
  apply variance S A d μ (fun x hx => deg x (AU hx)) lin mean
  linarith only [mul_le_mul_of_nonneg_left md (Nat.cast_nonneg (α := ℝ) A.card),
    congrArg (fun z : ℝ => z*μ) mean]
#print axioms design_variance
end SteinerBlockMoments

namespace SteinerRichBlocks
open Finset SteinerBlockMoments
variable {V : Type*} [DecidableEq V]
theorem few_poor {I : Type*} [Fintype I] (S : Finset (Finset V)) (P : I → Finset V)
    (μ β : ℝ) (mp : 0 < μ) (bp : 0 < β) (tp : 0 < Fintype.card I) (large : 8 ≤ β^2*μ)
    (var : ∀ i, ∑ B∈S, (((B ∩ P i).card:ℝ)-μ)^2 ≤ S.card*μ) :
    let poor (B : Finset V) := univ.filter (fun i => ((B∩P i).card:ℝ)<μ/2)
    let bad := S.filter (fun B => β*Fintype.card I/2 ≤ (poor B).card)
    (bad.card:ℝ) ≤ β*S.card := by
  classical
  dsimp only
  let poor (B : Finset V) := univ.filter (fun i => ((B∩P i).card:ℝ)<μ/2)
  let bad := S.filter (fun B => β*Fintype.card I/2 ≤ (poor B).card)
  let low (i : I) := S.filter (fun B => ((B∩P i).card:ℝ)<μ/2)
  have cell (i : I) : ((low i).card:ℝ)*μ ≤ 4*S.card := by
    have one (B : Finset V) (hb : B∈low i) : μ^2/4 ≤ (((B∩P i).card:ℝ)-μ)^2 := by
      have h : ((B∩P i).card:ℝ)<μ/2 := (mem_filter.mp hb).2
      nlinarith [mul_nonneg (show 0≤ μ/2-(B∩P i).card by linarith) (show 0≤ 3*μ/2-(B∩P i).card by linarith)]
    have h := sum_le_sum one
    have mono := sum_le_sum_of_subset_of_nonneg (filter_subset .. : low i⊆S)
      (fun B _ _ => sq_nonneg (((B∩P i).card:ℝ)-μ))
    simp only [sum_const,nsmul_eq_mul] at h
    apply le_of_mul_le_mul_right _ mp
    linarith only [h,mono,var i]
  have sw : ∑ B∈S, ((poor B).card:ℝ) = ∑ i, ((low i).card:ℝ) := by
    exact_mod_cast switch_count S (univ : Finset I) (fun B i => ((B∩P i).card:ℝ)<μ/2)
  have bound := sum_le_sum (s := (univ : Finset I)) (fun i _ => cell i)
  rw [← sum_mul,← sw] at bound
  simp only [sum_const,card_univ,nsmul_eq_mul] at bound
  have mark := sum_le_sum (s := bad) (fun B h => (show β*Fintype.card I/2 ≤ ((poor B).card:ℝ) from (mem_filter.mp h).2))
  have mono := sum_le_sum_of_subset_of_nonneg (filter_subset .. : bad⊆S)
    (fun B _ _ => Nat.cast_nonneg (α := ℝ) (poor B).card)
  simp only [sum_const,nsmul_eq_mul] at mark
  have tpos : (0:ℝ)<Fintype.card I := by exact_mod_cast tp
  have tail : (bad.card:ℝ)*(β*μ) ≤ 8*S.card := by
    apply le_of_mul_le_mul_right _ tpos
    linarith only [bound,mul_le_mul_of_nonneg_right (mark.trans mono) mp.le]
  change (bad.card:ℝ) ≤ β*S.card
  apply le_of_mul_le_mul_right _ (mul_pos bp mp)
  linarith only [tail,mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) S.card)]

theorem deletion {I : Type*} [Fintype I] (B B' : Finset V) (P : I → Finset V)
    (dis : ∀ i j, i≠j → Disjoint (P i) (P j)) (sub : B'⊆B)
    (μ β : ℝ) (mp : 0 < μ)
    (few : ((univ.filter (fun i => ((B∩P i).card:ℝ)<μ/2)).card:ℝ) ≤ β*Fintype.card I/2)
    (budget : 8*((B\B').card:ℝ) ≤ β*Fintype.card I*μ) :
    ((univ.filter (fun i => ((B'∩P i).card:ℝ)<μ/4)).card:ℝ) ≤ β*Fintype.card I := by
  classical
  let old := univ.filter (fun i => ((B∩P i).card:ℝ)<μ/2)
  let new := univ.filter (fun i => ((B'∩P i).card:ℝ)<μ/4)
  let J := new\old
  let D (i : I) := (B\B')∩P i
  have hit (i : I) (hi : i∈J) : μ/4 ≤ (D i).card := by
    obtain ⟨hn,ho⟩ := mem_sdiff.mp hi
    have h1 : μ/2 ≤ ((B∩P i).card:ℝ) := by
      by_contra! h; exact ho (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h2 : ((B'∩P i).card:ℝ)<μ/4 := (mem_filter.mp hn).2
    have du : D i = (B∩P i)\(B'∩P i) := by ext; simp [D]; tauto
    have sum := card_sdiff_add_card_eq_card (show B'∩P i ⊆ B∩P i from fun x hx => mem_inter.mpr ⟨sub (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)
    have h3 : ((D i).card:ℝ)+(B'∩P i).card=(B∩P i).card := by rw [du]; exact_mod_cast sum
    linarith
  have sep : (J : Set I).PairwiseDisjoint D := fun i _ j _ ne => (dis i j ne).mono inter_subset_right inter_subset_right
  have hsum : ∑ i∈J, (D i).card ≤ (B\B').card := by
    rw [← card_biUnion sep]; exact card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_left))
  have hr : ∑ i∈J, ((D i).card:ℝ) ≤ (B\B').card := by exact_mod_cast hsum
  have h := sum_le_sum hit
  simp only [sum_const,nsmul_eq_mul] at h
  have jsize : (J.card:ℝ) ≤ β*Fintype.card I/2 := by
    apply le_of_mul_le_mul_right _ mp
    linarith only [h,hr,budget]
  have cover : (new.card:ℝ) ≤ J.card+old.card := by exact_mod_cast (card_le_card_sdiff_add_card (s := new) (t := old))
  change (old.card:ℝ) ≤ _ at few
  change (new.card:ℝ) ≤ _
  linarith
#print axioms few_poor
#print axioms deletion
end SteinerRichBlocks

namespace SteinerRichBlocks
open Finset SteinerBlockMoments
variable {V I : Type*} [DecidableEq V] [Fintype I]

/-- A single exceptional family is fixed by the cells. Every allowable
choice of deletions in the remaining blocks is covered simultaneously. -/
theorem robust (U : Finset V) (S : Finset (Finset V)) (C m : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (P : I → Finset V) (part : ∀ i, P i ⊆ U) (eqsize : ∀ i, (P i).card=m)
    (dis : ∀ i j, i≠j → Disjoint (P i) (P j))
    (β : ℝ) (bp : 0 < β) (tp : 0 < Fintype.card I) (mp : 0 < m)
    (large : 8 ≤ β^2*(C*m/(U.card:ℝ))) :
    ∃ F ⊆ S, (F.card:ℝ) ≤ β*S.card ∧ ∀ B∈S\F, ∀ B'⊆B,
      8*((B\B').card:ℝ) ≤ β*Fintype.card I*(C*m/(U.card:ℝ)) →
      ((univ.filter (fun i => ((B'∩P i).card:ℝ)<(C*m/(U.card:ℝ))/4)).card:ℝ) ≤ β*Fintype.card I := by
  classical
  let μ : ℝ := (C:ℝ)*m/U.card
  have cp : 0 < C := by omega
  have up : 0 < U.card := by omega
  have pos : 0 < μ := by dsimp [μ]; positivity
  let poor (B : Finset V) := univ.filter (fun i => ((B∩P i).card:ℝ)<μ/2)
  let F := S.filter (fun B => β*Fintype.card I/2 ≤ (poor B).card)
  have all (i : I) := design_variance U S C c2 cn size inside steiner (P i) (part i)
  have few := few_poor S P μ β pos bp tp large (fun i => by simpa only [eqsize] using all i)
  refine ⟨F,filter_subset ..,few,?_⟩
  intro B hB B' sub cost
  obtain ⟨BS,no⟩ := mem_sdiff.mp hB
  apply deletion B B' P dis sub μ β pos _ cost
  change ((poor B).card:ℝ) ≤ _
  exact (lt_of_not_ge (fun h => no (mem_filter.mpr ⟨BS,h⟩))).le
#print axioms robust
end SteinerRichBlocks

/-! Finite Bernoulli sampling of the blocks of a design. -/
namespace SteinerSampling
open Finset
variable {L : Type*} [DecidableEq L]

def wt (S T : Finset L) (p : ℝ) := p^T.card*(1-p)^(S\T).card

theorem total (S : Finset L) (p : ℝ) : ∑ T∈S.powerset, wt S T p = 1 := by
  simpa [wt] using (prod_add (fun _ : L => p) (fun _ : L => 1-p) S).symm

theorem generating (S F : Finset L) (sub : F⊆S) (p r : ℝ) :
    ∑ T∈S.powerset, wt S T p*r^(T∩F).card = (1+p*(r-1))^F.card := by
  let u (i : L) := p*(if i∈F then r else 1)
  have term (T : Finset L) : (∏ i∈T, u i) * (∏ _i∈S\T, (1-p)) = wt S T p*r^(T∩F).card := by
    simp only [u,prod_mul_distrib,prod_const,prod_ite,prod_const_one,mul_one,filter_mem_eq_inter,wt]
    ring
  simp_rw [← term]
  rw [← prod_add]
  have each (i : L) : u i+(1-p) = if i∈F then 1+p*(r-1) else 1 := by
    by_cases hi : i∈F <;> simp [u,hi] <;> ring
  simp_rw [each]
  simp [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem mgf (S F : Finset L) (sub : F⊆S) (p θ : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    ∑ T∈S.powerset, wt S T p*Real.exp (θ*(T∩F).card) ≤
      Real.exp (p*(Real.exp θ-1)*F.card) := by
  have idn (k : ℕ) : Real.exp (θ*k) = (Real.exp θ)^k := by rw [mul_comm,Real.exp_nat_mul]
  simp_rw [idn]
  rw [generating S F sub, mul_comm _ (F.card:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · nlinarith [mul_nonneg p0 (Real.exp_pos θ).le]
  · linarith only [Real.add_one_le_exp (p*(Real.exp θ-1))]

theorem tail (S F : Finset L) (sub : F⊆S) (p θ c : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    ∑ T∈S.powerset.filter (fun T => c≤θ*(T∩F).card), wt S T p ≤
      Real.exp (p*(Real.exp θ-1)*F.card-c) := by
  let E := S.powerset.filter (fun T => c≤θ*(T∩F).card)
  have pos (T : Finset L) : 0≤wt S T p := by unfold wt; positivity
  have lower := sum_le_sum (s := E) (fun T h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show c≤θ*(T∩F).card from (mem_filter.mp h).2)) (pos T))
  have mono := sum_le_sum_of_subset_of_nonneg (filter_subset .. : E⊆S.powerset)
    (fun T _ _ => mul_nonneg (pos T) (Real.exp_pos (θ*(T∩F).card)).le)
  rw [← sum_mul] at lower
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  exact lower.trans (mono.trans (mgf S F sub p θ p0 p1))

theorem upper_bad (S F : Finset L) (sub : F⊆S) (p β : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (few : (F.card:ℝ) ≤ β*S.card) :
    ∑ T∈S.powerset.filter (fun T => 3*β*p*S.card ≤ (T∩F).card), wt S T p ≤
      Real.exp (-(β*p*S.card)) := by
  have h := tail S F sub p 1 (3*β*p*S.card) p0 p1
  simp only [one_mul] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have e : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  nlinarith only [mul_le_mul_of_nonneg_right e (mul_nonneg p0 (Nat.cast_nonneg (α := ℝ) F.card)),
    mul_le_mul_of_nonneg_left few p0]
#print axioms upper_bad
end SteinerSampling

namespace SteinerSampling
open Finset
variable {L K : Type*} [DecidableEq L] [DecidableEq K]

theorem family_union (S : Finset L) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (A : Finset K) (E : K → Finset (Finset L)) (δ : ℝ)
    (each : ∀ i∈A, ∑ T∈E i, wt S T p ≤ δ) :
    ∑ T∈A.biUnion E, wt S T p ≤ A.card*δ := by
  classical
  let W (T : Finset L) (i : K) := if T∈E i then wt S T p else 0
  have pos (T : Finset L) : 0≤wt S T p := by unfold wt; positivity
  have one (T : Finset L) (hT : T∈A.biUnion E) : wt S T p ≤ ∑ i∈A, W T i := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hT
    rw [← show W T i=wt S T p by simp [W,h]]
    exact single_le_sum (fun j _ => by dsimp [W]; split <;> first | exact pos T | exact le_rfl) hi
  have h := sum_le_sum one
  rw [sum_comm] at h
  apply h.trans
  calc
    _ ≤ ∑ _i∈A, δ := by
      apply sum_le_sum
      intro i hi
      have eqv : (A.biUnion E).filter (fun T => T∈E i) = E i := by
        ext T; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
      simpa only [W,← sum_filter,eqv] using each i hi
    _ = _ := by simp

theorem upper_uniformly (S : Finset L) (A : Finset K) (F : K → Finset L) (p β : ℝ)
    (p0 : 0≤p) (p1 : p≤1) (sub : ∀ i∈A, F i ⊆ S) (few : ∀ i∈A, ((F i).card:ℝ) ≤ β*S.card) :
    ∑ T∈S.powerset.filter (fun T => ∃ i∈A, 3*β*p*S.card ≤ (T∩F i).card), wt S T p ≤
      A.card * Real.exp (-(β*p*S.card)) := by
  classical
  let E (i : K) := S.powerset.filter (fun T => 3*β*p*S.card ≤ (T∩F i).card)
  have eqv : S.powerset.filter (fun T => ∃ i∈A, 3*β*p*S.card ≤ (T∩F i).card) = A.biUnion E := by ext; simp [E]; aesop
  rw [eqv]
  exact family_union S p p0 p1 A E _ (fun i hi => upper_bad S (F i) (sub i hi) p β p0 p1 (few i hi))

theorem lower_total (S : Finset L) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    ∑ T∈S.powerset.filter (fun T => (T.card:ℝ) ≤ p*S.card/2), wt S T p ≤ Real.exp (-(p*S.card)/10) := by
  classical
  have h := tail S S (by rfl) p (-1) (-(p*S.card/2)) p0 p1
  have eqv : S.powerset.filter (fun T => -(p*S.card/2) ≤ -1*((T∩S).card:ℝ)) =
      S.powerset.filter (fun T => (T.card:ℝ) ≤ p*S.card/2) := by
    apply filter_congr
    intro T hT
    rw [inter_eq_left.mpr (mem_powerset.mp hT)]
    constructor <;> intro hh <;> linarith
  rw [eqv] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have c : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith only [Real.exp_one_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right c (mul_nonneg p0 (Nat.cast_nonneg (α := ℝ) S.card))]
#print axioms upper_uniformly
#print axioms lower_total
end SteinerSampling

namespace SteinerRichBlocks
open Finset SteinerSampling
variable {V K I : Type*} [DecidableEq V] [DecidableEq K] [Fintype I]

theorem reservoir (U : Finset V) (S : Finset (Finset V)) (C m : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (A : Finset K) (P : K → I → Finset V) (part : ∀ k i, P k i⊆U) (eqsize : ∀ k i, (P k i).card=m)
    (dis : ∀ k i j, i≠j → Disjoint (P k i) (P k j))
    (β p : ℝ) (bp : 0 < β) (tp : 0 < Fintype.card I) (mp : 0 < m)
    (large : 8 ≤ β^2*(C*m/(U.card:ℝ))) (p0 : 0≤p) (p1 : p≤1) :
    ∃ fail ⊆ S.powerset, (∑ T∈fail, wt S T p) ≤
      Real.exp (-(p*S.card)/10) + A.card*Real.exp (-(β*p*S.card)) ∧
      ∀ T∈S.powerset\fail, ∀ k∈A, ∀ (Z : Finset (Finset V)), Z⊆T → ∀ κ : ℝ, 0≤κ →
        κ*T.card ≤ Z.card → ∃ D⊆Z, (κ/2-3*β)*p*S.card ≤ D.card ∧
          ∀ B∈D, ∀ B'⊆B, 8*((B\B').card:ℝ) ≤ β*Fintype.card I*(C*m/(U.card:ℝ)) →
          ((univ.filter (fun i => ((B'∩P k i).card:ℝ)<(C*m/(U.card:ℝ))/4)).card:ℝ) ≤ β*Fintype.card I := by
  classical
  choose F sub few stable using fun k => robust U S C m c2 cn size inside steiner (P k)
    (part k) (eqsize k) (dis k) β bp tp mp large
  let low := S.powerset.filter (fun T => (T.card:ℝ)≤p*S.card/2)
  let high := S.powerset.filter (fun T => ∃ k∈A, 3*β*p*S.card ≤ (T∩F k).card)
  refine ⟨low∪high,union_subset (filter_subset ..) (filter_subset ..),?_,?_⟩
  · have pos (T : Finset (Finset V)) : 0≤wt S T p := by unfold wt; positivity
    have eqv : (∑ T∈low∪high, wt S T p)+(∑ T∈low∩high, wt S T p) = (∑ T∈low, wt S T p)+(∑ T∈high, wt S T p) := sum_union_inter
    have zi : 0 ≤ ∑ T∈low∩high, wt S T p := sum_nonneg (fun T _ => pos T)
    have h1 := lower_total S p p0 p1
    have h2 := upper_uniformly S A F p β p0 p1 (fun k _ => sub k) (fun k _ => few k)
    change ∑ T∈low, wt S T p ≤ _ at h1
    change ∑ T∈high, wt S T p ≤ _ at h2
    linarith only [eqv,zi,h1,h2]
  · intro T hT k hk Z ZT κ kp many
    obtain ⟨TS,ok⟩ := mem_sdiff.mp hT
    have count : p*S.card/2 ≤ T.card := by
      by_contra! h; exact ok (mem_union_left _ (mem_filter.mpr ⟨TS,h.le⟩))
    have exceptions : ((T∩F k).card:ℝ) ≤ 3*β*p*S.card := by
      by_contra! h; exact ok (mem_union_right _ (mem_filter.mpr ⟨TS,k,hk,h.le⟩))
    refine ⟨Z\F k,sdiff_subset,?_,fun B hb => ?_⟩
    · have eqv : Z\F k = Z\(T∩F k) := by ext x; simp; grind
      rw [eqv]
      have h : (Z.card:ℝ) ≤ (Z\(T∩F k)).card+(T∩F k).card := by exact_mod_cast (card_le_card_sdiff_add_card (s := Z) (t := T∩F k))
      linarith only [h,exceptions,many,mul_le_mul_of_nonneg_left count kp]
    · obtain ⟨bz,bf⟩ := mem_sdiff.mp hb
      exact stable k B (mem_sdiff.mpr ⟨(mem_powerset.mp TS) (ZT bz),bf⟩)
#print axioms reservoir
end SteinerRichBlocks

namespace SteinerCellFamilies
open Finset
variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Counting possible disjoint labeled cells costs one extra label for
all vertices outside their union. This also covers choices of the red set
and all vertices discarded when equalizing the partition. -/
theorem count (U : Finset V) (A : Finset (I → Finset V))
    (inside : ∀ P∈A, ∀ i, P i⊆U) (dis : ∀ P∈A, ∀ i j, i≠j → Disjoint (P i) (P j)) :
    A.card ≤ (Fintype.card I+1)^U.card := by
  classical
  let label (P : I → Finset V) (v : U) : Option I :=
    if h : ∃ i, v.val∈P i then some h.choose else none
  have mem (P) (hP : P∈A) (v : U) (i : I) : label P v=some i ↔ v.val∈P i := by
    unfold label
    split_ifs with h
    · rw [Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hi
        by_contra ne
        exact disjoint_left.mp (dis P hP _ _ ne) h.choose_spec hi
    · simp only [reduceCtorEq,false_iff]; exact fun hi => h ⟨i,hi⟩
  have injective : Set.InjOn label (A : Set (I → Finset V)) := by
    intro P hp Q hq eq
    funext i
    ext v
    by_cases hv : v∈U
    · have same := congrFun eq (⟨v,hv⟩ : U)
      rw [← mem P hp ⟨v,hv⟩ i,← mem Q hq ⟨v,hv⟩ i,same]
    · exact ⟨fun h => (hv (inside P hp i h)).elim,fun h => (hv (inside Q hq i h)).elim⟩
  rw [← card_image_of_injOn injective]
  simpa using card_le_card (subset_univ (A.image label))
#print axioms count
end SteinerCellFamilies
