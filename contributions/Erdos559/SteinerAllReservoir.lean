import contributions.Erdos559.SteinerReservoir
namespace SteinerRichBlocks
open Finset SteinerSampling
variable {V : Type*} [DecidableEq V]

theorem all_families (U : Finset V) (S : Finset (Finset V)) (C t m : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (β p : ℝ) (bp : 0<β) (tp : 0<t) (mp : 0 < m) (large : 8 ≤ β^2*(C*m/(U.card:ℝ)))
    (p0 : 0≤p) (p1 : p≤1) :
    ∃ fail⊆S.powerset, (∑ Y∈fail, wt S Y p) ≤ Real.exp (-(p*S.card)/10) +
      ((t:ℝ)+1)^U.card*Real.exp (-(β*p*S.card)) ∧
      ∀ Y∈S.powerset\fail, ∀ P : Fin t → Finset V,
        (∀ i, P i⊆U) → (∀ i, (P i).card=m) → (∀ i j, i≠j → Disjoint (P i) (P j)) →
        ∀ Z⊆Y, ∀ κ : ℝ, 0≤κ → κ*Y.card ≤ Z.card →
        ∃ D⊆Z, (κ/2-3*β)*p*S.card ≤ D.card ∧
          ∀ B∈D, ∀ B'⊆B, 8*((B\B').card:ℝ) ≤ β*t*(C*m/(U.card:ℝ)) →
          ((univ.filter (fun i => ((B'∩P i).card:ℝ)<(C*m/(U.card:ℝ))/4)).card:ℝ) ≤ β*t := by
  classical
  let A := (Fintype.piFinset (fun _ : Fin t => U.powerset)).filter (fun P =>
    (∀ i, (P i).card=m) ∧ (∀ i j, i≠j → Disjoint (P i) (P j)))
  have au (P : Fin t → Finset V) (h : P∈A) (i) : P i⊆U :=
    mem_powerset.mp (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i)
  have sz (P : Fin t → Finset V) (h : P∈A) := (mem_filter.mp h).2.1
  have dis (P : Fin t → Finset V) (h : P∈A) := (mem_filter.mp h).2.2
  obtain ⟨F,sub,bound,ok⟩ := reservoir U S C m c2 cn size inside steiner (univ : Finset A)
    (fun k => k.val) (fun k => au _ k.property) (fun k => sz _ k.property) (fun k => dis _ k.property)
    β p bp (by simpa using tp) mp large p0 p1
  refine ⟨F,sub,bound.trans ?_,?_⟩
  · simp only [card_univ,Fintype.card_coe]
    gcongr
    exact_mod_cast (by simpa using SteinerCellFamilies.count U A au dis : A.card ≤ (t+1)^U.card)
  · intro Y hY P incl mcard sep Z zY κ kp many
    have mem : P∈A := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_powerset.mpr (incl i)),mcard,sep⟩
    simpa only [Fintype.card_fin] using ok Y hY (⟨P,mem⟩ : A) (mem_univ _) Z zY κ kp many
#print axioms all_families
end SteinerRichBlocks

namespace SteinerRichBlocks
open Finset SteinerSampling
variable {V : Type*} [DecidableEq V]
def HasReservoir (U : Finset V) (Y : Finset (Finset V)) (M C t m : ℕ) (β p : ℝ) :=
  ∀ P : Fin t → Finset V, (∀ i, P i⊆U) → (∀ i, (P i).card=m) →
    (∀ i j, i≠j → Disjoint (P i) (P j)) → ∀ Z⊆Y, ∀ κ : ℝ, 0≤κ → κ*Y.card ≤ Z.card →
      ∃ D⊆Z, (κ/2-3*β)*p*M ≤ D.card ∧
        ∀ B∈D, ∀ B'⊆B, 8*((B\B').card:ℝ) ≤ β*t*(C*m/(U.card:ℝ)) →
        ((univ.filter (fun i => ((B'∩P i).card:ℝ)<(C*m/(U.card:ℝ))/4)).card:ℝ) ≤ β*t

theorem all_sizes (U : Finset V) (S : Finset (Finset V)) (C T : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (β p : ℝ) (bp : 0<β) (p0 : 0≤p) (p1 : p≤1) :
    ∃ fail⊆S.powerset, (∑ Y∈fail, wt S Y p) ≤
      ((T:ℝ)+1)*(U.card+1)*(Real.exp (-(p*S.card)/10) + ((T:ℝ)+1)^U.card*Real.exp (-(β*p*S.card))) ∧
      ∀ Y∈S.powerset\fail, ∀ t m : ℕ, 0<t → t≤T → 0 < m → m≤U.card →
        8 ≤ β^2*(C*m/(U.card:ℝ)) → HasReservoir U Y S.card C t m β p := by
  classical
  let A := (range (T+1) ×ˢ range (U.card+1)).filter (fun z =>
    0<z.1 ∧ 0<z.2 ∧ 8 ≤ β^2*(C*z.2/(U.card:ℝ)))
  let err := Real.exp (-(p*S.card)/10) + ((T:ℝ)+1)^U.card*Real.exp (-(β*p*S.card))
  have errs (z : A) : ∃ E⊆S.powerset, (∑ Y∈E, wt S Y p) ≤ err ∧
      ∀ Y∈S.powerset\E, HasReservoir U Y S.card C z.val.1 z.val.2 β p := by
    obtain ⟨mem,ht,hm,lg⟩ := mem_filter.mp z.property
    have tz := mem_range.mp (mem_product.mp mem).1
    obtain ⟨E,sub,h,ok⟩ := all_families U S C z.val.1 z.val.2 c2 cn size inside steiner β p bp ht hm lg p0 p1
    refine ⟨E,sub,h.trans ?_,ok⟩
    dsimp [err]
    gcongr
    exact_mod_cast (show z.val.1≤T by omega)
  choose E sub bound ok using errs
  let fail := (univ : Finset A).biUnion E
  refine ⟨fail,biUnion_subset.mpr (fun z _ => sub z),?_,?_⟩
  · have h := family_union S p p0 p1 (univ : Finset A) E err (fun z _ => bound z)
    apply h.trans
    change ((univ : Finset A).card:ℝ)*err ≤ _*_*err
    apply mul_le_mul_of_nonneg_right _ (by dsimp [err]; positivity)
    simp only [card_univ,Fintype.card_coe]
    have n := card_le_card (filter_subset .. : A⊆(range (T+1) ×ˢ range (U.card+1)))
    simp only [card_product,card_range] at n
    change A.card ≤ (T+1)*(U.card+1) at n
    exact_mod_cast n
  · intro Y hY t m ht tT hm mU lg
    have zz : (t,m)∈A := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,ht,hm,lg⟩
    apply ok ⟨(t,m),zz⟩ Y
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hY).1,fun he => (mem_sdiff.mp hY).2 (mem_biUnion.mpr ⟨_,mem_univ _,he⟩)⟩
#print axioms all_sizes
end SteinerRichBlocks
