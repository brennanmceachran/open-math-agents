import contributions.Erdos559.SteinerMarginals

namespace BinomialProjection
open Finset SteinerMarginals SteinerSampling
variable {I J K : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]

structure Law (S : Finset I) (p : ℝ) (T : Finset J) (q : ℝ) (f : Finset I → Finset J) : Prop where
  maps : ∀ X⊆S,f X⊆T
  mass : ∀ Y⊆T,(∑ X∈S.powerset.filter (fun X => f X=Y),wt S X p)=wt T Y q

theorem Law.event {S : Finset I} {T : Finset J} {p q : ℝ} {f : Finset I → Finset J}
    (law : Law S p T q f) (E : Finset (Finset J)) (sub : E⊆T.powerset) :
    (∑ X∈S.powerset.filter (fun X => f X∈E),wt S X p)=∑ Y∈E,wt T Y q := by
  rw [←sum_fiberwise_eq_sum_filter S.powerset E f (fun X => wt S X p)]
  exact sum_congr rfl (fun y hy => law.mass y (mem_powerset.mp (sub hy)))

theorem Law.comp {S : Finset I} {T : Finset J} {U : Finset K} {p q r : ℝ}
    {f : Finset I → Finset J} {g : Finset J → Finset K} (l : Law S p T q f) (m : Law T q U r g) :
    Law S p U r (g ∘ f) := by
  refine ⟨fun X sub => m.maps _ (l.maps X sub),?_⟩
  intro Z zU
  let E := T.powerset.filter (fun Y => g Y=Z)
  have ident : S.powerset.filter (fun X => (g ∘ f) X=Z)=S.powerset.filter (fun X => f X∈E) := by
    ext X
    simp only [mem_filter,mem_powerset,E,Function.comp_apply]
    exact ⟨fun h => ⟨h.1,l.maps _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [ident,l.event E (filter_subset ..)]
  exact m.mass Z zU

theorem restrict (S T : Finset I) (ts : T⊆S) (p : ℝ) :
    Law S p T p (fun X => X∩T) := by
  refine ⟨fun _ _ => inter_subset_right ..,?_⟩
  apply atom T
  intro B bt
  rw [sum_fiberwise_eq_sum_filter S.powerset B.powerset (fun X => X∩T) (fun X => wt S X p)]
  have eq : S.powerset.filter (fun X => X∩T∈B.powerset)=((S\T)∪B).powerset := by
    ext X
    simp only [mem_filter,mem_powerset]
    constructor
    · intro h x hx
      by_cases xt : x∈T
      · exact mem_union_right _ (h.2 (mem_inter.mpr ⟨hx,xt⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h.1 hx,xt⟩)
    · intro h
      refine ⟨h.trans (union_subset sdiff_subset (bt.trans ts)),?_⟩
      intro x hx
      exact (mem_union.mp (h (mem_inter.mp hx).1)).resolve_left
        (fun no => (mem_sdiff.mp no).2 (mem_inter.mp hx).2)
  have diff : S\((S\T)∪B)=T\B := by
    ext x
    simp only [mem_sdiff,mem_union]
    by_cases xt : x∈T
    · simp [xt,ts xt]
    · simp [xt]; tauto
  rw [eq,below S _ (union_subset sdiff_subset (bt.trans ts)),below T B bt,diff]

theorem complement (S : Finset I) (p : ℝ) : Law S p S (1-p) (fun X => S\X) := by
  refine ⟨fun _ _ => sdiff_subset,?_⟩
  intro Y ys
  have inv (A : Finset I) (ha : A⊆S) : S\(S\A)=A := by
    ext x
    simp only [mem_sdiff]
    by_cases hx : x∈A
    · simp [hx,ha hx]
    · simp [hx]
  have eq : S.powerset.filter (fun X => S\X=Y)={S\Y} := by
    ext X
    simp only [mem_filter,mem_powerset,mem_singleton]
    exact ⟨fun ⟨xs,h⟩ => h ▸ (inv X xs).symm,by rintro rfl; exact ⟨sdiff_subset,inv Y ys⟩⟩
  rw [eq,sum_singleton]
  simp only [wt,inv Y ys,sub_sub_cancel]
  ring
#print axioms restrict
#print axioms complement
#print axioms Law.comp
end BinomialProjection
