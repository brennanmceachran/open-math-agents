import contributions.Erdos559.SteinerLayerDegrees
import contributions.Erdos559.SteinerMarginals

namespace SteinerLayerCuts
open Finset SteinerSampling SteinerLayerDegrees
variable {B : Type*} [DecidableEq B] {z : ℕ} (M : Fin z → Finset B)

def cut (i : Fin z) (A D : Finset B) : Finset (Tag z B) :=
  (A ×ˢ D).image (fun e => (i,({e.1,e.2}:Finset B)))

theorem cut_card (i : Fin z) (A D : Finset B) (dis : Disjoint A D) :
    (cut i A D).card = A.card * D.card := by
  rw [cut,card_image_of_injOn,card_product]
  intro e he f hf eq
  obtain ⟨ea,ed⟩ := mem_product.mp he
  obtain ⟨fa,fd⟩ := mem_product.mp hf
  have pairs : ({e.1,e.2}:Finset B)={f.1,f.2} := congrArg Prod.snd eq
  have h₁ : e.1∈({f.1,f.2}:Finset B) := pairs ▸ mem_insert_self .. 
  have h₂ : e.2∈({f.1,f.2}:Finset B) := by rw [←pairs]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  apply Prod.ext
  · exact h₁.resolve_right (fun h => disjoint_left.mp dis ea (h ▸ fd))
  · exact h₂.resolve_left (fun h => disjoint_left.mp dis fa (h ▸ ed))

theorem cut_ground (i : Fin z) (A D : Finset B) (ha : A⊆M i) (hd : D⊆M i)
    (dis : Disjoint A D) : cut i A D ⊆ ground M := by
  intro t ht
  obtain ⟨⟨a,d⟩,hin,rfl⟩ := mem_image.mp ht
  obtain ⟨aa,dd⟩ := mem_product.mp hin
  have ne : a≠d := fun eq => disjoint_left.mp dis aa (eq ▸ dd)
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,mem_powersetCard.mpr ⟨?_,?_⟩⟩⟩
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (ha aa) (hd dd)
  · simp [ne]

/-- Exact probability that one ordered pair of disjoint vertex sets in a layer has
no joining edge, when all unordered pairs in all layers are independently sampled. -/
theorem no_cross_mass (i : Fin z) (A D : Finset B) (ha : A⊆M i) (hd : D⊆M i)
    (dis : Disjoint A D) (r : ℝ) :
    (∑ X∈(ground M).powerset.filter (fun X => Disjoint X (cut i A D)),wt (ground M) X r)
      = (1-r)^(A.card*D.card) := by
  let W := ground M
  let F := cut i A D
  have sub : F⊆W := cut_ground M i A D ha hd dis
  have eq : W.powerset.filter (fun X => Disjoint X F) = (W\F).powerset := by
    ext X
    simp only [mem_filter,mem_powerset,Finset.disjoint_left]
    constructor
    · rintro ⟨xw,h⟩ a hx
      exact mem_sdiff.mpr ⟨xw hx,h hx⟩
    · intro h
      exact ⟨fun a hx => (mem_sdiff.mp (h hx)).1,fun a hx => (mem_sdiff.mp (h hx)).2⟩
  change (∑ X∈W.powerset.filter (fun X => Disjoint X F),wt W X r)=_
  rw [eq,SteinerMarginals.below W (W\F) (sdiff_subset ..)]
  have rem : W\(W\F)=F := by ext a; simp only [mem_sdiff]; have ha : a∈F → a∈W := fun h => sub h; tauto
  rw [rem,cut_card i A D dis]

#print axioms no_cross_mass
end SteinerLayerCuts
