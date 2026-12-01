import Mathlib
namespace SampleEnumeration
open Finset
variable {U : Type*} [DecidableEq U]

/-- Every ordering of a bad subset is bad. Counting orderings transfers a
with-replacement word bound to uniform subsets at a cost of at most 2^q. -/
theorem count (S : Finset U) (q : ℕ) (half : 2*q≤S.card)
    (bad : Finset (Finset U)) (sub : bad⊆S.powersetCard q) (W : Finset (Fin q → S))
    (hit : ∀ Q∈bad,∀ f : Fin q → S,univ.image (fun i => (f i).val)=Q → f∈W)
    (δ : ℝ) (dp : 0≤δ) (bound : (W.card:ℝ)≤δ*(S.card:ℝ)^q) :
    (bad.card:ℝ)≤(2:ℝ)^q*δ*(S.card.choose q:ℝ) := by
  classical
  have data (Q : bad) := mem_powersetCard.mp (sub Q.property)
  let word (Q : bad) (e : Fin q ≃ Q.val) (j : Fin q) : S := ⟨(e j).val,(data Q).1 (e j).property⟩
  have img (Q : bad) (e : Fin q ≃ Q.val) : univ.image (fun j => (word Q e j).val)=Q.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (e j).property
    · intro hx
      exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let family (Q : bad) := (univ : Finset (Fin q ≃ Q.val)).image (word Q)
  have dis : (Set.univ:Set bad).PairwiseDisjoint family := by
    intro Q _ D _ ne
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨e,_,eq⟩ := mem_image.mp hf
    obtain ⟨g,_,eq'⟩ := mem_image.mp hg
    have same : word Q e=word D g := eq.trans eq'.symm
    apply ne
    apply Subtype.ext
    calc Q.val = univ.image (fun j => (word Q e j).val) := (img Q e).symm
         _ = _ := congrArg (fun h : Fin q → S => univ.image (fun j => (h j).val)) same
         _ = D.val := img D g
  have size (Q : bad) : (family Q).card=q.factorial := by
    have inj : Function.Injective (word Q) := by
      intro e f eq
      ext j
      exact congrArg (fun a : S => a.val) (congrFun eq j)
    have same : Fintype.card (Fin q)=Fintype.card Q.val := by simp [(data Q).2]
    dsimp only [family]; rw [card_image_of_injective _ inj,card_univ,Fintype.card_equiv (Fintype.equivOfCardEq same),Fintype.card_fin]
  have contained : univ.biUnion family⊆W := by
    intro f hf
    obtain ⟨Q,_,eQ⟩ := mem_biUnion.mp hf
    obtain ⟨e,_,rfl⟩ := mem_image.mp eQ
    exact hit _ Q.property _ (img Q e)
  have comb := card_le_card contained
  rw [card_biUnion (by simpa using dis)] at comb
  simp only [size,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at comb
  have order : S.card^q≤2^q*(q.factorial*S.card.choose q) := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    calc S.card^q ≤ (2*(S.card+1-q))^q := Nat.pow_le_pow_left (by omega) _
         _ ≤ _ := by rw [mul_pow]; gcongr; apply Nat.pow_sub_le_descFactorial
  have mul := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr order : (S.card^q:ℕ)≤(_ : ℝ)) dp
  push_cast at mul
  have H := (show (bad.card:ℝ)*q.factorial≤W.card by exact_mod_cast comb).trans bound
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast Nat.factorial_pos q : (0:ℝ)<q.factorial)).mp
  nlinarith only [H,mul]

end SampleEnumeration
