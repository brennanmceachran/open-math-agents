import Mathlib
namespace SampledPositions
open Finset
variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I] [DecidableEq A]
/-- A test on specified sample positions pays only for the tested positions.
All assignments on their complement extend independently. -/
theorem lift (J : Finset I) (D : Finset (J → A)) :
    (univ.filter (fun f : I → A => (fun j : J => f j.val)∈D)).card=
      D.card*(Fintype.card A)^(Fintype.card I-J.card) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i∈J) (fun _ => A)
  have eq : univ.filter (fun f : I → A => (fun j : J => f j.val)∈D)=
      (D ×ˢ (univ:Finset ({i : I // i∉J} → A))).map e.symm.toEmbedding := by
    ext f
    rw [mem_filter,mem_map]
    simp only [mem_univ,true_and,mem_product,and_true]
    constructor
    · intro h; exact ⟨e f,h,e.symm_apply_apply f⟩
    · rintro ⟨g,hg,eq⟩
      subst f
      change (e (e.symm g)).1∈D
      simpa using hg
  rw [eq,card_map,card_product,card_univ,Fintype.card_fun,Fintype.card_subtype_compl]
  simp
end SampledPositions
