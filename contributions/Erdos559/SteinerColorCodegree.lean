import contributions.Erdos559.SteinerColorAux
namespace SteinerColorAux
open Finset HadwigerLean
variable {V : Type*} [Fintype V] [DecidableEq V] (Y : Finset (Finset V)) (k : ℕ)

theorem codegree_one
    (linear : ∀ B∈Y, ∀ A∈Y, ∀ x∈B, ∀ y∈B, x≠y → x∈A → y∈A → B=A) :
    (aux Y k).maxCodegree ≤ 1 := by
  classical
  apply Finset.sup_le
  intro u _
  apply Finset.sup_le
  intro v hv
  have ne := (mem_erase.mp hv).1
  apply card_le_one.mpr
  intro e he f hf
  have h := (mem_filter.mp he).2
  have j := (mem_filter.mp hf).2
  cases u with
  | inl b =>
    cases v with
    | inl a =>
      simp only [aux,inl_mem_disjSum,mem_singleton] at h
      exact False.elim (ne (by congr 1; exact h.2.trans h.1.symm))
    | inr xc =>
      simp only [aux,inl_mem_disjSum,inr_mem_disjSum,mem_product,mem_singleton] at h j
      exact Prod.ext (h.1.symm.trans j.1) (h.2.2.symm.trans j.2.2)
  | inr xc =>
    cases v with
    | inl a =>
      simp only [aux,inl_mem_disjSum,inr_mem_disjSum,mem_product,mem_singleton] at h j
      exact Prod.ext (h.2.symm.trans j.2) (h.1.2.symm.trans j.1.2)
    | inr yd =>
      simp only [aux,inr_mem_disjSum,mem_product,mem_singleton] at h j
      have xy : xc.1≠yd.1 := fun eq => ne (congrArg Sum.inr (Prod.ext eq.symm (h.2.2.trans h.1.2.symm)))
      have eq := linear e.1.val e.1.property f.1.val f.1.property xc.1 h.1.1 yd.1 h.2.1 xy j.1.1 j.2.1
      exact Prod.ext (Subtype.ext eq) (h.1.2.symm.trans j.1.2)
#print axioms codegree_one
end SteinerColorAux
