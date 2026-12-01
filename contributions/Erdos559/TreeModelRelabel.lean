import contributions.Erdos559.TreeStrongProduct
namespace TreeModelRelabel
open SimpleGraph
open scoped Classical
variable {V W : Type*} [Fintype W] (G : SimpleGraph V) (T : SimpleGraph W)
theorem relabel (k d : ℕ) (tree : T.IsTree) (deg : ∀ x,T.degree x ≤ d) (f : V ↪ W × Fin k)
    (edge : ∀ v w,G.Adj v w → (TreeStrongProduct.blowup T k).Adj (f v) (f w)) :
    ∃ Q : SimpleGraph (Fin (Fintype.card W)),Q.IsTree ∧ (∀ x,Q.degree x ≤ d) ∧
      ∃ F : V ↪ Fin (Fintype.card W) × Fin k,∀ v w,G.Adj v w → (TreeStrongProduct.blowup Q k).Adj (F v) (F w) := by
  let e := Fintype.equivFin W
  let Q := T.comap e.symm
  let iso := Iso.comap e.symm T
  let F := f.trans (e.prodCongr (Equiv.refl (Fin k))).toEmbedding
  refine ⟨Q,iso.isTree_iff.mpr tree,?_,F,?_⟩
  · intro x
    exact (iso.degree_eq x).symm.trans_le (deg _)
  · intro v w h
    refine ⟨fun z => h.ne (F.injective z),?_⟩
    rcases (edge v w h).2 with eq|adj
    · exact Or.inl (congrArg e eq)
    · right
      change T.Adj (e.symm (e (f v).1)) (e.symm (e (f w).1))
      simpa only [Equiv.symm_apply_apply] using adj
end TreeModelRelabel
