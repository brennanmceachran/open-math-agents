import contributions.Erdos559.TreeStrongProduct
namespace SigmaBlowupMap
variable {I : Type*} {V W : I → Type*} {k : ℕ}
def tag (f : ∀ i,V i ↪ W i × Fin k) : (Σ i,V i) ↪ (Σ i,W i) × Fin k where
  toFun x := (⟨x.1,(f x.1 x.2).1⟩,(f x.1 x.2).2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have idx : i=j := congrArg (fun z : (Σ i,W i) × Fin k => z.1.1) eq
    subst j
    apply congrArg (Sigma.mk i)
    apply (f i).injective
    exact Prod.ext (sigma_mk_injective (congrArg Prod.fst eq)) (congrArg (fun z : (Σ i,W i) × Fin k => z.2) eq)
end SigmaBlowupMap
