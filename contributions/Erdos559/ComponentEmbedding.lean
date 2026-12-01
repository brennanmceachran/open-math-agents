import contributions.Erdos559.SigmaBlowupMap
import contributions.Erdos559.ComponentForest
namespace ComponentEmbedding
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)
abbrev parts := Equiv.sigmaFiberEquiv G.connectedComponentMk
variable {W : G.ConnectedComponent → Type*} (T : ∀ C,SimpleGraph (W C)) (k : ℕ)
theorem combine (Q : SimpleGraph (Σ C,W C)) (le : ComponentForest.graph T ≤ Q)
    (f : ∀ C : G.ConnectedComponent,C ↪ W C × Fin k)
    (edges : ∀ C u v,C.toSimpleGraph.Adj u v → (TreeStrongProduct.blowup (T C) k).Adj (f C u) (f C v)) :
    ∃ F : V ↪ (Σ C,W C) × Fin k,∀ v w,G.Adj v w → (TreeStrongProduct.blowup Q k).Adj (F v) (F w) := by
  let join := SigmaBlowupMap.tag f
  let F := (parts G).symm.toEmbedding.trans join
  refine ⟨F,?_⟩
  have restrict (C : G.ConnectedComponent) (u : C) : F u.val=join ⟨C,u⟩ := by
    exact congrArg join ((parts G).symm_apply_apply ⟨C,u⟩)
  intro v w adj
  let C := G.connectedComponentMk v
  let a : C := ⟨v,rfl⟩
  let b : C := ⟨w,ConnectedComponent.connectedComponentMk_eq_of_adj adj.symm⟩
  have h := edges C a b adj
  refine ⟨fun e => adj.ne (F.injective e),?_⟩
  rw [show F v=join ⟨C,a⟩ from restrict C a,show F w=join ⟨C,b⟩ from restrict C b]
  rcases h.2 with eq|e
  · exact Or.inl (congrArg (Sigma.mk C) eq)
  · exact Or.inr (le (ComponentForest.edge T C e))
end ComponentEmbedding
