import contributions.Erdos559.ComponentForest
namespace ConnectTreeComponents
open SimpleGraph ForestRootChain
variable {I : Type*} {W : I → Type*} [Fintype I] [Nonempty I] [∀ i,Fintype (W i)]
    (T : ∀ i,SimpleGraph (W i)) [∀ i,DecidableRel (T i).Adj]
open scoped Classical
theorem connect (base : ∀ i,W i) (parent : ∀ i,W i → W i) (level : ∀ i,W i → ℕ)
    (zeroDepth : ∀ i,level i (base i)=0)
    (down : ∀ i x,x≠base i → level i (parent i x) < level i x)
    (step : ∀ i x,x≠base i → (T i).Adj x (parent i x))
    (orient : ∀ i x y,(T i).Adj x y →
      (x≠base i ∧ parent i x=y) ∨ (y≠base i ∧ parent i y=x))
    (d : ℕ) (deg : ∀ i x,(T i).degree x ≤ d) :
    ∃ Q : SimpleGraph (Σ i,W i),Q.IsTree ∧ ComponentForest.graph T ≤ Q ∧ ∀ x,Q.degree x ≤ d+2 := by
  classical
  let e := Fintype.equivFin I
  let key (x : Σ i,W i) := e x.1
  let rep (j) : Σ i,W i := ⟨e.symm j,base (e.symm j)⟩
  let p (x : Σ i,W i) : Σ i,W i := ⟨x.1,parent x.1 x.2⟩
  let z : Fin (Fintype.card I) := ⟨0,Fintype.card_pos⟩
  have sec (j) : key (rep j)=j := e.apply_symm_apply _
  have repkey (i) (a : W i) : rep (key ⟨i,a⟩)=⟨i,base i⟩ :=
    congrArg (fun j => (⟨j,base j⟩ : Σ i,W i)) (e.symm_apply_apply i)
  have nr (i) (a : W i) : (⟨i,a⟩ : Σ i,W i)≠rep (key ⟨i,a⟩) ↔ a≠base i := by
    rw [repkey]
    exact sigma_mk_injective.eq_iff.not
  let R := ComponentForest.graph T
  let Q := tree key rep p z
  refine ⟨Q,isTree key rep p z sec rfl (fun x => level x.1 x.2) (fun j => zeroDepth _)
    (fun _ _ => rfl) (fun ⟨i,a⟩ h => down i a ((nr i a).mp h)),?_,?_⟩
  · apply extendsForest key rep p z sec R
    rintro x y ⟨i,a,b,rfl,rfl,adj⟩
    rcases orient i a b adj with ⟨n,h⟩|⟨n,h⟩
    · exact Or.inl ⟨(nr ..).mpr n,congrArg (Sigma.mk i) h⟩
    · exact Or.inr ⟨(nr ..).mpr n,congrArg (Sigma.mk i) h⟩
  · apply neighbors key rep p z sec R rfl
    · rintro ⟨i,a⟩ h
      exact ComponentForest.edge T i (step i a ((nr i a).mp h))
    · rintro ⟨i,a⟩
      exact (ComponentForest.degree T i a).trans_le (deg i a)
end ConnectTreeComponents
