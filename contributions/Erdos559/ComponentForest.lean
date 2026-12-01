import contributions.Erdos559.ForestRootChain
namespace ComponentForest
open SimpleGraph Finset
variable {I : Type*} {W : I → Type*} (T : ∀ i,SimpleGraph (W i))
def graph : SimpleGraph (Σ i,W i) where
  Adj x y := ∃ i a b,x=⟨i,a⟩ ∧ y=⟨i,b⟩ ∧ (T i).Adj a b
  symm := ⟨by rintro x y ⟨i,a,b,h,k,e⟩; exact ⟨i,b,a,k,h,e.symm⟩⟩
  loopless := ⟨by rintro x ⟨i,a,b,rfl,h,e⟩; exact e.ne (sigma_mk_injective h)⟩
noncomputable instance : DecidableRel (graph T).Adj := Classical.decRel _
theorem edge (i : I) {a b : W i} (h : (T i).Adj a b) :
    (graph T).Adj ⟨i,a⟩ ⟨i,b⟩ := ⟨i,a,b,rfl,rfl,h⟩
theorem degree [Fintype I] [∀ i,Fintype (W i)] [∀ i,DecidableRel (T i).Adj]
    (i : I) (a : W i) : (graph T).degree ⟨i,a⟩=(T i).degree a := by
  classical
  let tag : W i ↪ (Σ j,W j) := ⟨Sigma.mk i,sigma_mk_injective⟩
  have eq : (graph T).neighborFinset ⟨i,a⟩=((T i).neighborFinset a).map tag := by
    ext y
    rw [mem_neighborFinset,mem_map]
    constructor
    · rintro ⟨j,u,v,h,rfl,adj⟩
      cases h
      exact ⟨_,((T i).mem_neighborFinset ..).mpr adj,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact edge T i (((T i).mem_neighborFinset ..).mp hv)
  simpa only [card_map,card_neighborFinset_eq_degree] using congrArg Finset.card eq
end ComponentForest
