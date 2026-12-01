import contributions.Erdos559.SteinerRegularCore

namespace CubeFiberRamsey
open Finset SteinerHeavyClique
variable {V I : Type*} [LinearOrder V] [DecidableEq I] (red blue : SimpleGraph V) [DecidableRel blue.Adj]

theorem pick (A : Finset V) (t : ℕ) (cap : (t+t).choose t≤A.card)
    (cover : ∀ x∈A,∀ y∈A,x≠y → red.Adj x y ∨ blue.Adj x y) :
    ∃ S⊆A,S.card=t ∧ (blue.IsClique (S:Set V) ∨ red.IsClique (S:Set V)) := by
  rcases binary t t A (fun x y => decide (blue.Adj x y)) cap with win|win
  · obtain ⟨S,sub,size,m⟩ := win
    refine ⟨S,sub,size,Or.inl ?_⟩
    intro x hx y hy ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact of_decide_eq_true (m x hx y hy lt)
    · exact (of_decide_eq_true (m y hy x hx gt)).symm
  · obtain ⟨S,sub,size,m⟩ := win
    refine ⟨S,sub,size,Or.inr ?_⟩
    intro x hx y hy ne
    apply (cover _ (sub hx) _ (sub hy) ne).resolve_right
    intro e
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [e] using m x hx y hy lt
    · simpa [e.symm] using m y hy x hx gt

theorem majority (U : Finset I) (A : I → Finset V) (t : ℕ)
    (sizes : ∀ i∈U,(t+t).choose t≤(A i).card)
    (cover : ∀ i∈U,∀ x∈A i,∀ y∈A i,x≠y → red.Adj x y ∨ blue.Adj x y) :
    ∃ B⊆U,U.card≤2*B.card ∧ ∃ L : I → Finset V, (∀ i∈B,L i⊆A i ∧ (L i).card=t) ∧
      ((∀ i∈B,blue.IsClique (L i:Set V)) ∨ (∀ i∈B,red.IsClique (L i:Set V))) := by
  classical
  have witnesses (i) : ∃ S, i∈U → S⊆A i ∧ S.card=t ∧ (blue.IsClique (S:Set V) ∨ red.IsClique (S:Set V)) := by
    by_cases h : i∈U
    · obtain ⟨S,sub,sz,win⟩ := pick red blue (A i) t (sizes i h) (cover i h)
      exact ⟨S,fun _ => ⟨sub,sz,win⟩⟩
    · exact ⟨∅,fun hu => (h hu).elim⟩
  choose L spec using witnesses
  let B := U.filter (fun i => blue.IsClique (L i:Set V))
  have sub : B⊆U := filter_subset ..
  by_cases big : U.card≤2*B.card
  · exact ⟨B,sub,big,L,fun i hi => ⟨(spec i (sub hi)).1,(spec i (sub hi)).2.1⟩,
      Or.inl (fun i hi => (mem_filter.mp hi).2)⟩
  · have eq := card_sdiff_of_subset sub
    refine ⟨U\B,sdiff_subset,by omega,L,?_,Or.inr ?_⟩
    · intro i hi; have h := spec i (mem_sdiff.mp hi).1; exact ⟨h.1,h.2.1⟩
    · intro i hi; obtain ⟨hu,hb⟩ := mem_sdiff.mp hi
      exact (spec i hu).2.2.resolve_left (fun h => hb (mem_filter.mpr ⟨hu,h⟩))

#print axioms majority
end CubeFiberRamsey
