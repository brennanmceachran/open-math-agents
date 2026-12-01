import Mathlib

/-! Selecting distinct representatives in clique fibers for the blue
biclique lift (Kamčev et al., Lemma 3.2). -/
namespace TreeFiberLists
open Finset
variable {W V I : Type*} [Fintype W] [DecidableEq W] [DecidableEq V] [DecidableEq I]

theorem local_choice (L : W → Finset V) (room : ∀ w,Fintype.card W≤(L w).card) :
    ∃ f : W ↪ V,∀ w,f w∈L w := by
  classical
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl|⟨w,hw⟩
    · simp
    · have sub : L w⊆S.biUnion L := fun v h => mem_biUnion.mpr ⟨w,hw,h⟩
      exact (card_le_univ S).trans ((room w).trans (card_le_card sub)))
  exact ⟨⟨f,inj⟩,mem⟩

theorem choose (slot : W → I) (fiber : I → Finset V) (L : W → Finset V)
    (dis : Pairwise (fun i j => Disjoint (fiber i) (fiber j)))
    (inside : ∀ w,L w⊆fiber (slot w))
    (room : ∀ w,Fintype.card {x : W // slot x=slot w}≤(L w).card) :
    ∃ f : W ↪ V,∀ w,f w∈L w := by
  classical
  have choices (i : I) : ∃ f : {w : W // slot w=i} ↪ V, ∀ w,f w∈L w.val := by
    apply local_choice
    intro w
    simpa only [w.property] using room w.val
  choose g hg using choices
  let f (w : W) := g (slot w) ⟨w,rfl⟩
  have mem (w : W) : f w∈L w := hg _ _
  refine ⟨⟨f,?_⟩,mem⟩
  intro a b eq
  by_cases h : slot a=slot b
  · have atSlot (w : W) (i : I) (hi : slot w=i) : f w=g i ⟨w,hi⟩ := by subst i; rfl
    have subeq : g (slot b) ⟨a,h⟩=g (slot b) ⟨b,rfl⟩ := by
      exact (atSlot a _ h).symm.trans (eq.trans (atSlot b _ rfl))
    exact congrArg Subtype.val ((g _).injective subeq)
  · exact (disjoint_left.mp (dis h) (inside a (mem a)) (eq ▸ inside b (mem b))).elim

theorem lift (T : SimpleGraph W) (G : SimpleGraph V) (slot : W → I)
    (fiber : I → Finset V) (L : W → Finset V)
    (dis : Pairwise (fun i j => Disjoint (fiber i) (fiber j)))
    (inside : ∀ w,L w⊆fiber (slot w))
    (room : ∀ w,Fintype.card {x : W // slot x=slot w}≤(L w).card)
    (clique : ∀ i,(fiber i:Set V).Pairwise G.Adj)
    (cross : ∀ a b,T.Adj a b → slot a≠slot b → ∀ u∈L a,∀ v∈L b,G.Adj u v) :
    ∃ f : W ↪ V,(∀ w,f w∈L w) ∧ ∀ a b,T.Adj a b → G.Adj (f a) (f b) := by
  obtain ⟨f,mem⟩ := choose slot fiber L dis inside room
  refine ⟨f,mem,?_⟩
  intro a b edge
  by_cases h : slot a=slot b
  · exact clique _ (inside a (mem a)) (h ▸ inside b (mem b)) (f.injective.ne edge.ne)
  · exact cross a b edge h _ (mem a) _ (mem b)

#print axioms lift
end TreeFiberLists
