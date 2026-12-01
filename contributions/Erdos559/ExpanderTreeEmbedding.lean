import contributions.Erdos559.ExpanderTreeLeaf

/-! Friedman–Pippenger tree embedding, with one spare vertex in the
expansion cutoff to streamline the finite induction. -/
namespace ExpanderTreeEmbedding
open Finset JointExpander ExpanderTreeExtension ExpanderTreeStep ExpanderTreeLeaf
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem place (U : Finset V) (s d : ℕ) (non : U.Nonempty) (xp : Expands G U s (d+1))
    (n : ℕ) : ∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    Fintype.card W=n → T.IsTree → (∀ a,T.degree a≤d) → 2*(n-1)+1 ≤ s →
    Nonempty (Placement G T U s d) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W fw dw T dt card tree maxDegree room
    classical
    rcases subsingleton_or_nontrivial W with h|h
    · let := h
      obtain ⟨root,ru⟩ := non
      let f : W ↪ V := ⟨fun _ => root,fun _ _ _ => Subsingleton.elim ..⟩
      refine ⟨⟨f,fun _ => ru,?_,fun _ => d,fun _ _ => le_rfl,fun _ _ => rfl,fun _ => Nat.le_add_right ..,?_⟩⟩
      · intro a b adj
        exact (adj.ne (Subsingleton.elim ..)).elim
      · have ex : Nonempty W := tree.connected.nonempty
        have eq : univ.map f={root} := by
          ext x
          constructor
          · intro hx; obtain ⟨w,_,rfl⟩ := mem_map.mp hx; exact mem_singleton_self _
          · intro hx; exact mem_map.mpr ⟨Classical.choice ex,mem_univ _,(mem_singleton.mp hx).symm⟩
        rw [eq]
        exact empty_start G U s d root xp
    · let := h
      obtain ⟨v,deg⟩ := tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨p,adj,uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp deg
      let A := ({v}ᶜ : Set W)
      let T' := T.induce A
      have base : T'.IsTree := ⟨tree.connected.induce_compl_singleton_of_degree_eq_one deg,tree.isAcyclic.induce A⟩
      have count : Fintype.card A=n-1 := by rw [show Fintype.card A=Fintype.card (↑({v}ᶜ:Set W)) from rfl,Fintype.card_compl_set,card]; simp
      have smaller : n-1<n := by have hn := Fintype.one_lt_card (α:=W); omega
      have max' (w : A) : T'.degree w≤d := by
        rw [show T'.degree w=((T.neighborFinset w.val).erase v).card from degree_remove T v w]
        exact (card_le_card (erase_subset ..)).trans ((SimpleGraph.card_neighborFinset_eq_degree ..).le.trans (maxDegree w.val))
      obtain ⟨P⟩ := ih _ smaller A T' count base max' (by omega)
      exact attach G T U s d xp v p adj uniq (maxDegree p) (by omega) P

theorem embed (U : Finset V) (s d : ℕ) (non : U.Nonempty) (xp : Expands G U s (d+1))
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (tree : T.IsTree) (maxDegree : ∀ a,T.degree a≤d) (room : 2*(Fintype.card W-1)+1 ≤ s) :
    ∃ f : W ↪ V,(∀ a,f a∈U) ∧ ∀ a b,T.Adj a b → G.Adj (f a) (f b) := by
  obtain ⟨P⟩ := place G U s d non xp _ W T rfl tree maxDegree room
  exact ⟨P.f,P.inside,fun _ _ => P.edges⟩

#print axioms embed
end ExpanderTreeEmbedding
