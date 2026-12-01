import contributions.Erdos559.TreeFiberLists

/-! Disjoint sublists for the bounded closing segment of a long cycle.
This is the reservation step in Conlon–Nenadov–Trujić, Lemma 4.2. -/
namespace CycleSeparatedLists
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

theorem reserve (J : Finset I) (N : I → Finset V) (r : ℕ)
    (room : ∀ i∈J,J.card*r≤(N i).card) :
    ∃ L : I → Finset V,(∀ i∈J,L i⊆N i ∧ (L i).card=r) ∧ (J:Set I).PairwiseDisjoint L ∧
      (J.biUnion L).card=J.card*r ∧
      ∀ j,(N j).card≤(N j\J.biUnion L).card+J.card*r := by
  classical
  let M (w : J × Fin r) := N w.1.val
  obtain ⟨f,hf⟩ := TreeFiberLists.local_choice M (by
    intro w
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using room w.1 w.1.property)
  let L (i : I) := if hi : i∈J then (univ : Finset (Fin r)).image (fun j => f (⟨i,hi⟩,j)) else ∅
  have atIndex (i : I) (hi : i∈J) : L i=(univ : Finset (Fin r)).image (fun j => f (⟨i,hi⟩,j)) := by simp [L,hi]
  have sz (i : I) (hi : i∈J) : (L i).card=r := by
    rw [atIndex i hi,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (f.injective h))]
    simp
  have dis : (J:Set I).PairwiseDisjoint L := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    rw [atIndex _ hi] at hx
    rw [atIndex _ hj] at hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,eq⟩ := mem_image.mp hy
    exact ne (congrArg (fun w : J × Fin r => w.1.val) (f.injective eq)).symm
  have total : (J.biUnion L).card=J.card*r := by rw [card_biUnion dis,sum_const_nat sz]
  refine ⟨L,?_,dis,total,?_⟩
  · intro i hi
    refine ⟨?_,sz i hi⟩
    rw [atIndex i hi]
    rintro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hf (⟨i,hi⟩,a)
  · intro j
    rw [←total,←card_sdiff_add_card_inter (N j) (J.biUnion L)]
    exact Nat.add_le_add_left (card_le_card (inter_subset_right ..)) _

#print axioms reserve
end CycleSeparatedLists
