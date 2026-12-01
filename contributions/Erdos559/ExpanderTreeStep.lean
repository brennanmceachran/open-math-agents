import contributions.Erdos559.ExpanderTreeExtension

namespace ExpanderTreeStep
open Finset JointExpander ExpanderTreeExtension
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem empty_start (U : Finset V) (s d : ℕ) (root : V) (expand : Expands G U s (d+1)) :
    Feasible G U {root} (fun _ => d) s := by
  intro X xu xs
  have h : (neighbors G U X).erase root = neighbors G (U\{root}) X := by
    ext y
    simp [neighbors,and_comm,and_assoc]
  rw [←h]
  have big := expand X xu xs
  rcases X.eq_empty_or_nonempty with rfl|xp
  · simp
  · have pos := card_pos.mpr xp
    simp only [sum_const,nsmul_eq_mul]
    have loss : (neighbors G U X).card≤((neighbors G U X).erase root).card+1 := by
      by_cases mem : root∈neighbors G U X
      · rw [card_erase_of_mem mem]; have := card_pos.mpr ⟨_,mem⟩; omega
      · simp [erase_eq_of_notMem mem]
    nlinarith only [big,loss,pos]

theorem step (U used : Finset V) (s d : ℕ) (r : V → ℕ) (parent : V)
    (expand : Expands G U s (d+1)) (cap : ∀ x∈U,r x≤d)
    (room : 2*used.card+1 ≤ s) (feas : Feasible G U used r s)
    (pin : parent∈U) (need : 0<r parent) :
    ∃ y∈U\used, G.Adj parent y ∧
      Feasible G U (insert y used) (Function.update r parent (r parent-1)) s := by
  classical
  obtain ⟨y,ya,adj,safe⟩ := choose_child G U used s d r parent expand cap room feas pin need
  refine ⟨y,ya,adj,?_⟩
  intro X xu xs
  let A := neighbors G (U\used) X
  let r' := Function.update r parent (r parent-1)
  have n : neighbors G (U\insert y used) X = A.erase y := by
    ext a
    simp [A,neighbors,and_left_comm,and_assoc]
  rw [n]
  change (∑ a∈X,r' a)≤(A.erase y).card
  have old := feas X xu xs
  change _≤A.card at old
  have same (Z : Finset V) (pout : parent∉Z) : ∑ a∈Z,r' a=∑ a∈Z,r a :=
    sum_congr rfl (fun a ha => Function.update_of_ne (show a≠parent from fun e => pout (e ▸ ha)) _ _)
  have cap1 : A.card ≤ (A.erase y).card+1 := by
    by_cases yin : y∈A
    · rw [card_erase_of_mem yin]; have := card_pos.mpr ⟨_,yin⟩; omega
    · simp [erase_eq_of_notMem yin]
  by_cases px : parent∈X
  · have oldsplit := sum_erase_add X r px
    have newsplit := sum_erase_add X r' px
    rw [same (X.erase parent) (by simp)] at newsplit
    have red : r' parent=r parent-1 := Function.update_self ..
    omega
  · rw [same X px]
    by_cases tight : A.card=∑ x∈X,r x
    · rw [erase_eq_of_notMem (safe X xu xs px tight)]
      exact old
    · omega

#print axioms step
end ExpanderTreeStep
