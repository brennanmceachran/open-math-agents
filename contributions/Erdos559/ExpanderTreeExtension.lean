import contributions.Erdos559.JointExpander

/-! The tight-set extension argument for the Friedman–Pippenger embedding
theorem. The residual demand at a vertex counts the children it may still need. -/
namespace ExpanderTreeExtension
open Finset JointExpander
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Feasible (U used : Finset V) (r : V → ℕ) (s : ℕ) :=
  ∀ (X : Finset V), X ⊆ U → (X.card ≤ s) → (∑ v∈X,r v) ≤ (neighbors G (U\used) X).card

theorem neighbor_union (U A B : Finset V) :
    neighbors G U (A∪B) = neighbors G U A ∪ neighbors G U B := by
  ext x
  simp only [neighbors, mem_filter,mem_union]
  grind

theorem submodular (U A B : Finset V) :
    (neighbors G U (A∪B)).card + (neighbors G U (A∩B)).card ≤
    (neighbors G U A).card + (neighbors G U B).card := by
  have sub : neighbors G U (A∩B) ⊆ neighbors G U A ∩ neighbors G U B := by
    intro v hv
    obtain ⟨vu,x,hi,e⟩ := mem_filter.mp hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨vu,x,ha,e⟩,mem_filter.mpr ⟨vu,x,hb,e⟩⟩
  rw [neighbor_union,←card_union_add_card_inter (neighbors G U A) (neighbors G U B)]
  exact Nat.add_le_add_left (card_le_card sub) _

theorem tight_small (U used X : Finset V) (s d : ℕ) (r : V → ℕ)
    (expand : Expands G U s (d+1)) (cap : ∀ x∈U,r x≤d)
    (xu : X⊆U) (xs : X.card ≤ s)
    (tight : (neighbors G (U\used) X).card=∑ x∈X,r x) : X.card≤used.card := by
  have cover : neighbors G U X ⊆ neighbors G (U\used) X ∪ used := by
    intro v hv
    obtain ⟨vu,x,hx,e⟩ := mem_filter.mp hv
    by_cases h : v∈used
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vu,h⟩,x,hx,e⟩)
  have h := (card_le_card cover).trans (card_union_le ..)
  have demand : (∑ x∈X,r x)≤X.card*d := by
    simpa using sum_le_sum (s:=X) (fun x hx => cap x (xu hx))
  have big := expand X xu xs
  nlinarith only [h,tight,demand,big]

/-- A single vertex is simultaneously outside the available neighborhoods of
all tight sets omitting the parent. -/
theorem choose_child (U used : Finset V) (s d : ℕ) (r : V → ℕ) (parent : V)
    (expand : Expands G U s (d+1)) (cap : ∀ x∈U,r x≤d)
    (room : 2*used.card+1 ≤ s) (feas : Feasible G U used r s)
    (pin : parent∈U) (need : 0<r parent) :
    ∃ y∈U\used, G.Adj parent y ∧ ∀ X⊆U, X.card ≤ s → parent∉X →
      (neighbors G (U\used) X).card=∑ x∈X,r x → y∉neighbors G (U\used) X := by
  classical
  let A := U\used
  let Q := U.powerset.filter (fun X => X.card ≤ s ∧ parent∉X ∧
    (neighbors G A X).card=∑ x∈X,r x)
  have empty : ∅∈Q := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _),by simp,by simp,by simp [neighbors]⟩
  obtain ⟨B,hb,maxB⟩ := Q.exists_max_image card ⟨_,empty⟩
  obtain ⟨bu,bs,pb,tb⟩ := mem_filter.mp hb
  have subB := mem_powerset.mp bu
  have small := tight_small G U used B s d r expand cap subB bs tb
  have contains (X : Finset V) (hx : X∈Q) : X⊆B := by
    obtain ⟨xp,xs,px,tx⟩ := mem_filter.mp hx
    have xu := mem_powerset.mp xp
    have xsmall := tight_small G U used X s d r expand cap xu xs tx
    have cb := card_union_le B X
    have size : (B∪X).card ≤ s := by omega
    have su := union_subset subB xu
    have f1 := feas (B∪X) su size
    have f2 := feas (B∩X) ((inter_subset_left ..).trans subB) ((card_le_card (inter_subset_left ..)).trans bs)
    have subm := submodular G A B X
    have sums := sum_union_inter (s₁:=B) (s₂:=X) (f:=r)
    have t : (neighbors G A (B∪X)).card=∑ x∈B∪X,r x := by
      change _ ≤ (neighbors G A _).card at f1 f2
      omega
    have both : B∪X∈Q := mem_filter.mpr ⟨mem_powerset.mpr su,size,by simpa using And.intro pb px,t⟩
    have eq := eq_of_subset_of_card_le (subset_union_left (s₂:=X) : B⊆B∪X) (maxB _ both)
    rw [eq]; exact subset_union_right
  have sz : (insert parent B).card ≤ s := by have := card_insert_le parent B; omega
  have full := feas (insert parent B) (insert_subset pin subB) sz
  have miss : ¬ neighbors G A (insert parent B) ⊆ neighbors G A B := by
    intro h
    change _ ≤ (neighbors G A _).card at full
    rw [sum_insert pb] at full
    have := card_le_card h
    omega
  obtain ⟨y,hy,yn⟩ := not_subset.mp miss
  obtain ⟨ya,x,hx,e⟩ := mem_filter.mp hy
  have adj : G.Adj parent y := by
    rcases mem_insert.mp hx with rfl|xb
    · exact e
    · exact (yn (mem_filter.mpr ⟨ya,x,xb,e⟩)).elim
  refine ⟨y,ya,adj,?_⟩
  intro X xu xs px tx near
  have sub := contains X (mem_filter.mpr ⟨mem_powerset.mpr xu,xs,px,tx⟩)
  obtain ⟨_,w,win,edge⟩ := mem_filter.mp near
  exact yn (mem_filter.mpr ⟨ya,w,sub win,edge⟩)

#print axioms choose_child
end ExpanderTreeExtension
