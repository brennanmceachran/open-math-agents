import contributions.Erdos559.BinomialProjection

namespace InheritanceExposure
open Finset BinomialProjection SteinerSampling
variable {I : Type*} [DecidableEq I]

/-- Exposing the internal host atom on A leaves the full binomial cost
for any fixed certificate B of external neighborhood edges. -/
theorem fixed (S A B Y : Finset I) (inside : A∪B⊆S) (dis : Disjoint A B) (ys : Y⊆A) (p : ℝ) :
    (∑ X∈S.powerset.filter (fun X => X∩A=Y ∧ B⊆X),wt S X p)=wt A Y p*p^B.card := by
  classical
  have eqv : S.powerset.filter (fun X => X∩A=Y ∧ B⊆X)=
      S.powerset.filter (fun X => X∩(A∪B)=Y∪B) := by
    ext X
    simp only [mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨eq,sub⟩
      rw [inter_union_distrib_left,eq,inter_eq_right.mpr sub]
    · intro eq
      constructor
      · ext x
        constructor
        · intro h
          obtain ⟨hx,ha⟩ := mem_inter.mp h
          have h' : x∈Y∪B := eq ▸ mem_inter.mpr ⟨hx,mem_union_left _ ha⟩
          exact (mem_union.mp h').resolve_right (disjoint_left.mp dis ha)
        · intro hy
          have h' : x∈X∩(A∪B) := eq.symm ▸ mem_union_left B hy
          exact mem_inter.mpr ⟨(mem_inter.mp h').1,ys hy⟩
      · intro x hx
        have h' : x∈X∩(A∪B) := eq.symm ▸ mem_union_right Y hx
        exact (mem_inter.mp h').1
  have diff : (A∪B)\(Y∪B)=A\Y := by
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · tauto
    · intro h
      exact ⟨Or.inl h.1,fun h' => h'.elim h.2 (disjoint_left.mp dis h.1)⟩
  rw [eqv,(restrict S (A∪B) inside p).mass (Y∪B) (union_subset_union ys Subset.rfl)]
  simp only [wt,card_union_of_disjoint (dis.mono_left ys),diff,pow_add]
  ring
/-- Conditional union bound for all external edge certificates available
after observing the internal atom. The atom's probability is paid only once. -/
theorem certificates (S A Y : Finset I) (ys : Y⊆A) (p : ℝ) (pp : 0≤p) (p1 : p≤1)
    (F : Finset (Finset I)) (m : ℕ)
    (data : ∀ B∈F,A∪B⊆S ∧ Disjoint A B ∧ B.card=m) :
    let event := fun B : Finset I => S.powerset.filter (fun X => X∩A=Y ∧ B⊆X)
    (∑ X∈F.biUnion event,wt S X p)≤F.card*(wt A Y p*p^m) := by
  classical
  apply SteinerSampling.family_union S p pp p1
  intro B hb
  obtain ⟨sub,dis,sz⟩ := data B hb
  exact le_of_eq ((fixed S A B Y sub dis ys p).trans (by rw [sz]))

end InheritanceExposure
