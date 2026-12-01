import Mathlib
namespace ExteriorAnchors
open Finset SimpleGraph
variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] (G : SimpleGraph V) [DecidableRel G.Adj]
open scoped Classical
/-- Reserve a distinct unused vertex for each tail vertex without a core
neighbor. Repeated real anchors have multiplicity at most the original degree. -/
theorem assign (core : Finset V) (Z : Finset U) (a : core ↪ U) (inside : ∀ x,a x∈Z)
    (room : Fintype.card V ≤ Z.card) (d : ℕ) (dp : 0 < d) (deg : ∀ v,G.degree v ≤ d)
    (unique : ∀ x : {x // x∉core},∀ u v : core,G.Adj x.val u.val → G.Adj x.val v.val → u=v) :
    ∃ ext : {x // x∉core} → U,(∀ x,ext x∈Z) ∧
      (∀ x (v : core),G.Adj x.val v.val → ext x=a v) ∧
      ∀ y,(univ.filter (fun x => ext x=y)).card ≤ d := by
  classical
  let T := {x // x∉core}
  let S := univ.map a
  have sub : S ⊆ Z := by intro y hy; obtain ⟨x,_,rfl⟩ := mem_map.mp hy; exact inside x
  have size : Fintype.card T ≤ (Z\S).card := by
    change Fintype.card {x // ¬x∈core} ≤ _
    rw [Fintype.card_subtype_compl,card_sdiff_of_subset sub]
    simp only [S,card_map,card_univ]
    exact Nat.sub_le_sub_right room _
  obtain ⟨fresh,space⟩ := Function.Embedding.exists_of_card_le_finset size
  let real (x : T) := ∃ v : core,G.Adj x.val v.val
  let ext (x : T) := if h : real x then a h.choose else fresh x
  have ok (x : T) : ext x∈Z := by
    dsimp only [ext]; split
    · exact inside _
    · exact (mem_sdiff.mp (space ⟨x,rfl⟩)).1
  have hit (x : T) (v : core) (adj : G.Adj x.val v.val) : ext x=a v := by
    have h : real x := ⟨v,adj⟩
    exact (dif_pos h).trans (congrArg a (unique x _ _ h.choose_spec adj))
  refine ⟨ext,ok,hit,?_⟩
  intro y
  let R := univ.filter (fun x : T => ext x=y)
  by_cases used : y∈S
  · obtain ⟨u,_,rfl⟩ := mem_map.mp used
    have proj : R.map (Function.Embedding.subtype (fun x => x∉core)) ⊆ G.neighborFinset u.val := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      have eq := (mem_filter.mp hx).2
      by_cases h : real x
      · have same : h.choose=u := a.injective ((hit x _ h.choose_spec).symm.trans eq)
        exact (G.mem_neighborFinset ..).mpr (same ▸ h.choose_spec.symm)
      · have free := (mem_sdiff.mp (space ⟨x,rfl⟩)).2
        have eq' : fresh x=a u := by simpa only [ext,dif_neg h] using eq
        exact (free (eq' ▸ mem_map.mpr ⟨u,mem_univ _,rfl⟩)).elim
    have lim := (card_le_card proj).trans (deg u.val)
    simpa only [card_map] using lim
  · have sparse : R.card ≤ 1 := card_le_one.mpr (by
      intro u hu v hv
      have freeEq (x : T) (hx : x∈R) : fresh x=y := by
        have eq := (mem_filter.mp hx).2
        by_cases h : real x
        · exact (used (eq ▸ (hit x _ h.choose_spec) ▸ mem_map.mpr ⟨_,mem_univ _,rfl⟩)).elim
        · simpa only [ext,dif_neg h] using eq
      exact fresh.injective ((freeEq u hu).trans (freeEq v hv).symm))
    exact sparse.trans dp
end ExteriorAnchors
