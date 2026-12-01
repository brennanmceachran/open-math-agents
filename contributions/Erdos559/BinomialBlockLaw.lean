import contributions.Erdos559.BinomialProjection

namespace BinomialBlockLaw
open Finset SteinerMarginals SteinerSampling BinomialProjection
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem congr_law {S : Finset I} {T : Finset J} {f g : Finset I → Finset J} {p q : ℝ}
    (L : Law S p T q f) (eq : ∀ X⊆S,f X=g X) : Law S p T q g := by
  refine ⟨fun X xs => eq X xs ▸ L.maps X xs,?_⟩
  intro Y ys
  rw [←L.mass Y ys]
  congr 1
  apply filter_congr
  intro X hx
  rw [eq X (mem_powerset.mp hx)]

theorem some (S : Finset I) (T : Finset J) (pool : J → Finset I) (m : ℕ)
    (inside : ∀ j∈T,pool j⊆S) (dis : (T:Set J).PairwiseDisjoint pool)
    (size : ∀ j∈T,(pool j).card=m) (p : ℝ) :
    Law S p T (1-(1-p)^m) (active T pool) := by
  let U := T.biUnion pool
  have base : Law U p T (1-(1-p)^m) (active T pool) :=
    ⟨fun _ _ => filter_subset ..,marginal T pool m dis size p⟩
  apply congr_law ((restrict S U (biUnion_subset.mpr inside) p).comp base)
  intro X _
  ext j
  simp only [Function.comp_apply,active,mem_filter]
  apply and_congr_right
  intro hj
  have inc : pool j⊆U := fun _ hx => mem_biUnion.mpr ⟨j,hj,hx⟩
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).1,inc (mem_inter.mp hx).2⟩,(mem_inter.mp hx).2⟩⟩

def complete (T : Finset J) (pool : J → Finset I) (X : Finset I) := T.filter (fun j => pool j⊆X)

theorem all (S : Finset I) (T : Finset J) (pool : J → Finset I) (m : ℕ)
    (inside : ∀ j∈T,pool j⊆S) (dis : (T:Set J).PairwiseDisjoint pool)
    (size : ∀ j∈T,(pool j).card=m) (p : ℝ) : Law S p T (p^m) (complete T pool) := by
  have base := ((complement S p).comp (some S T pool m inside dis size (1-p))).comp
    (complement T (1-(1-(1-p))^m))
  simp only [sub_sub_cancel] at base
  apply congr_law base
  intro X xs
  ext j
  simp only [Function.comp_apply,active,complete,mem_sdiff,mem_filter]
  by_cases hj : j∈T
  · simp only [hj,true_and]
    constructor
    · intro none x hx
      by_contra bad
      exact none ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨inside j hj hx,bad⟩,hx⟩⟩
    · intro sub
      rintro ⟨x,hx⟩
      exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (sub (mem_inter.mp hx).2)
  · simp [hj]

#print axioms all
#print axioms some
end BinomialBlockLaw
