import contributions.Erdos559.CommonNeighborLaw
import contributions.Erdos559.BinomialRelativeTail
import contributions.Erdos559.SteinerFrequentHost

namespace CommonNeighborTails
open Finset Real CommonNeighborLaw SteinerBinomialCoupling SteinerSampling BinomialProjection
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem concentration (P : Finset (Finset V)) (B : Finset V) (m : ℕ)
    (dis : (P:Set (Finset V)).PairwiseDisjoint id) (outside : ∀ A∈P,Disjoint A B)
    (size : ∀ A∈P,A.card=m) (p η : ℝ) (p0 : 0≤p) (p1 : p≤1) (ηp : 0<η) (η1 : η≤1) :
    let μ := (1-(1-p^m)^P.card)*B.card
    ∃ E⊆(allEdges V).powerset,(∑ X∈E,wt (allEdges V) X p)≤2*exp (-(η^2*μ)/4) ∧
      ∀ X∈(allEdges V).powerset\E,
        (1-η)*μ<((hits (graph X) P B).card:ℝ) ∧ ((hits (graph X) P B).card:ℝ)<(1+η)*μ := by
  classical
  let q := 1-(1-p^m)^P.card
  let μ := q*B.card
  let S := allEdges V
  let f (X : Finset (Finset V)) := hits (graph X) P B
  have l := law P B m dis outside size p
  have base : 0≤1-p^m := sub_nonneg.mpr (pow_le_one₀ p0 p1)
  have q0 : 0≤q := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ p0 p1)) (by linarith only [pow_nonneg p0 m]))
  have q1 : q≤1 := by dsimp [q]; linarith only [pow_nonneg base P.card]
  obtain ⟨hi,lo⟩ := BinomialRelativeTail.both B q η q0 q1 ηp η1
  let high := B.powerset.filter (fun Y => (1+η)*μ≤Y.card)
  let low := B.powerset.filter (fun Y => (Y.card:ℝ)≤(1-η)*μ)
  let E := S.powerset.filter (fun X => f X∈high∪low)
  refine ⟨E,filter_subset ..,?_,?_⟩
  · have eq := l.event (high∪low) (union_subset (filter_subset ..) (filter_subset ..))
    change (∑ X∈E,wt S X p)≤2*exp (-(η^2*μ)/4)
    change (∑ X∈E,wt S X p)=_ at eq
    rw [eq]
    have both := SteinerFrequentHost.union_bound B high low q q0 q1
    linarith only [both,hi,lo]
  · intro X hx
    obtain ⟨xs,fresh⟩ := mem_sdiff.mp hx
    have inside := mem_powerset.mpr (l.maps X (mem_powerset.mp xs))
    constructor
    · exact lt_of_not_ge (fun bad => fresh (mem_filter.mpr ⟨xs,mem_union_right _ (mem_filter.mpr ⟨inside,bad⟩)⟩))
    · exact lt_of_not_ge (fun bad => fresh (mem_filter.mpr ⟨xs,mem_union_left _ (mem_filter.mpr ⟨inside,bad⟩)⟩))

#print axioms concentration
end CommonNeighborTails
