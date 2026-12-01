import contributions.Erdos559.TwentyZones

namespace TwentyZoneRows
open Finset TwentyZones CycleAnchorMap
variable {W V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row (H : SimpleGraph W) (Z : Key → Finset V) (φ : W → Fin 10) (prev : W → Option W)
    (C : W → Finset V) (s f : W → V) (D : Finset W) (v : W) (b : Bool) (w : ℝ)
    (external : ∀ y∈C v,prev v=none → G.Adj (s v) y)
    (extSize : prev v=none → w≤(Z (b,φ v)∩C v).card)
    (cross : ∀ (a j : Key),a≠j → ∀ x∈Z a,w≤((Z j).filter (G.Adj x)).card)
    (parent : ∀ u,prev v=some u → f u∈allowed Z φ prev C u ∧ φ u≠φ v)
    (previous : ∀ u∈D,H.Adj u v → prev v=some u) :
    let P := candidates G Z φ prev C f b v
    P⊆side Z b ∧ w≤P.card ∧ ∀ y∈P,G.Adj (anchor prev s f v) y ∧ y∈allowed Z φ prev C v ∧
      ∀ u∈D,H.Adj u v → G.Adj (f u) y := by
  have which : Z (b,φ v)⊆Z (false,φ v)∪Z (true,φ v) := by cases b <;> first | exact subset_union_left | exact subset_union_right
  cases h : prev v with
  | none =>
    simp only [candidates,h,allowed,if_true,anchor]
    refine ⟨(inter_subset_left ..).trans (inSide ..),extSize h,?_⟩
    intro y hy
    obtain ⟨zone,cand⟩ := mem_inter.mp hy
    exact ⟨external y cand h,mem_inter.mpr ⟨which zone,cand⟩,fun u hu edge => by
      have impossible := previous u hu edge; rw [h] at impossible; contradiction⟩
  | some u =>
    obtain ⟨mem,diff⟩ := parent u h
    obtain ⟨col,hcol⟩ := zone_of_mem mem
    simp only [candidates,h,allowed,Option.some_ne_none,if_false,anchor]
    refine ⟨(filter_subset ..).trans (inSide ..),cross (col,φ u) (b,φ v) (fun eq => diff (congrArg Prod.snd eq)) _ hcol,?_⟩
    intro y hy
    obtain ⟨zone,adj⟩ := mem_filter.mp hy
    refine ⟨adj,which zone,?_⟩
    intro u' hu' edge
    have eq := Option.some.inj (h.symm.trans (previous u' hu' edge))
    rwa [←eq]
end TwentyZoneRows
