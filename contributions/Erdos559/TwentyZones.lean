import contributions.Erdos559.CycleCandidateZones
import contributions.Erdos559.CycleZoneColors
import contributions.Erdos559.SparseRegularCells

namespace TwentyZones
open Finset SparseRamseySlicing CycleAnchorMap
variable {W V : Type*} [DecidableEq V]
abbrev Key := Bool × Fin 10
def side (Z : Key → Finset V) (b : Bool) := univ.biUnion (fun j => Z (b,j))
theorem inSide (Z : Key → Finset V) (b : Bool) (j : Fin 10) : Z (b,j)⊆side Z b :=
  fun _ hx => mem_biUnion.mpr ⟨j,mem_univ _,hx⟩

theorem separated (Z : Key → Finset V) (dis : Pairwise (fun i j => Disjoint (Z i) (Z j))) :
    Disjoint (side Z false) (side Z true) := by
  apply disjoint_left.mpr
  intro x hl hr
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hr
  exact disjoint_left.mp (dis (show (false,i)≠(true,j) by simp)) hi hj

def allowed (Z : Key → Finset V) (φ : W → Fin 10) (prev : W → Option W) (C : W → Finset V) (v : W) :=
  if prev v=none then (Z (false,φ v)∪Z (true,φ v))∩C v else Z (false,φ v)∪Z (true,φ v)

theorem zone_of_mem {Z : Key → Finset V} {φ : W → Fin 10} {prev : W → Option W}
    {C : W → Finset V} {v : W} {x : V} (hx : x∈allowed Z φ prev C v) :
    ∃ b : Bool,x∈Z (b,φ v) := by
  have mem : x∈Z (false,φ v)∪Z (true,φ v) := by
    unfold allowed at hx
    split at hx
    · exact (mem_inter.mp hx).1
    · exact hx
  exact (mem_union.mp mem).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

def candidates (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Key → Finset V) (φ : W → Fin 10)
    (prev : W → Option W) (C : W → Finset V) (f : W → V) (b : Bool) (v : W) :=
  match prev v with
  | none => Z (b,φ v)∩C v
  | some u => (Z (b,φ v)).filter (G.Adj (f u))

/-- The two alternatives for inherited regularity: an external candidate set,
or an internal anchor in a third zone. -/
def admissible (G : SimpleGraph V) (Z : Key → Finset V) (prev : W → Option W) (C : W → Finset V)
    (i j : Key) (Y : Finset V) := Y⊆Z i ∧
      ((∃ v,prev v=none ∧ Y⊆C v) ∨
       ∃ a : Key,a≠i ∧ a≠j ∧ ∃ x∈Z a,∀ y∈Y,G.Adj x y)

theorem valid (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Key → Finset V) (φ : W → Fin 10) (prev : W → Option W) (C : W → Finset V)
    (f : W → V) (v w : W) (b e : Bool) (Y : Finset V)
    (sub : Y⊆candidates G Z φ prev C f b v)
    (third : ∀ u,prev v=some u → φ u≠φ v ∧ φ u≠φ w ∧ f u∈allowed Z φ prev C u) :
    admissible G Z prev C (b,φ v) (e,φ w) Y := by
  cases h : prev v with
  | none =>
    simp only [candidates,h] at sub
    exact ⟨sub.trans (inter_subset_left ..),Or.inl ⟨v,h,sub.trans (inter_subset_right ..)⟩⟩
  | some u =>
    simp only [candidates,h] at sub
    obtain ⟨vDiff,wDiff,mem⟩ := third u h
    obtain ⟨z,hz⟩ := zone_of_mem mem
    exact ⟨sub.trans (filter_subset ..),Or.inr ⟨(z,φ u),fun eq => vDiff (congrArg Prod.snd eq),
      fun eq => wDiff (congrArg Prod.snd eq),f u,hz,fun y hy => (mem_filter.mp (sub hy)).2⟩⟩

end TwentyZones
