import contributions.Erdos559.CyclePalette

namespace CycleZoneColors
open Finset TreeSquareBound
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The exact class separations needed to invoke inherited regularity along
a target edge. Two previous anchors may share a class with each other. -/
theorem palette (degree : ∀ v,H.degree v≤3) :
    ∃ φ : W → Fin 10,∀ x y,H.Adj x y → φ x≠φ y ∧
      (∀ u,H.Adj u x → u≠y → φ u≠φ x ∧ φ u≠φ y) ∧
      (∀ v,H.Adj v y → v≠x → φ v≠φ x ∧ φ v≠φ y) := by
  obtain ⟨φ,good⟩ := CyclePalette.color H 3 (by decide) degree
  refine ⟨φ,?_⟩
  intro x y xy
  exact ⟨good _ _ (of_adj H xy),
    fun u ux uy => ⟨good _ _ (of_adj H ux),good _ _ (of_two H ux xy uy.symm)⟩,
    fun v vy vx => ⟨good _ _ (of_two H vy xy.symm vx.symm),good _ _ (of_adj H vy)⟩⟩

#print axioms palette
end CycleZoneColors
