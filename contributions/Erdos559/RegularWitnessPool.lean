import contributions.Erdos559.RegularNeighborhoodSampling
import contributions.Erdos559.InheritanceRectangle
namespace RegularWitnessPool
open Finset InheritanceWitnessLaw InheritanceStars FlexibleSampling RegularNeighborhoodSampling SparseRamseySlicing
open scoped Classical
variable {N : ℕ}
def encode (two : Bool) (z : Finset (Fin N) × Finset (Fin N)) : Lists N :=
  fun b => if b then (if two then z.2 else ∅) else z.1
def zones (A B : Finset (Fin N)) (b : Bool) := if b then B else A
def sizes (two : Bool) (q : ℕ) (b : Bool) := if b && !two then 0 else q
noncomputable def pool (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) (two : Bool) (q : ℕ) (p θ : ℝ) :=
  (poor G A B two q p θ (G.edgeDensity A B)).image (encode two)
theorem valid (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) (two : Bool) (q : ℕ) (p θ : ℝ)
    (L) (hl : L∈pool G A B two q p θ) (b) : L b⊆zones A B b ∧ (L b).card=sizes two q b := by
  obtain ⟨⟨Y,Z⟩,hz,rfl⟩ := mem_image.mp hl
  obtain ⟨hy,hz'⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨ya,yc⟩ := mem_powersetCard.mp hy
  cases b
  · simpa [encode,zones,sizes] using And.intro ya yc
  · cases two
    · simp [encode,zones,sizes]
    · obtain ⟨zb,zc⟩ := mem_powersetCard.mp hz'
      simpa [encode,zones,sizes] using And.intro zb zc
theorem card (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) (two : Bool) (q : ℕ) (p θ : ℝ) :
    (pool G A B two q p θ).card≤(poor G A B two q p θ (G.edgeDensity A B)).card := card_image_le
end RegularWitnessPool
