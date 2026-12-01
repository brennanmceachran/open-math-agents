import contributions.Erdos559.CycleOrderEdges

namespace CycleDecompositionData
open Finset CycleBatchLift
variable {W : Type*} [DecidableEq W] [Fintype W]
/-- A supplied decomposition into induced cycles in one-degenerate order.
The predecessor is global so later stages retain earlier anchor choices. -/
structure Ordered (H : SimpleGraph W) (ell : ℕ) where
  stages : ℕ
  seen : ℕ → Finset W
  part : ℕ → Finset W
  length : ℕ → ℕ
  prev : W → Option W
  start : seen 0=∅
  complete : seen stages=univ
  separate : ∀ i,i<stages → Disjoint (seen i) (part i)
  advance : ∀ i,i<stages → seen (i+1)=seen i∪part i
  cycle : ∀ i,i<stages → Batch H (part i) (length i)
  edges : ∀ i (hi : i<stages),∀ j,H.Adj ((cycle i hi).label j) ((cycle i hi).label (next j))
  sizes : ∀ i,i<stages → 0<length i ∧ ell≤length i
  parents : ∀ i,i<stages → ∀ v∈seen i∪part i,∀ u,prev v=some u → u∈seen i ∧ H.Adj u v
  only_parent : ∀ i,i<stages → ∀ v∈part i,∀ u∈seen i,H.Adj u v → prev v=some u

theorem length_bound {H : SimpleGraph W} {ell : ℕ} (T : Ordered H ell) (i) (hi : i<T.stages) :
    T.length i≤Fintype.card W := by
  simpa using Fintype.card_le_of_injective _ (T.cycle i hi).label.injective

end CycleDecompositionData
