import contributions.Erdos559.InducedCyclePeeling
namespace LayerTimeline
open Finset CycleBatchLift InducedCyclePeeling
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)
structure Timeline (ell : ℕ) (core D : Finset V) where
  count : ℕ
  seen : ℕ → Finset V
  part : ℕ → Finset V
  initial : seen 0=core
  final : seen count=D
  subset : ∀ i,i ≤ count → seen i ⊆ D
  separate : ∀ i,i < count → Disjoint (seen i) (part i)
  advance : ∀ i,i < count → seen (i+1)=seen i∪part i
  cycle : ∀ i,i < count → ∃ l,ell ≤ l ∧ ∃ B : Batch G (part i) l,∀ j,G.Adj (B.label j) (B.label (next j))
  unique : ∀ i,i < count → ∀ x∈part i,∀ u∈seen i,∀ v∈seen i,G.Adj x u → G.Adj x v → u=v

theorem schedule {ell : ℕ} {core D : Finset V} (L : Layers G ell core D) :
    Nonempty (Timeline G ell core D) := by
  induction L with
  | start => exact ⟨⟨0,fun _ => core,fun _ => ∅,rfl,rfl,fun _ _ => Subset.rfl,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | @add D S prev dis l long B edges unique ih =>
    obtain ⟨A⟩ := ih
    let seen (i) := if i ≤ A.count then A.seen i else D∪S
    let part (i) := if i < A.count then A.part i else S
    refine ⟨⟨A.count+1,seen,part,by simpa [seen] using A.initial,by simp [seen],?_,?_,?_,?_,?_⟩⟩
    · intro i _
      by_cases h : i ≤ A.count
      · simpa only [seen,if_pos h] using (A.subset i h).trans (subset_union_left (s₁:=D) (s₂:=S))
      · simp [seen,h]
    · intro i lim
      by_cases h : i < A.count
      · simpa [seen,part,h,h.le] using A.separate i h
      · obtain rfl : i=A.count := by omega
        simpa [seen,part,A.final] using dis
    · intro i lim
      by_cases h : i < A.count
      · simpa [seen,part,h,h.le,show i+1 ≤ A.count by omega] using A.advance i h
      · obtain rfl : i=A.count := by omega
        simp [seen,part,A.final]
    · intro i lim
      by_cases h : i < A.count
      · rw [show part i=A.part i by simp [part,h]]
        exact A.cycle i h
      · rw [show part i=S by simp [part,h]]
        exact ⟨l,long,B,edges⟩
    · intro i lim
      by_cases h : i < A.count
      · simpa [part,seen,h,h.le] using A.unique i h
      · obtain rfl : i=A.count := by omega
        simpa [part,seen,A.final] using unique
end LayerTimeline
