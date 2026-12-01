import contributions.Erdos559.LayerTimeline
namespace LayerBirth
open Finset LayerTimeline
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {ell : ℕ} {core D : Finset V}
    (A : Timeline G ell core D)
theorem mono {i j : ℕ} (ij : i ≤ j) (jt : j ≤ A.count) : A.seen i ⊆ A.seen j := by
  induction j,ij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j ij ih =>
    rw [A.advance j (by omega)]
    exact (ih (by omega)).trans subset_union_left

theorem before {i j : ℕ} (ij : i < j) (jt : j ≤ A.count) : A.part i ⊆ A.seen j := by
  apply (show A.part i ⊆ A.seen (i+1) by rw [A.advance i (by omega)]; exact subset_union_right).trans
  exact mono A (by omega) jt

theorem disjoint {i j : ℕ} (ij : i < j) (jt : j < A.count) : Disjoint (A.part i) (A.part j) :=
  (A.separate j jt).mono_left (before A ij jt.le)

theorem born {i j : ℕ} (it : i < A.count) (jt : j < A.count) {x : V}
    (hi : x∈A.part i) (hj : x∈A.part j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (disjoint_left.mp (disjoint A h jt) hi hj).elim
  · exact h
  · exact (disjoint_left.mp (disjoint A h it) hj hi).elim

theorem covered (v : V) {j : ℕ} (jt : j ≤ A.count) (hv : v∈A.seen j) (out : v∉core) :
    ∃ i,i < j ∧ v∈A.part i := by
  induction j with
  | zero => exact (out (A.initial ▸ hv)).elim
  | succ j ih =>
    rw [A.advance j (by omega)] at hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨i,ij,mem⟩ := ih (by omega) h
      exact ⟨i,by omega,mem⟩
    · exact ⟨j,by omega,h⟩
end LayerBirth
