import contributions.Erdos559.CyclePrefixMap
import contributions.Erdos559.RandomLongCycles

namespace CycleBatchLift
open Finset CyclePrefixMap LongCycleLists
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

def next {l : ℕ} (i : Fin l) : Fin l := ⟨(i.val+1)%l,Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)⟩

structure Batch (H : SimpleGraph W) (S : Finset W) (l : ℕ) where
  label : Fin l ↪ W
  covers : univ.image label=S
  induced : ∀ i j,H.Adj (label i) (label j) → next i=j ∨ next j=i

theorem lift (H : SimpleGraph W) (G : SimpleGraph V) (S : Finset W) (L : W → Finset V)
    (l : ℕ) (lp : 0<l) (cycle : Batch H S l) (f : Fin l ↪ V)
    (fits : ∀ i,f i∈L (cycle.label i)) (edge : ∀ i,G.Adj (f i) (f (next i))) :
    ∃ g : W → V,Embedded H G L S g := by
  classical
  letI : Nonempty (Fin l) := ⟨⟨0,lp⟩⟩
  let q := Function.invFun cycle.label
  have inv (i : Fin l) : q (cycle.label i)=i := Function.leftInverse_invFun cycle.label.injective i
  have onto (v) (hv : v∈S) : ∃ i,cycle.label i=v := by
    rw [←cycle.covers] at hv
    obtain ⟨i,_,eq⟩ := mem_image.mp hv
    exact ⟨i,eq⟩
  refine ⟨fun v => f (q v),?_,?_,?_⟩
  · intro a ha b hb eq
    obtain ⟨i,rfl⟩ := onto _ ha
    obtain ⟨j,rfl⟩ := onto _ hb
    change f (q (cycle.label i))=f (q (cycle.label j)) at eq
    rw [inv,inv] at eq
    exact congrArg cycle.label (f.injective eq)
  · intro v hv
    obtain ⟨i,rfl⟩ := onto _ hv
    rw [inv]; exact fits _
  · intro a ha b hb ab
    obtain ⟨i,rfl⟩ := onto _ ha
    obtain ⟨j,rfl⟩ := onto _ hb
    rw [inv,inv]
    rcases cycle.induced i j ab with ij|ji
    · rw [←ij]; exact edge _
    · rw [←ji]; exact (edge _).symm

/-- Reindex a cycle batch on natural numbers for the random graph theorem. -/
def readAt {l : ℕ} (lp : 0<l) (label : Fin l → W) (i : ℕ) : W := label ⟨i%l,Nat.mod_lt _ lp⟩

theorem on_range {l : ℕ} (lp : 0<l) (label : Fin l → W) (i : Fin l) :
    readAt lp label i.val=label i := by simp [readAt,Nat.mod_eq_of_lt i.isLt]

theorem frequency {l : ℕ} (lp : 0<l) (H : SimpleGraph W) (S : Finset W) (cycle : Batch H S l)
    (s : W → V) (v : V) : ((range l).filter (fun i => s (readAt lp cycle.label i)=v)).card≤
      (S.filter (fun i => s i=v)).card := by
  apply card_le_card_of_injOn (readAt lp cycle.label)
  · intro i hi
    obtain ⟨past,eq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(show univ.image cycle.label⊆S from cycle.covers.le) (mem_image_of_mem _ (mem_univ _)),eq⟩
  · intro i hi j hj eq
    have il := mem_range.mp (mem_filter.mp hi).1
    have jl := mem_range.mp (mem_filter.mp hj).1
    dsimp [readAt] at eq
    have eqv := congrArg Fin.val (cycle.label.injective eq)
    simpa only [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] using eqv

#print axioms lift
end CycleBatchLift
