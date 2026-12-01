import contributions.Erdos559.LayerPredecessor
import contributions.Erdos559.CycleDecompositionData
namespace LayerTailSchedule
open Finset LayerTimeline LayerBirth LayerPredecessor CycleBatchLift CycleDecompositionData
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ell : ℕ} {core : Finset V}
open scoped Classical
abbrev graph (G : SimpleGraph V) (core : Finset V) := G.induce {v | v∉core}
noncomputable def slice (core S : Finset V) : Finset (Tail core) := univ.filter (fun v => v.val∈S)
@[simp] theorem mem_slice {S : Finset V} {v : Tail core} : v∈slice core S ↔ v.val∈S := by simp [slice]

theorem lift {S : Finset V} {l : ℕ} (B : Batch G S l) (dis : Disjoint core S)
    (edges : ∀ i,G.Adj (B.label i) (B.label (next i))) :
    ∃ C : Batch (graph G core) (slice core S) l,∀ i,(graph G core).Adj (C.label i) (C.label (next i)) := by
  have inside (i : Fin l) : B.label i∈S := by simpa only [B.covers] using (mem_image_of_mem B.label (mem_univ i))
  let f : Fin l ↪ Tail core := ⟨fun i => ⟨B.label i,fun hc => disjoint_left.mp dis hc (inside i)⟩,
    fun _ _ eq => B.label.injective (congrArg Subtype.val eq)⟩
  have eq : univ.image f=slice core S := by
    ext x
    rw [mem_slice,←B.covers]
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem B.label (mem_univ i)
    · rintro hx
      obtain ⟨i,_,e⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩
  exact ⟨⟨f,eq,fun i j h => B.induced i j h⟩,edges⟩

variable (A : Timeline G ell core univ)
noncomputable def length (i : ℕ) := if h : i < A.count then (A.cycle i h).choose else 0
theorem long (i : ℕ) (it : i < A.count) : ell ≤ length A i := by
  simpa only [length,dif_pos it] using (A.cycle i it).choose_spec.1
theorem cycle (i : ℕ) (it : i < A.count) :
    ∃ C : Batch (graph G core) (slice core (A.part i)) (length A i),
      ∀ j,(graph G core).Adj (C.label j) (C.label (next j)) := by
  rw [length,dif_pos it]
  obtain ⟨B,edges⟩ := (A.cycle i it).choose_spec.2
  apply lift B _ edges
  apply (A.separate i it).mono_left
  simpa only [A.initial] using mono A (Nat.zero_le i) it.le

noncomputable def ordered (ep : 0 < ell) : Ordered (graph G core) ell where
  stages := A.count
  seen := fun i => slice core (A.seen i)
  part := fun i => slice core (A.part i)
  length := length A
  prev := parent A
  start := by ext x; simp [A.initial,x.property]
  complete := by ext; simp [A.final]
  separate i it := disjoint_left.mpr (fun x hx hy => disjoint_left.mp (A.separate i it) (mem_slice.mp hx) (mem_slice.mp hy))
  advance i it := by ext; simp only [mem_slice,A.advance i it,mem_union]
  cycle i it := (cycle A i it).choose
  edges i it := (cycle A i it).choose_spec
  sizes i it := ⟨ep.trans_le (long A i it),long A i it⟩
  parents i it x hx u hu := by
    have h := located A i it x u (mem_union.mpr ((mem_union.mp hx).imp mem_slice.mp mem_slice.mp)) hu
    exact ⟨mem_slice.mpr h.1,h.2⟩
  only_parent i it x hx u hu edge := (parent_iff A x u).mpr ⟨i,it,mem_slice.mp hx,mem_slice.mp hu,edge⟩
end LayerTailSchedule
