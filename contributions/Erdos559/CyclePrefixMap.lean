import Mathlib

namespace CyclePrefixMap
open Finset
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

structure Embedded (H : SimpleGraph W) (G : SimpleGraph V) (allowed : W → Finset V)
    (D : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f D
  lists : ∀ w∈D,f w∈allowed w
  edges : ∀ u∈D,∀ v∈D,H.Adj u v → G.Adj (f u) (f v)

def merge (S : Finset W) (f g : W → V) (w : W) := if w∈S then g w else f w

theorem extend {H : SimpleGraph W} {G : SimpleGraph V} {C : W → Finset V}
    {D S : Finset W} {f g : W → V} (dis : Disjoint D S) (old : Embedded H G C D f)
    (new : Embedded H G C S g) (fresh : Disjoint (D.image f) (S.image g))
    (cross : ∀ u∈D,∀ v∈S,H.Adj u v → G.Adj (f u) (g v)) :
    Embedded H G C (D∪S) (merge S f g) := by
  have onOld (u) (hu : u∈D) : merge S f g u=f u := by simp [merge,disjoint_left.mp dis hu]
  have onNew (v) (hv : v∈S) : merge S f g v=g v := by simp [merge,hv]
  have diff (u) (hu : u∈D) (v) (hv : v∈S) : f u≠g v :=
    fun eq => disjoint_left.mp fresh (mem_image_of_mem f hu) (eq ▸ mem_image_of_mem g hv)
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv eq
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · rw [onOld _ hu,onOld _ hv] at eq; exact old.inj hu hv eq
    · rw [onOld _ hu,onNew _ hv] at eq; exact (diff _ hu _ hv eq).elim
    · rw [onNew _ hu,onOld _ hv] at eq; exact (diff _ hv _ hu eq.symm).elim
    · rw [onNew _ hu,onNew _ hv] at eq; exact new.inj hu hv eq
  · intro w hw
    rcases mem_union.mp hw with ho|hn
    · rw [onOld _ ho]; exact old.lists _ ho
    · rw [onNew _ hn]; exact new.lists _ hn
  · intro u hu v hv adj
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · rw [onOld _ hu,onOld _ hv]; exact old.edges _ hu _ hv adj
    · rw [onOld _ hu,onNew _ hv]; exact cross _ hu _ hv adj
    · rw [onNew _ hu,onOld _ hv]; exact (cross _ hv _ hu adj.symm).symm
    · rw [onNew _ hu,onNew _ hv]; exact new.edges _ hu _ hv adj

theorem image_merge (D S : Finset W) (f g : W → V) (dis : Disjoint D S) :
    (D∪S).image (merge S f g)=D.image f∪S.image g := by
  rw [image_union]
  congr 1
  · exact image_congr (fun x hx => by simp [merge,disjoint_left.mp dis hx])
  · exact image_congr (fun x hx => by simp [merge,show x∈S from hx])

#print axioms extend
end CyclePrefixMap
