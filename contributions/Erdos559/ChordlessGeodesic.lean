import Mathlib
namespace ChordlessGeodesic
open SimpleGraph
variable {U : Type*} {G : SimpleGraph U} {a b : U}
/-- Any route joining positions i and j of a geodesic must have at least
j-i edges. This applies intrinsically to shortest paths in an induced graph. -/
theorem segment (w : G.Walk a b) (short : w.length=G.dist a b) (i j : ℕ)
    (ij : i≤j) (jl : j≤w.length) (s : G.Walk (w.getVert i) (w.getVert j)) :
    j ≤ i + s.length := by
  have h := G.dist_le (((w.take i).append s).append (w.drop j))
  simp only [Walk.length_append,Walk.take_length,Walk.drop_length] at h
  omega

theorem injective (w : G.Walk a b) (short : w.length=G.dist a b) :
    Function.Injective (fun i : Fin (w.length+1) => w.getVert i.val) := by
  intro i j same
  apply Fin.ext
  have zero (t u : Fin (w.length+1)) (le : t.val≤u.val) (eq : w.getVert t.val=w.getVert u.val) : u.val≤t.val := by
    let s := (Walk.nil : G.Walk (w.getVert t.val) (w.getVert t.val)).copy rfl eq
    have h := segment w short t u le (Nat.lt_succ_iff.mp u.isLt) s
    simpa [s] using h
  rcases le_total i.val j.val with h|h
  · exact Nat.le_antisymm h (zero i j h same)
  · exact Nat.le_antisymm (zero j i h same.symm) h

theorem chordless (w : G.Walk a b) (short : w.length=G.dist a b) (i j : Fin (w.length+1))
    (adj : G.Adj (w.getVert i.val) (w.getVert j.val)) : i.val+1=j.val ∨ j.val+1=i.val := by
  have neq : i.val≠j.val := fun eq => adj.ne (congrArg w.getVert eq)
  rcases le_total i.val j.val with h|h
  · have H := segment w short i j h (Nat.lt_succ_iff.mp j.isLt) adj.toWalk
    simp only [Adj.length_toWalk] at H
    omega
  · have H := segment w short j i h (Nat.lt_succ_iff.mp i.isLt) adj.symm.toWalk
    simp only [Adj.length_toWalk] at H
    omega
end ChordlessGeodesic
