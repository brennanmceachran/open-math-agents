import contributions.Erdos559.LayerCorridors
import contributions.Erdos559.TwoArcCycle
namespace LayerBoundaryDiameter
open SimpleGraph LayerComponents LayerCorridors CycleBatchLift InducedArc
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (conn : G.Connected) (root : V)
def BoundedCycles (ell : ℕ) := ∀ (S : Finset V) (l : ℕ) (C : Batch G S l),
  (∀ j,G.Adj (C.label j) (C.label (next j))) → l < ell

include conn

/-- Two different parents on a layer admit internally nonadjacent routes
through the deeper component and the shallower root ball. -/
theorem boundary (ell i : ℕ) (bound : BoundedCycles G ell) (a b u v : V)
    (da : G.dist root a=i) (db : G.dist root b=i) (au : G.Adj a u) (bv : G.Adj b v)
    (reachable : Join G (G.dist root) (i+1) u v) : G.dist a b ≤ ell := by
  by_cases ab : a=b
  · simp [ab]
  have positive : 0 < G.dist a b := Nat.pos_of_ne_zero (fun h => ab (conn.dist_eq_zero_iff.mp h))
  have ip : 0 < i := by
    by_contra! z
    have eq1 := conn.dist_eq_zero_iff.mp (show G.dist root a=0 by omega)
    have eq2 := conn.dist_eq_zero_iff.mp (show G.dist root b=0 by omega)
    exact ab (eq1.symm.trans eq2)
  let S := outer (G.dist root) (i+1)
  let U : Set V := {x | G.dist root x < i}
  obtain ⟨m,dm,P,deep⟩ := extract G S a b (zone a b S) (fun _ h => h)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (outerPath G root a b u v (i+1) au bv reachable)
  obtain ⟨n,dn,Q,shallow⟩ := extract G U b a (zone b a U) (fun _ h => h)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (innerPath G root conn a b i ip da db)
  rw [G.dist_comm (u:=b) (v:=a)] at dn
  have dis (s t : ℕ) (sp : 0 < s) (sm : s < m) (tp : 0 < t) (tn : t < n) :
      P.vertex s≠Q.vertex t := by
    have d : i+1 ≤ G.dist root (P.vertex s) := deep s sp sm
    have k : G.dist root (Q.vertex t) < i := shallow t tp tn
    intro eq
    rw [eq] at d
    omega
  have apart (s t : ℕ) (sp : 0 < s) (sm : s < m) (tp : 0 < t) (tn : t < n) :
      ¬G.Adj (P.vertex s) (Q.vertex t) := by
    have d : i+1 ≤ G.dist root (P.vertex s) := deep s sp sm
    have k : G.dist root (Q.vertex t) < i := shallow t tp tn
    intro e
    have tri := conn.dist_triangle (u:=root) (v:=Q.vertex t) (w:=P.vertex s)
    rw [dist_eq_one_iff_adj.mpr e.symm] at tri
    omega
  obtain ⟨T,C,edges⟩ := TwoArcCycle.cycle P Q dis apart (by omega) (by omega)
  have := bound T (m+n) C edges
  omega

theorem bag_diameter (ell : ℕ) (bound : BoundedCycles G ell) (v w : V)
    (eq : owner G (G.dist root) v=owner G (G.dist root) w) : G.dist v w ≤ ell+2 := by
  obtain ⟨level,path⟩ := (same G (G.dist root)).mp eq
  by_cases zero : G.dist root v=0
  · have rv := conn.dist_eq_zero_iff.mp zero
    have rw' := conn.dist_eq_zero_iff.mp (level ▸ zero : G.dist root w=0)
    simp [rv.symm.trans rw']
  have nv : v≠root := fun e => zero (by simp [e])
  have nw : w≠root := fun e => zero (by simp [level,e])
  obtain ⟨a,av,da⟩ := BreadthFirstLayers.predecessor G conn root v nv
  obtain ⟨b,bw,db⟩ := BreadthFirstLayers.predecessor G conn root w nw
  have db' : G.dist root b=G.dist root a := by omega
  have cap := boundary G conn root ell (G.dist root a) bound a b v w rfl db' av bw (da ▸ path)
  have t1 := conn.dist_triangle (u:=v) (v:=a) (w:=b)
  have t2 := conn.dist_triangle (u:=v) (v:=b) (w:=w)
  rw [dist_eq_one_iff_adj.mpr av.symm] at t1
  rw [dist_eq_one_iff_adj.mpr bw] at t2
  omega
end LayerBoundaryDiameter
