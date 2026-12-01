import contributions.Erdos559.ChordlessGeodesic
namespace InducedArc
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)
structure Arc (a b : V) (n : ℕ) where
  vertex : ℕ → V
  first : vertex 0=a
  last : vertex n=b
  inj : ∀ i j,i ≤ n → j ≤ n → vertex i=vertex j → i=j
  edge : ∀ i,i < n → G.Adj (vertex i) (vertex (i+1))
  chord : ∀ i j,i ≤ n → j ≤ n → G.Adj (vertex i) (vertex j) → i+1=j ∨ j+1=i

/-- Shortest paths through S with both endpoints adjoined give induced arcs
whose interiors stay in S. Their length bounds ambient distance from above. -/
theorem extract (S : Set V) (a b : V) (T : Set V) (cover : ∀ x∈T,x=a ∨ x=b ∨ x∈S)
    (ha : a∈T) (hb : b∈T) (r : (G.induce T).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
    ∃ n,G.dist a b ≤ n ∧ ∃ P : Arc G a b n,∀ i,0 < i → i < n → P.vertex i∈S := by
  obtain ⟨w,short⟩ := r.exists_walk_length_eq_dist
  let f (i : ℕ) := (w.getVert i).val
  have inj (i j : ℕ) (hi : i ≤ w.length) (hj : j ≤ w.length) (h : f i=f j) : i=j := by
    have eq : (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (w.length+1))=⟨j,Nat.lt_succ_of_le hj⟩ :=
      ChordlessGeodesic.injective w short (Subtype.ext h)
    exact congrArg Fin.val eq
  have first : f 0=a := by simp [f]
  have last : f w.length=b := by simp [f]
  have dist := G.dist_le (w.map (SimpleGraph.Embedding.induce T).toHom)
  have ambient : G.dist a b ≤ (w.map (SimpleGraph.Embedding.induce T).toHom).length := dist
  have lengthEq : (w.map (SimpleGraph.Embedding.induce T).toHom).length=w.length := Walk.length_map _ _
  refine ⟨w.length,ambient.trans_eq lengthEq,⟨f,first,last,inj,fun i hi => w.adj_getVert_succ hi,?_⟩,?_⟩
  · intro i j hi hj adj
    exact ChordlessGeodesic.chordless w short ⟨i,by omega⟩ ⟨j,by omega⟩ adj
  · intro i ip il
    rcases cover _ (w.getVert i).property with eq|eq|inside
    · have h := inj i 0 il.le (Nat.zero_le _) (eq.trans first.symm)
      omega
    · have h := inj i w.length il.le le_rfl (eq.trans last.symm)
      omega
    · exact inside
end InducedArc
