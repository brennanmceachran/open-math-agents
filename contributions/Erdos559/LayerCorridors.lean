import contributions.Erdos559.BreadthFirstLayers
namespace LayerCorridors
open SimpleGraph LayerComponents
variable {V : Type*} (G : SimpleGraph V) (root : V)
def zone (a b : V) (S : Set V) : Set V := {x | x=a ∨ x=b ∨ x∈S}

theorem outerPath (a b u v : V) (i : ℕ) (e : G.Adj a u) (f : G.Adj b v)
    (path : Join G (G.dist root) i u v) :
    let T := zone a b (outer (G.dist root) i)
    (G.induce T).Reachable ⟨a,Or.inl rfl⟩ ⟨b,Or.inr (Or.inl rfl)⟩ := by
  let S := outer (G.dist root) i
  let T := zone a b S
  obtain ⟨hu,hv,r⟩ := path
  have sub : S ⊆ T := fun _ h => Or.inr (Or.inr h)
  have mid := r.map (G.induceHomOfLE sub).toHom
  have le : (G.induce T).Adj ⟨a,Or.inl rfl⟩ ⟨u,sub hu⟩ := e
  have re : (G.induce T).Adj ⟨v,sub hv⟩ ⟨b,Or.inr (Or.inl rfl)⟩ := f.symm
  exact le.reachable.trans (mid.trans re.reachable)

theorem toRoot (conn : G.Connected) (T : Set V) (x : V) (i : ℕ) (hx : x∈T)
    (hr : root∈T) (level : G.dist root x=i) (inside : ∀ u,G.dist root u < i → u∈T) :
    (G.induce T).Reachable ⟨root,hr⟩ ⟨x,hx⟩ := by
  classical
  obtain ⟨w,short⟩ := (conn root x).exists_walk_length_eq_dist
  apply Nonempty.intro (w.induce T ?_)
  intro v hv
  let j := w.support.idxOf v
  have eq : w.getVert j=v := w.getVert_support_idxOf hv
  by_cases h : j < w.length
  · have d := G.dist_le (w.take j)
    rw [Walk.take_length,eq] at d
    exact inside v (by omega)
  · have last := w.getVert_of_length_le (Nat.le_of_not_gt h)
    exact (eq.symm.trans last) ▸ hx

theorem innerPath (conn : G.Connected) (a b : V) (i : ℕ) (ip : 0 < i)
    (da : G.dist root a=i) (db : G.dist root b=i) :
    let T := zone b a {v | G.dist root v < i}
    (G.induce T).Reachable ⟨b,Or.inl rfl⟩ ⟨a,Or.inr (Or.inl rfl)⟩ := by
  let T := zone b a {v | G.dist root v < i}
  have inside (u) (h : G.dist root u < i) : u∈T := Or.inr (Or.inr h)
  have rt : root∈T := inside _ (by simpa using ip)
  exact (toRoot G root conn T b i (Or.inl rfl) rt db inside).symm.trans
    (toRoot G root conn T a i (Or.inr (Or.inl rfl)) rt da inside)
end LayerCorridors
