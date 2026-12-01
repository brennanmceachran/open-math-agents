import Mathlib

namespace TreeTruncation
variable {W : Type*} (T : SimpleGraph W) (tree : T.IsTree) (root : W)

include tree in
/-- Every nonroot vertex has exactly one neighbor one generation closer to the root. -/
theorem unique_parent (v : W) (ne : v≠root) :
    ∃! p, T.Adj v p ∧ T.dist root p+1=T.dist root v := by
  obtain ⟨path,hp,len⟩ := (tree.connected root v).exists_path_of_dist
  have nn : ¬path.Nil := fun h => ne (hp.nil_iff_eq.mp h).symm
  let p := path.penultimate
  have adj : T.Adj v p := (path.adj_penultimate nn).symm
  have up := SimpleGraph.dist_le path.dropLast
  have back := SimpleGraph.Walk.length_dropLast_add_one nn
  obtain hv|hv := tree.dist_eq_dist_add_one_of_adj root adj
  · refine ⟨p,⟨adj,hv.symm⟩,?_⟩
    rintro x ⟨vx,xd⟩
    apply tree.isAcyclic.eq_penultimate_of_adj_end hp vx
    by_contra away
    obtain ⟨q,hq,ql⟩ := (tree.connected root x).exists_path_of_dist
    have inside := tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp vx.symm away
    have eq := tree.isAcyclic.path_concat hp hq vx inside
    have lengths := congrArg SimpleGraph.Walk.length eq
    rw [SimpleGraph.Walk.length_concat] at lengths
    omega
  · change T.dist root p≤_ at up
    omega

noncomputable def parent [DecidableEq W] (v : W) :=
  if h : v=root then root else (unique_parent T tree root v h).exists.choose

theorem parent_spec [DecidableEq W] {v : W} (h : v≠root) :
    T.Adj v (parent T tree root v) ∧ T.dist root (parent T tree root v)+1=T.dist root v := by
  rw [parent,dif_neg h]
  exact (unique_parent T tree root v h).exists.choose_spec

@[simp] theorem parent_root [DecidableEq W] : parent T tree root root=root := by simp [parent]

theorem eq_parent [DecidableEq W] {v x : W} (adj : T.Adj v x)
    (less : T.dist root x<T.dist root v) : x=parent T tree root v := by
  have ne : v≠root := by rintro rfl; simp at less
  have depth := tree.dist_eq_dist_add_one_of_adj root adj
  exact (unique_parent T tree root v ne).unique ⟨adj,by omega⟩ (parent_spec T tree root ne)

theorem edge_orient [DecidableEq W] {v x : W} (adj : T.Adj v x) :
    (x=parent T tree root v ∧ v≠root) ∨ (v=parent T tree root x ∧ x≠root) := by
  rcases tree.dist_eq_dist_add_one_of_adj root adj with h|h
  · exact Or.inl ⟨eq_parent T tree root adj (by omega),by rintro rfl; simp at h⟩
  · exact Or.inr ⟨eq_parent T tree root adj.symm (by omega),by rintro rfl; simp at h⟩

#print axioms parent_spec
end TreeTruncation
