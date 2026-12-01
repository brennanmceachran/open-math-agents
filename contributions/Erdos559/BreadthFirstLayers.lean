import contributions.Erdos559.LayerComponentTree
namespace BreadthFirstLayers
open SimpleGraph LayerComponents LayerComponentTree
variable {V : Type*} (G : SimpleGraph V) (conn : G.Connected) (root : V)
include conn in
theorem predecessor (v : V) (ne : v≠root) : ∃ u,G.Adj u v ∧ G.dist root u+1=G.dist root v := by
  obtain ⟨w,path,short⟩ := (conn root v).exists_path_of_dist
  have nonnil : ¬w.Nil := fun h => ne (path.nil_iff_eq.mp h).symm
  have adj := w.adj_penultimate nonnil
  have ub := G.dist_le w.dropLast
  have len := Walk.length_dropLast_add_one nonnil
  have triangle := conn.dist_triangle (u:=root) (v:=w.penultimate) (w:=v)
  rw [dist_eq_one_iff_adj.mpr adj] at triangle
  refine ⟨_,adj,?_⟩
  change G.dist root w.penultimate ≤ w.dropLast.length at ub
  omega

noncomputable def parent (v : V) : V := by
  classical
  exact if h : v=root then root else (predecessor G conn root v h).choose

theorem spec (v : V) (nv : v≠root) : G.Adj (parent G conn root v) v ∧
    G.dist root (parent G conn root v)+1=G.dist root v := by
  classical
  simpa only [parent,dif_neg nv] using (predecessor G conn root v nv).choose_spec

theorem edge {v w : V} (adj : G.Adj v w) :
    owner G (G.dist root) v=owner G (G.dist root) w ∨
      (tree G (G.dist root) root (parent G conn root)).Adj (owner G (G.dist root) v) (owner G (G.dist root) w) := by
  apply respects G (G.dist root) root (parent G conn root) (spec G conn root) (by simp) _ adj
  intro a b e
  have tri := conn.dist_triangle (u:=root) (v:=b) (w:=a)
  simpa only [dist_eq_one_iff_adj.mpr e.symm] using tri
end BreadthFirstLayers
