import contributions.Erdos559.ComponentChordality
import contributions.Erdos559.ComponentEmbedding
import contributions.Erdos559.ConnectTreeComponents
import contributions.Erdos559.TreeModelRelabel
namespace ChordalityDecomposition
open SimpleGraph Finset LayerComponents LayerComponentTree LayerBoundaryDiameter
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each nonempty graph of degree at most d without long induced cycles
embeds in a clique blow-up of a tree with at most as many nodes as vertices. -/
theorem nonempty [Nonempty V] (ell d : ℕ) (bounded : BoundedCycles G ell) (deg : ∀ v,G.degree v ≤ d) :
    let k := (d+1)^(ell+2)
    ∃ t ≤ Fintype.card V,∃ Q : SimpleGraph (Fin t),Q.IsTree ∧ (∀ x,Q.degree x ≤ k*d+2) ∧
      ∃ F : V ↪ Fin t × Fin k,∀ v w,G.Adj v w → (TreeStrongProduct.blowup Q k).Adj (F v) (F w) := by
  classical
  let k := (d+1)^(ell+2)
  let root (C : G.ConnectedComponent) : C := ⟨C.out,C.out_eq⟩
  let h (C : G.ConnectedComponent) := C.toSimpleGraph.dist (root C)
  let p (C : G.ConnectedComponent) := BreadthFirstLayers.parent C.toSimpleGraph C.connected_toSimpleGraph (root C)
  let W (C : G.ConnectedComponent) := Node C.toSimpleGraph (h C)
  let T (C : G.ConnectedComponent) := tree C.toSimpleGraph (h C) (root C) (p C)
  let base (C : G.ConnectedComponent) := owner C.toSimpleGraph (h C) (root C)
  let up' (C : G.ConnectedComponent) := up C.toSimpleGraph (h C) (p C)
  let lvl (C : G.ConnectedComponent) := depth C.toSimpleGraph (h C)
  have spec (C : G.ConnectedComponent) := BreadthFirstLayers.spec C.toSimpleGraph C.connected_toSimpleGraph (root C)
  have dec (C : G.ConnectedComponent) := ChordalityTreeBlowup.connected C.toSimpleGraph C.connected_toSimpleGraph (root C)
    ell d (ComponentChordality.bounded G ell bounded C) (fun v => (ComponentChordality.degree G C v).trans (deg _))
  have drop (C) (x : W C) (nx : x≠base C) : lvl C (up' C x) < lvl C x := by
    have eq : lvl C (up' C x)+1=lvl C x := down _ _ _ _ (spec C) x nx
    omega
  have atRoot (C) : lvl C (base C)=0 := (depth_owner _ _ _).trans (SimpleGraph.dist_self ..)
  have inward (C) (x : W C) (nx : x≠base C) : (T C).Adj x (up' C x) := by
    have ne : x≠up' C x := fun h => (Nat.ne_of_gt (drop C x nx)) (congrArg (lvl C) h)
    exact ⟨ne,Or.inl ⟨nx,rfl⟩⟩
  obtain ⟨J,jt,le,jd⟩ := ConnectTreeComponents.connect T base up' lvl atRoot drop inward (fun _ _ _ e => e.2)
    (k*d) (fun C => (dec C).2.2.1)
  let f (C : G.ConnectedComponent) := (dec C).2.2.2.choose
  obtain ⟨F,edges⟩ := ComponentEmbedding.combine G T k J le f (fun C => (dec C).2.2.2.choose_spec)
  have size : Fintype.card (Σ C,W C) ≤ Fintype.card V := by
    calc _ = ∑ C,Fintype.card (W C) := Fintype.card_sigma
         _ ≤ ∑ C : G.ConnectedComponent,Fintype.card C := sum_le_sum (fun C _ => (dec C).2.1)
         _ = Fintype.card V := Fintype.card_sigma.symm.trans (Fintype.card_congr (ComponentEmbedding.parts G))
  exact ⟨_,size,TreeModelRelabel.relabel G J k _ jt jd F edges⟩

/-- The singleton tree also covers the empty input. -/
theorem allGraphs (ell d : ℕ) (bounded : BoundedCycles G ell) (deg : ∀ v,G.degree v ≤ d) :
    let k := (d+1)^(ell+2)
    ∃ t ≤ max 1 (Fintype.card V),∃ Q : SimpleGraph (Fin t),Q.IsTree ∧ (∀ x,Q.degree x ≤ k*d+2) ∧
      ∃ F : V ↪ Fin t × Fin k,∀ v w,G.Adj v w → (TreeStrongProduct.blowup Q k).Adj (F v) (F w) := by
  classical
  cases isEmpty_or_nonempty V with
  | inr inst =>
    obtain ⟨t,le,Q,rest⟩ := nonempty G ell d bounded deg
    exact ⟨t,le.trans (le_max_right ..),Q,rest⟩
  | inl inst =>
    let base : Fin 1 := 0
    let Q := ParentTreeGraph.graph base id
    have ht : Q.IsTree := ParentTreeGraph.tree base id (fun _ => 0) (fun v ne => (ne (Subsingleton.elim ..)).elim)
    refine ⟨1,le_max_left ..,Q,ht,?_,⟨isEmptyElim,fun v => isEmptyElim v⟩,fun v => isEmptyElim v⟩
    intro x
    have hb : Q.degree x ≤ Fintype.card (Fin 1) := card_le_univ _
    simp only [Fintype.card_fin] at hb
    omega
end ChordalityDecomposition
