import contributions.Erdos559.ParentTreeGraph
namespace ForestRootChain
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {c : ℕ}

def back (i : Fin c) : Fin c := ⟨i.val-1,by have := i.isLt; omega⟩
def forward (i : Fin c) : Fin c := ⟨(i.val+1)%c,Nat.mod_lt _ (by have := i.isLt; omega)⟩

variable (key : V → Fin c) (rep : Fin c → V) (p : V → V)
def up (x : V) := if x=rep (key x) then rep (back (key x)) else p x

variable (zero : Fin c)
def tree := ParentTreeGraph.graph (rep zero) (up key rep p)
noncomputable instance : DecidableRel (tree key rep p zero).Adj := Classical.decRel _

variable (section' : ∀ i,key (rep i)=i)
include section' in
theorem isTree [Fintype V] (z : zero.val=0) (depth : V → ℕ) (rd : ∀ i,depth (rep i)=0)
    (stable : ∀ x,x≠rep (key x) → key (p x)=key x) (drop : ∀ x,x≠rep (key x) → depth (p x)<depth x) :
    (tree key rep p zero).IsTree := by
  apply ParentTreeGraph.tree _ _ (fun x => (key x).val+depth x)
  intro x nx
  by_cases root : x=rep (key x)
  · have nonzero : (key x).val≠0 := fun h => nx (root.trans (congrArg rep (Fin.ext (h.trans z.symm))))
    simp only [up,if_pos root,section',rd,back]
    omega
  · simp only [up,if_neg root,stable x root]
    exact Nat.add_lt_add_left (drop x root) _

variable (R : SimpleGraph V)
include section' in
theorem extendsForest (f : ∀ x y,R.Adj x y →
    (x≠rep (key x) ∧ p x=y) ∨ (y≠rep (key y) ∧ p y=x)) : R ≤ tree key rep p zero := by
  intro x y edge
  have nz (v) (nv : v≠rep (key v)) : v≠rep zero := by
    rintro rfl
    exact nv (by rw [section'])
  refine ⟨edge.ne,?_⟩
  rcases f _ _ edge with ⟨nx,h⟩|⟨ny,h⟩
  · exact Or.inl ⟨nz _ nx,by simpa [up,nx] using h⟩
  · exact Or.inr ⟨nz _ ny,by simpa [up,ny] using h⟩

include section' in
theorem neighbors [Fintype V] [DecidableRel R.Adj] (z : zero.val=0)
    (internal : ∀ x,x≠rep (key x) → R.Adj x (p x)) (d : ℕ) (deg : ∀ x,R.degree x ≤ d) (x : V) :
    (tree key rep p zero).degree x ≤ d+2 := by
  classical
  let T := tree key rep p zero
  have sub : T.neighborFinset x ⊆ insert (rep (forward (key x))) (insert (rep (back (key x))) (R.neighborFinset x)) := by
    intro y hy
    have edge := (T.mem_neighborFinset x y).mp hy
    rcases edge.2 with ⟨_,h⟩|⟨nz,h⟩
    · by_cases rx : x=rep (key x)
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (by simpa only [up,if_pos rx] using h.symm)))
      · have eq : p x=y := by simpa only [up,if_neg rx] using h
        exact mem_insert_of_mem (mem_insert_of_mem ((R.mem_neighborFinset ..).mpr (eq ▸ internal x rx)))
    · by_cases ry : y=rep (key y)
      · have eq : rep (back (key y))=x := by simpa only [up,if_pos ry] using h
        have kx : back (key y)=key x := (section' _).symm.trans (congrArg key eq)
        have ky : (key y).val≠0 := fun t => nz (ry.trans (congrArg rep (Fin.ext (t.trans z.symm))))
        have inv : forward (key x)=key y := by
          rw [←kx]
          apply Fin.ext
          change (((key y).val-1)+1)%c=(key y).val
          rw [show (key y).val-1+1=(key y).val by omega,Nat.mod_eq_of_lt (key y).isLt]
        exact mem_insert.mpr (Or.inl (ry.trans (congrArg rep inv.symm)))
      · have eq : p y=x := by simpa only [up,if_neg ry] using h
        exact mem_insert_of_mem (mem_insert_of_mem ((R.mem_neighborFinset ..).mpr (eq ▸ (internal y ry).symm)))
  have h := (card_le_card sub).trans (card_insert_le ..)
  have h' := card_insert_le (rep (back (key x))) (R.neighborFinset x)
  change T.degree x ≤ d+2
  change (T.neighborFinset x).card ≤ d+2
  have dx : (R.neighborFinset x).card ≤ d := deg x
  omega
end ForestRootChain
