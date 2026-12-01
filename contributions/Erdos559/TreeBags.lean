import contributions.Erdos559.TreeTruncation
import contributions.Erdos559.ParentTreeGraph

namespace TreeBags
open TreeTruncation
variable {W : Type*} [DecidableEq W] (T : SimpleGraph W) (tree : T.IsTree) (root : W)

def Keep (x : W) := x=root ∨ T.dist root x%2=1
noncomputable instance (x : W) : Decidable (Keep T root x) := inferInstanceAs (Decidable (_ ∨ _))
abbrev Node := {x : W // Keep T root x}
def base : Node T root := ⟨root,Or.inl rfl⟩

noncomputable def owner (x : W) : Node T root :=
  if h : Keep T root x then ⟨x,h⟩ else
    ⟨parent T tree root x,Or.inr (by
      have ne : x≠root := fun e => h (Or.inl e)
      have even : T.dist root x%2≠1 := fun odd => h (Or.inr odd)
      have := (parent_spec T tree root ne).2
      omega)⟩

noncomputable def up (x : Node T root) := owner T tree root (parent T tree root x.val)
noncomputable def short := ParentTreeGraph.graph (base T root) (up T tree root)
noncomputable instance : DecidableRel (short T tree root).Adj := Classical.decRel _

theorem owner_depth (x : W) : T.dist root (owner T tree root x).val≤T.dist root x := by
  unfold owner
  split
  · exact le_rfl
  · rename_i h
    have z := (parent_spec T tree root (show x≠root from fun e => h (Or.inl e))).2
    dsimp only; omega

theorem up_lt (x : Node T root) (ne : x≠base T root) :
    T.dist root (up T tree root x).val<T.dist root x.val := by
  have nx : x.val≠root := fun e => ne (Subtype.ext e)
  have down := (parent_spec T tree root nx).2
  exact (owner_depth T tree root _).trans_lt (by omega)

theorem short_tree [Fintype W] : (short T tree root).IsTree :=
  ParentTreeGraph.tree _ _ (fun x => T.dist root x.val) (up_lt T tree root)

theorem link (x : Node T root) (ne : x≠base T root) :
    (short T tree root).Adj (up T tree root x) x := by
  have drop := up_lt T tree root x ne
  have neq : up T tree root x≠x := fun eq => by rw [eq] at drop; omega
  exact ⟨neq,Or.inr ⟨ne,rfl⟩⟩

/-- The host clique assigned to a vertex: odd-level vertices use their
truncated parent's clique, and the other vertices use their bag's clique. -/
noncomputable def slot (x : W) : Node T root :=
  if odd : T.dist root x%2=1 then up T tree root ⟨x,Or.inr odd⟩ else owner T tree root x

theorem own_kept (x : Node T root) : owner T tree root x.val=x := by
  simp [owner,x.property]

theorem owner_root : owner T tree root root=base T root := by apply Subtype.ext; simp [owner,Keep,base]
theorem slot_root : slot T tree root root=base T root := by simp [slot,owner_root]

theorem odd_ne_root {x : W} (odd : T.dist root x%2=1) : x≠root := by
  rintro rfl; simp at odd

/-- If the child is odd, it is embedded in the same host clique as its
parent. If the child is even, it crosses the parent's chosen biclique. -/
theorem edge_slots {x : W} (ne : x≠root) :
    let p := parent T tree root x
    if odd : T.dist root x%2=1 then slot T tree root x=slot T tree root p
    else ∃ hp : T.dist root p%2=1, slot T tree root x=⟨p,Or.inr hp⟩ ∧
      slot T tree root p=up T tree root ⟨p,Or.inr hp⟩ := by
  have depth := (parent_spec T tree root ne).2
  dsimp only
  split
  · rename_i odd
    have po : T.dist root (parent T tree root x)%2≠1 := by omega
    simp only [slot,dif_pos odd,dif_neg po,up]
  · rename_i even
    have po : T.dist root (parent T tree root x)%2=1 := by omega
    have nk : ¬Keep T root x := fun h => h.elim ne even
    exact ⟨po,by simp [slot,even,owner,nk],by simp [slot,po]⟩

#print axioms edge_slots
end TreeBags
