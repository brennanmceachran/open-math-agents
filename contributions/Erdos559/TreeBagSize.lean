import contributions.Erdos559.TreeBags
import contributions.Erdos559.TreeSquareBound

namespace TreeBagSize
open Finset TreeBags TreeTruncation TreeSquareBound
variable {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (tree : T.IsTree) (root : W)

def Close (a b : W) := a=b ∨ T.Adj a b ∨ ∃ c,T.Adj a c ∧ T.Adj c b
theorem flip {a b : W} (h : Close T a b) : Close T b a := by
  rcases h with eq|adj|⟨c,ac,cb⟩
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inl adj.symm)
  · exact Or.inr (Or.inr ⟨c,cb.symm,ac.symm⟩)

theorem within {a b : W} (h : Close T a b) (ne : b≠a) : b∈near T a := by
  rcases h with eq|adj|⟨c,ac,cb⟩
  · exact (ne eq.symm).elim
  · exact of_adj T adj
  · exact of_two T ac cb ne

theorem own_step (x : W) : x=(owner T tree root x).val ∨ T.Adj x (owner T tree root x).val := by
  unfold owner
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr (parent_spec T tree root (show x≠root from fun eq => h (Or.inl eq))).1

theorem up_close (i : Node T root) : Close T i.val (up T tree root i).val := by
  by_cases h : i.val=root
  · have z : i=base T root := Subtype.ext h
    subst i; exact Or.inl (by simp [up,base,parent_root,owner_root])
  · have e := (parent_spec T tree root h).1
    rcases own_step T tree root (parent T tree root i.val) with eq|adj
    · exact Or.inr (Or.inl (eq ▸ e))
    · exact Or.inr (Or.inr ⟨_,e,adj⟩)

theorem slot_close (x : W) : Close T x (slot T tree root x).val := by
  unfold slot; split
  · rename_i h; exact up_close T tree root ⟨x,Or.inr h⟩
  · exact (own_step T tree root x).imp_right Or.inl

theorem short_degree (d : ℕ) (dp : 0<d) (degree : ∀ x,T.degree x≤d) (i : Node T root) :
    (short T tree root).degree i≤d^2 := by
  classical
  let M := (short T tree root).neighborFinset i
  have sub : M.map (Function.Embedding.subtype _) ⊆ near T i.val := by
    intro w hw
    obtain ⟨j,member,rfl⟩ := mem_map.mp hw
    have adj := ((short T tree root).mem_neighborFinset i j).mp member
    have ne : j.val≠i.val := fun eq => adj.ne (Subtype.ext eq.symm)
    apply within T _ ne
    rcases adj.2 with ⟨_,upEq⟩|⟨_,upEq⟩
    · rw [←upEq]; exact up_close T tree root i
    · exact flip T (upEq ▸ up_close T tree root j)
  have h := (card_le_card sub).trans (size T i.val d dp degree)
  simpa [M] using h

theorem slot_size (d : ℕ) (dp : 0<d) (degree : ∀ x,T.degree x≤d) (i : Node T root) :
    Fintype.card {x : W // slot T tree root x=i}≤d^2+d := by
  classical
  let A := univ.filter (fun x => slot T tree root x=i)
  have card : Fintype.card {x : W // slot T tree root x=i}=A.card := Fintype.card_subtype _
  have sub : A ⊆ insert i.val (near T i.val) := by
    intro x hx
    have eq := (mem_filter.mp hx).2
    have h := flip T (slot_close T tree root x)
    rw [eq] at h
    by_cases xi : x=i.val
    · exact mem_insert.mpr (Or.inl xi)
    · exact mem_insert_of_mem (within T h xi)
  have bound := (card_le_card sub).trans (card_insert_le ..)
  have lim := size T i.val d dp degree
  omega

#print axioms slot_size
#print axioms short_degree
end TreeBagSize
