import contributions.Erdos559.CycleBatchLift
namespace CycleExterior
open Finset SimpleGraph CycleBatchLift
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def before {l : ℕ} (i : Fin l) : Fin l := ⟨if i.val=0 then l-1 else i.val-1,by have := i.isLt; split <;> omega⟩

theorem next_before {l : ℕ} (i : Fin l) : next (before i)=i := by
  have il := i.isLt
  apply Fin.ext
  by_cases z : i.val=0
  · change ((if i.val=0 then l-1 else i.val-1)+1)%l=i.val
    rw [if_pos z,show l-1+1=l by omega,Nat.mod_self,z]
  · change ((if i.val=0 then l-1 else i.val-1)+1)%l=i.val
    rw [if_neg z,show i.val-1+1=i.val by omega,Nat.mod_eq_of_lt il]

theorem distinct {l : ℕ} (hl : 3 ≤ l) (i : Fin l) : before i≠next i := by
  have il := i.isLt
  intro e
  have h := congrArg Fin.val e
  change (if i.val=0 then l-1 else i.val-1)=(i.val+1)%l at h
  by_cases last : i.val+1=l
  · rw [last,Nat.mod_self,if_neg (by omega)] at h
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at h
  split at h <;> omega

/-- The two different cycle neighbors use two of the three available edges. -/
theorem unique (deg : ∀ v,G.degree v ≤ 3) (S : Finset V) (l : ℕ) (len : 3 ≤ l)
    (B : Batch G S l) (edges : ∀ i,G.Adj (B.label i) (B.label (next i)))
    (x : V) (hx : x∈S) (u v : V) (uo : u∉S) (vo : v∉S) (ux : G.Adj x u) (vx : G.Adj x v) : u=v := by
  rw [←B.covers] at hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  let a := B.label (before i)
  let b := B.label (next i)
  have ne : a≠b := fun e => distinct len i (B.label.injective e)
  have mem (j : Fin l) : B.label j∈S := by
    simpa only [B.covers] using (mem_image_of_mem B.label (mem_univ j))
  have au : a≠u := fun e => uo (e ▸ mem (before i))
  have av : a≠v := fun e => vo (e ▸ mem (before i))
  have bu : b≠u := fun e => uo (e ▸ mem (next i))
  have bv : b≠v := fun e => vo (e ▸ mem (next i))
  by_contra uv
  let N := G.neighborFinset (B.label i)
  have left : a∈N := (G.mem_neighborFinset ..).mpr (by simpa only [next_before] using (edges (before i)).symm)
  have right : b∈N := (G.mem_neighborFinset ..).mpr (edges i)
  have sub : ({a,b,u,v}:Finset V) ⊆ N := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact left
    · exact right
    · exact (G.mem_neighborFinset ..).mpr ux
    · exact (G.mem_neighborFinset ..).mpr vx
  have card : ({a,b,u,v}:Finset V).card=4 := by simp [ne,au,av,bu,bv,uv]
  have lim := (card_le_card sub).trans (deg _)
  omega
end CycleExterior
