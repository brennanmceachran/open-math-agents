import contributions.Erdos559.LayerBirth
namespace LayerPredecessor
open Finset LayerTimeline LayerBirth
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {ell : ℕ} {core D : Finset V}
    (A : Timeline G ell core D)
abbrev Tail (S : Finset V) := {v // v∉S}
def Earlier (x u : V) := ∃ i,i < A.count ∧ x∈A.part i ∧ u∈A.seen i ∧ G.Adj u x
theorem unique {x u v} (hu : Earlier A x u) (hv : Earlier A x v) : u=v := by
  obtain ⟨i,it,xi,ui,ux⟩ := hu
  obtain ⟨j,jt,xj,vj,vx⟩ := hv
  obtain rfl := born A it jt xi xj
  exact A.unique i it x xi u ui v vj ux.symm vx.symm

open scoped Classical
noncomputable def parent (x : Tail core) : Option (Tail core) :=
  if h : ∃ u : Tail core,Earlier A x.val u.val then some h.choose else none

theorem parent_iff (x u : Tail core) : parent A x=some u ↔ Earlier A x.val u.val := by
  unfold parent
  split
  · rename_i h
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ h.choose_spec
    · intro hu
      exact congrArg some (Subtype.ext (unique A h.choose_spec hu))
  · rename_i h
    constructor
    · intro e; cases e
    · intro hu; exact (h ⟨u,hu⟩).elim

theorem located (i : ℕ) (it : i < A.count) (x u : Tail core) (hx : x.val∈A.seen i∪A.part i)
    (h : parent A x=some u) : u.val∈A.seen i ∧ G.Adj u.val x.val := by
  obtain ⟨j,jt,xj,uj,adj⟩ := (parent_iff A x u).mp h
  refine ⟨?_,adj⟩
  rcases mem_union.mp hx with seen|current
  · obtain ⟨b,bi,xb⟩ := covered A _ it.le seen x.property
    have eq := born A jt (bi.trans it) xj xb
    exact mono A (by omega) it.le uj
  · exact (born A jt it xj current) ▸ uj

theorem core_anchor (x : Tail core) (u : core) (i : ℕ) (it : i < A.count) (xi : x.val∈A.part i)
    (ux : G.Adj u.val x.val) : parent A x=none ∧ ∀ v : core,G.Adj v.val x.val → v=u := by
  have sub : core ⊆ A.seen i := by simpa only [A.initial] using mono A (Nat.zero_le i) it.le
  have h : Earlier A x.val u.val := ⟨i,it,xi,sub u.property,ux⟩
  constructor
  · cases hp : parent A x with
    | none => rfl
    | some v =>
      have e := unique A ((parent_iff A x v).mp hp) h
      exact (v.property (e ▸ u.property)).elim
  · intro v vx
    exact Subtype.ext (unique A ⟨i,it,xi,sub v.property,vx⟩ h)
end LayerPredecessor
