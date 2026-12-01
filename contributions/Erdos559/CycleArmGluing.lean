import Mathlib

namespace CycleArmGluing
open Finset
variable {V : Type*} [DecidableEq V]

/-- Glue two paths from the same root to the chosen endpoints of an injective
middle path. The prescribed middle lists may overlap each other. -/
theorem glue (G : SimpleGraph V) (h t : ℕ) (hp : 0 < h) (tp : 0 < t)
    (D : ℕ → Finset V) (u v m : ℕ → V) (same : v 0=u 0)
    (left : u h=m 0) (right : v h=m t)
    (ul : ∀ j,j ≤ h → u j∈D j)
    (vl : ∀ j,0 < j → j ≤ h → v j∈D (2*h+t-j))
    (ml : ∀ j,j ≤ t → m j∈D (h+j))
    (ue : ∀ j,j < h → G.Adj (u j) (u (j+1)))
    (ve : ∀ j,j < h → G.Adj (v j) (v (j+1)))
    (me : ∀ j,j < t → G.Adj (m j) (m (j+1)))
    (inj : Set.InjOn m (range (t+1) : Finset ℕ))
    (apart : ∀ i, i < 2*h+t → ∀ j,j < 2*h+t → i≠j →
      (i < h ∨ h+t < i) → Disjoint (D i) (D j)) :
    ∃ f : Fin (2*h+t) ↪ V,(∀ i,f i∈D i.val) ∧
      ∀ i : Fin (2*h+t),G.Adj (f i) (f ⟨(i.val+1)%(2*h+t),Nat.mod_lt _ (by omega)⟩) := by
  let F (i : ℕ) := if i < h then u i else if i ≤ h+t then m (i-h) else v (2*h+t-i)
  have l (i) (hi : i ≤ h) : F i=u i := by
    rcases lt_or_eq_of_le hi with lt|rfl
    · simp [F,lt]
    · simp [F,left]
  have mid (j) (hj : j ≤ t) : F (h+j)=m j := by simp [F,show h ≤ h+j by omega,show h+j ≤ h+t by omega]
  have r (j) (pj : 0 < j) (hj : j ≤ h) : F (2*h+t-j)=v j := by
    rcases lt_or_eq_of_le hj with lt|rfl
    · simp [F,show ¬2*h+t-j < h by omega,show ¬2*h+t-j ≤ h+t by omega,show 2*h+t-(2*h+t-j)=j by omega]
    · rw [show 2*j+t-j=j+t by omega,mid _ le_rfl,right]
  have mem (i) (hi : i < 2*h+t) : F i∈D i := by
    by_cases a : i < h
    · rw [l _ a.le]; exact ul _ a.le
    by_cases b : i ≤ h+t
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
      rw [mid _ (by omega)]; exact ml _ (by omega)
    · let j := 2*h+t-i
      have back : 2*h+t-j=i := by dsimp [j]; omega
      rw [←back,r _ (by dsimp [j]; omega) (by dsimp [j]; omega)]
      exact vl _ (by dsimp [j]; omega) (by dsimp [j]; omega)
  have one (i j) (hi : i < 2*h+t) (hj : j < 2*h+t) (eq : F i=F j) : i=j := by
    by_contra ne
    have no (a b) (ha : a < 2*h+t) (hb : b < 2*h+t) (nab : a≠b) (ab : F a=F b) : ¬(a < h ∨ h+t < a) :=
      fun bad => disjoint_left.mp (apart a ha b hb nab bad) (mem a ha) (ab ▸ mem b hb)
    have ai := no i j hi hj ne eq
    have aj := no j i hj hi (Ne.symm ne) eq.symm
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ i by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ j by omega)
    rw [mid _ (by omega),mid _ (by omega)] at eq
    exact ne (congrArg (h+·) (inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq))
  let f : Fin (2*h+t) ↪ V := ⟨fun i => F i.val,fun i j e => Fin.ext (one i j i.isLt j.isLt e)⟩
  refine ⟨f,fun i => mem i i.isLt,?_⟩
  intro i
  change G.Adj (F i.val) (F ((i.val+1)%(2*h+t)))
  have bound := i.isLt
  by_cases endAt : i.val+1=2*h+t
  · rw [endAt,Nat.mod_self,show i.val=2*h+t-1 by omega,r 1 (by decide) (by omega),l 0 (by omega),←same]
    exact (ve 0 hp).symm
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases before : i.val < h
  · rw [l _ before.le,l _ (by omega)]; exact ue _ before
  by_cases center : i.val < h+t
  · obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (show h ≤ i.val by omega)
    rw [eq,mid _ (by omega),show h+j+1=h+(j+1) by omega,mid _ (by omega)]
    exact me _ (by omega)
  let j := 2*h+t-(i.val+1)
  have back : i.val=2*h+t-(j+1) := by dsimp [j]; omega
  have next : i.val+1=2*h+t-j := by dsimp [j]; omega
  conv_lhs => rw [back,r _ (by omega) (by dsimp [j]; omega)]
  rw [next,r _ (by dsimp [j]; omega) (by dsimp [j]; omega)]
  exact (ve _ (by dsimp [j]; omega)).symm

#print axioms glue
end CycleArmGluing
