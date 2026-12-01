import Mathlib

namespace CycleAnchorMap
open Finset
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
def anchor (prev : W → Option W) (external : W → V) (f : W → V) (v : W) :=
  match prev v with
  | none => external v
  | some u => f u

theorem stable (prev : W → Option W) (ext f g : W → V) (D S : Finset W)
    (pre : ∀ v∈S,∀ u,prev v=some u → u∈D) (eq : ∀ u∈D,g u=f u) :
    ∀ v∈S,anchor prev ext g v=anchor prev ext f v := by
  intro v hv
  cases h : prev v with
  | none => simp [anchor,h]
  | some u => simpa [anchor,h] using eq u (pre v hv u h)

theorem frequency [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (D S : Finset W) (U : Finset V) (f ext : W → V) (prev : W → Option W) (d : ℕ)
    (deg : ∀ u,H.degree u≤d) (inj : Set.InjOn f D) (image : ∀ u∈D,f u∈U)
    (parent : ∀ v∈S,∀ u,prev v=some u → u∈D ∧ H.Adj u v)
    (outside : ∀ v∈S,prev v=none → ext v∉U)
    (fib : ∀ x,(S.filter (fun v => prev v=none ∧ ext v=x)).card≤d) (x : V) :
    (S.filter (fun v => anchor prev ext f v=x)).card≤d := by
  classical
  let I := S.filter (fun v => anchor prev ext f v=x)
  have casesAt (v) (hv : v∈I) : (prev v=none ∧ ext v=x ∧ x∉U) ∨
      ∃ u∈D,prev v=some u ∧ f u=x ∧ H.Adj u v := by
    obtain ⟨sv,eq⟩ := mem_filter.mp hv
    cases h : prev v with
    | none =>
      have ex : ext v=x := by simpa [anchor,h] using eq
      exact Or.inl ⟨rfl,ex,ex ▸ outside v sv h⟩
    | some u =>
      obtain ⟨du,adj⟩ := parent v sv u h
      exact Or.inr ⟨u,du,rfl,by simpa [anchor,h] using eq,adj⟩
  by_cases xu : x∈U
  · rcases I.eq_empty_or_nonempty with e|⟨v,hv⟩
    · change I.card≤d; simp [e]
    obtain ⟨u,du,_,eq,adj⟩ := (casesAt v hv).resolve_left (fun h => h.2.2 xu)
    have sub : I⊆H.neighborFinset u := by
      intro w hw
      obtain ⟨a,da,_,eq',edge⟩ := (casesAt w hw).resolve_left (fun h => h.2.2 xu)
      have same := inj da du (eq'.trans eq.symm)
      exact (H.mem_neighborFinset ..).mpr (same ▸ edge)
    exact (card_le_card sub).trans ((H.card_neighborFinset_eq_degree u).le.trans (deg u))
  · apply (card_le_card (s:=I) (t:=S.filter (fun v => prev v=none ∧ ext v=x)) ?_).trans (fib x)
    intro v hv
    have none := (casesAt v hv).resolve_right (by rintro ⟨u,du,_,eq,_⟩; exact xu (eq ▸ image u du))
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,none.1,none.2.1⟩

#print axioms frequency
end CycleAnchorMap
