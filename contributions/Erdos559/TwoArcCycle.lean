import contributions.Erdos559.InducedArc
import contributions.Erdos559.CycleBatchLift
namespace TwoArcCycle
open SimpleGraph InducedArc CycleBatchLift Finset
variable {V : Type*} {G : SimpleGraph V} {a b : V} {m n : ℕ}
variable (P : Arc G a b m) (Q : Arc G b a n)

def read (i : ℕ) := if i < m then P.vertex i else Q.vertex (i-m)

theorem left {i : ℕ} (h : i ≤ m) : read P Q i=P.vertex i := by
  rcases h.lt_or_eq with lt|rfl
  · simp [read,lt]
  · simp [read,Q.first,P.last]

theorem right {i : ℕ} (h : m ≤ i) : read P Q i=Q.vertex (i-m) := by simp [read,not_lt.mpr h]

variable (dis : ∀ i j,0 < i → i < m → 0 < j → j < n → P.vertex i≠Q.vertex j)
    (apart : ∀ i j,0 < i → i < m → 0 < j → j < n → ¬G.Adj (P.vertex i) (Q.vertex j))

include dis in
theorem distinct {i j : ℕ} (ij : i < j) (jl : j < m+n) : read P Q i≠read P Q j := by
  intro eq
  by_cases jm : j ≤ m
  · rw [left P Q (by omega : i ≤ m),left P Q jm] at eq
    have := P.inj _ _ (by omega) jm eq
    omega
  by_cases mi : m ≤ i
  · rw [right P Q mi,right P Q (by omega : m ≤ j)] at eq
    have := Q.inj _ _ (by omega) (by omega) eq
    omega
  rw [left P Q (by omega : i ≤ m),right P Q (by omega : m ≤ j)] at eq
  by_cases iz : i=0
  · subst i
    rw [P.first.trans Q.last.symm] at eq
    have := Q.inj _ _ le_rfl (by omega) eq
    omega
  exact dis i (j-m) (by omega) (by omega) (by omega) (by omega) eq

include apart in
theorem only_edges {i j : ℕ} (ij : i < j) (jl : j < m+n) (adj : G.Adj (read P Q i) (read P Q j)) :
    i+1=j ∨ (i=0 ∧ j+1=m+n) := by
  by_cases jm : j ≤ m
  · rw [left P Q (by omega : i ≤ m),left P Q jm] at adj
    have := P.chord _ _ (by omega) jm adj
    omega
  by_cases mi : m ≤ i
  · rw [right P Q mi,right P Q (by omega : m ≤ j)] at adj
    have := Q.chord _ _ (by omega) (by omega) adj
    omega
  rw [left P Q (by omega : i ≤ m),right P Q (by omega : m ≤ j)] at adj
  by_cases iz : i=0
  · subst i
    rw [P.first.trans Q.last.symm] at adj
    have := Q.chord _ _ le_rfl (by omega) adj
    omega
  exact (apart i (j-m) (by omega) (by omega) (by omega) (by omega) adj).elim

theorem cyclic {i j : Fin (m+n)} (h : i.val+1=j.val ∨ i.val=0 ∧ j.val+1=m+n) :
    next i=j ∨ next j=i := by
  rcases h with e|⟨z,e⟩
  · exact Or.inl (Fin.ext (show (i.val+1)%(m+n)=j.val by rw [e,Nat.mod_eq_of_lt j.isLt]))
  · exact Or.inr (Fin.ext (show (j.val+1)%(m+n)=i.val by rw [e,Nat.mod_self,z]))

theorem edge (mp : 0 < m) (np : 0 < n) (i : Fin (m+n)) :
    G.Adj (read P Q i.val) (read P Q (next i).val) := by
  have bound := i.isLt
  by_cases endpt : i.val+1=m+n
  · have zero : (next i).val=0 := by change (i.val+1)%(m+n)=0; rw [endpt,Nat.mod_self]
    rw [zero,left P Q (Nat.zero_le _),P.first.trans Q.last.symm,right P Q (by omega : m ≤ i.val)]
    have adj := Q.edge (i.val-m) (by omega)
    rwa [show i.val-m+1=n by omega] at adj
  · have ne : (next i).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [ne]
    by_cases h : i.val < m
    · rw [left P Q h.le,left P Q (by omega : i.val+1 ≤ m)]
      exact P.edge _ h
    · rw [right P Q (by omega : m ≤ i.val),right P Q (by omega : m ≤ i.val+1)]
      have adj := Q.edge (i.val-m) (by omega)
      rwa [show i.val-m+1=i.val+1-m by omega] at adj

include dis apart in
theorem cycle [DecidableEq V] (mp : 0 < m) (np : 0 < n) :
    ∃ S : Finset V,∃ C : Batch G S (m+n),∀ i,G.Adj (C.label i) (C.label (next i)) := by
  let lab : Fin (m+n) ↪ V := ⟨fun i => read P Q i.val,by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (distinct P Q dis h j.isLt eq).elim
    · exact h
    · exact (distinct P Q dis h i.isLt eq.symm).elim⟩
  refine ⟨univ.image lab,⟨lab,rfl,?_⟩,edge P Q mp np⟩
  intro i j adj
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact cyclic (only_edges P Q apart h j.isLt adj)
  · exact (adj.ne (congrArg lab (Fin.ext h))).elim
  · exact (cyclic (only_edges P Q apart h i.isLt adj.symm)).symm
end TwoArcCycle
