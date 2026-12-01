import Mathlib

namespace TreeCliquePacking
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def Packing (S : Finset V) (k : ℕ) (P : Finset (Finset V)) : Prop :=
  (P:Set (Finset V)).PairwiseDisjoint id ∧ ∀ B∈P,B⊆S ∧ B.card=k ∧ G.IsClique (B:Set V)

theorem pack (S : Finset V) (k : ℕ) (kp : 0<k) :
    ∃ P : Finset (Finset V), Packing G S k P ∧
      ∀ B⊆S\P.biUnion id,B.card=k → ¬G.IsClique (B:Set V) := by
  classical
  let pools := S.powerset.powerset.filter (Packing G S k)
  have empty : ∅∈pools := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Packing]⟩
  obtain ⟨P,mem,maxP⟩ := pools.exists_max_image card ⟨_,empty⟩
  obtain ⟨pp,pdis,pall⟩ := mem_filter.mp mem
  refine ⟨P,⟨pdis,pall⟩,?_⟩
  intro B sub size clique
  have rest : B⊆S := sub.trans sdiff_subset
  have disj (C) (hc : C∈P) : Disjoint B C := disjoint_left.mpr (fun x hx xc =>
    (mem_sdiff.mp (sub hx)).2 (mem_biUnion.mpr ⟨C,hc,xc⟩))
  have notin : B∉P := by
    intro hb
    obtain ⟨x,hx⟩ := card_pos.mp (size ▸ kp)
    exact disjoint_left.mp (disj B hb) hx hx
  have next : insert B P∈pools := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr rest) (mem_powerset.mp pp)),?_,?_⟩
    · intro C hc D hd ne
      rcases mem_insert.mp hc with rfl|c
      · exact disj D ((mem_insert.mp hd).resolve_left ne.symm)
      · rcases mem_insert.mp hd with rfl|d
        · exact (disj C c).symm
        · exact pdis c d ne
    · intro C hc; rcases mem_insert.mp hc with rfl|c
      · exact ⟨rest,size,clique⟩
      · exact pall C c
  have bound := maxP _ next
  rw [card_insert_of_notMem notin] at bound
  omega

theorem dichotomy (S : Finset V) (k : ℕ) (kp : 0<k) (r : ℝ) :
    (∃ P : Finset (Finset V),Packing G S k P ∧ r≤P.card*k) ∨
    ∃ D⊆S,(D.card:ℝ)≤r ∧ ∀ B⊆S\D,B.card=k → ¬G.IsClique (B:Set V) := by
  obtain ⟨P,good,rest⟩ := pack G S k kp
  by_cases enough : r≤P.card*k
  · exact Or.inl ⟨P,good,enough⟩
  · right
    have size : (P.biUnion id).card=P.card*k := by rw [card_biUnion good.1]; exact sum_const_nat (fun B hb => (good.2 B hb).2.1)
    exact ⟨P.biUnion id,biUnion_subset.mpr (fun B hb => (good.2 B hb).1),
      by rw [size]; push_cast; linarith,rest⟩

#print axioms dichotomy
end TreeCliquePacking
