import contributions.Erdos559.TreeLayerPacking
import contributions.Erdos559.TreeBlowupDichotomy

namespace TreeLayerDensifier
open Finset TreeBlowupDichotomy
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- The deterministic alternative in Proposition 6.7, stated directly in
terms of the number of rich matching blocks and the permitted deletion size. -/
theorem alternative (M : Finset (Finset V)) (S : Finset V) (r : ℝ) (K n d k q : ℕ)
    (dis : (M:Set (Finset V)).PairwiseDisjoint id) (rp : 0≤r)
    (kp : 0<K) (dp : 0<d) (np : 0<n) (qp : 0<q) (width : (d^2+d)*k≤K)
    (room : 2*(K:ℝ)*(20*n*d^2*q)≤M.card*r)
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (sz : Fintype.card W≤n) (tree : T.IsTree) (deg : ∀ w,T.degree w≤d)
    (absent : ¬∃ f : (W × Fin k) ↪ V,(∀ w,f w∈S) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → G.Adj (f a) (f b)) :
    (∃ Z⊆M,M.card≤2*Z.card ∧ ∀ B∈Z,∃ D⊆B∩S,(D.card:ℝ)≤r ∧
      ∀ A⊆(B∩S)\D,A.card=K → ¬G.IsClique (A:Set V)) ∨
    ∃ P : Fin q → Finset (Finset V),
      (∀ i,(M.card:ℝ)*r≤10*d^2*q*K*(P i).card) ∧
      ((univ.biUnion P):Set (Finset V)).PairwiseDisjoint id ∧
      (∀ i,∀ A∈P i,A.card=K ∧ G.IsClique (A:Set V) ∧ ∃ B∈M,A⊆B∩S) ∧
      ∀ i j,i≠j → Disjoint (P i) (P j) ∧ ∀ A∈P i,∀ B∈P j,¬CompletePair G id ((d^2+d)*k) A B := by
  classical
  rcases TreeLayerPacking.layer G M S K kp dis r rp with good|⟨F,fd,info,count⟩
  · exact Or.inl good
  have kr : (0:ℝ)<K := by exact_mod_cast kp
  have num : 20*n*d^2*q≤F.card := by
    have h : (20*(n:ℝ)*d^2*q)≤F.card := by
      apply le_of_mul_le_mul_left (a:=2*(K:ℝ)) _ (by positivity)
      nlinarith only [count,room]
    exact_mod_cast h
  rcases dichotomy G id F n d k q dp np qp num fd (fun A h => (info A h).2.1)
    (fun A h => width.trans_eq (info A h).1.symm) with embed|⟨P,sets,cross⟩
  · obtain ⟨f,whereF,edges⟩ := embed W T sz tree deg
    apply (absent ⟨f,?_,edges⟩).elim
    intro w
    obtain ⟨A,hA,mem⟩ := whereF w
    obtain ⟨B,_,sub⟩ := (info A hA).2.2
    exact (mem_inter.mp (sub mem)).2
  · right
    refine ⟨P,?_,?_,fun i A ha => info A ((sets i).1 ha),cross⟩
    · intro i
      have h : (F.card:ℝ)≤5*(d:ℝ)^2*q*(P i).card := by exact_mod_cast (sets i).2
      nlinarith only [count,mul_le_mul_of_nonneg_right h kr.le]
    · intro A hA B hB ne
      obtain ⟨i,_,ha⟩ := mem_biUnion.mp hA
      obtain ⟨j,_,hb⟩ := mem_biUnion.mp hB
      exact fd ((sets i).1 ha) ((sets j).1 hb) ne

#print axioms alternative
end TreeLayerDensifier
