import contributions.Erdos559.TreeMultipartite

/-! The tree-versus-multipartite dichotomy of Kamčev–Liebenau–Wood–Yepremyan
(Lemma A.4 in Draganić–Petrova), including its stated linear constants. -/
namespace TreeRamseyDichotomy
open Finset TreeMultipartite
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem budget (N n d q : ℕ) (dp : 0 < d) (qp : 0 < q) (np : 0 < n)
    (room : 20*n*d*q ≤ N) :
    q*((d+2)*(N/(5*d*q)+1+(2*(n-1)+1))) ≤ N := by
  let k := 5*d*q
  have kp : 0 < k := by dsimp [k]; positivity
  have low : N/k*k ≤ N := Nat.div_mul_le_self .. 
  have dn : d+2 ≤ 3*d := by omega
  have s : N/k+1+(2*(n-1)+1)=N/k+2*n := by omega
  change q*((d+2)*(N/k+1+(2*(n-1)+1))) ≤ N
  rw [s]
  have a := Nat.mul_le_mul_left (q*(N/k+2*n)) dn
  have b := Nat.mul_le_mul_left 3 low
  have c := Nat.mul_le_mul_left 2 room
  dsimp [k] at *
  nlinarith only [a,b,c,room,low]

theorem dichotomy (U : Finset V) (n d q : ℕ) (dp : 0 < d) (qp : 0 < q) (np : 0 < n)
    (room : 20*n*d*q ≤ U.card) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      Fintype.card W ≤ n → T.IsTree → (∀ a,T.degree a ≤ d) → CopyIn G T U) ∨
    ∃ P : Fin q → Finset V, (∀ i,P i⊆U ∧ U.card ≤ 5*d*q*(P i).card) ∧
      ∀ i j,i≠j → Disjoint (P i) (P j) ∧ ∀ a∈P i,∀ b∈P j,¬G.Adj a b := by
  classical
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  obtain ⟨W,fw,dw,T,dt,ord,tree,degree,absent⟩ := h
  letI : Fintype W := fw
  letI : DecidableEq W := dw
  letI : DecidableRel T.Adj := dt
  let m := U.card/(5*d*q)+1
  obtain ⟨P,ps,edges⟩ := parts G T U (2*(n-1)+1) d m q tree degree (by omega)
    (Nat.succ_pos _) (budget U.card n d q dp qp np room) absent
  refine ⟨P,fun i => ⟨(ps i).1,?_⟩,edges⟩
  have kp : 0 < 5*d*q := by positivity
  have h := Nat.lt_mul_div_succ U.card kp
  exact h.le.trans (Nat.mul_le_mul_left _ (ps i).2)

#print axioms dichotomy
end TreeRamseyDichotomy
