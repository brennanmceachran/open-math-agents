import contributions.Erdos559.TreeBlueLift
import contributions.Erdos559.TreeRamseyDichotomy

/-! The colored clique-fiber dichotomy of Draganić–Petrova, Theorem 6.6. -/
namespace TreeBlowupDichotomy
open Finset TreeBags TreeMultipartite
variable {V I : Type*} [DecidableEq V] [DecidableEq I] (G : SimpleGraph V)
variable (fiber : I → Finset V)

def CompletePair (s : ℕ) (i j : I) :=
  ∃ A⊆fiber i,∃ B⊆fiber j,s≤A.card ∧ s≤B.card ∧ ∀ a∈A,∀ b∈B,G.Adj a b

def aux (s : ℕ) : SimpleGraph I where
  Adj i j := i≠j ∧ CompletePair G fiber s i j
  symm := ⟨fun _ _ ⟨ne,A,ai,B,bj,al,bl,e⟩ =>
    ⟨ne.symm,B,bj,A,ai,bl,al,fun b hb a ha => (e a ha b hb).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (s : ℕ) : DecidableRel (aux G fiber s).Adj := Classical.decRel _

theorem dichotomy (U : Finset I) (n d k q : ℕ) (dp : 0<d) (np : 0<n) (qp : 0<q)
    (room : 20*n*d^2*q≤U.card)
    (dis : (U:Set I).PairwiseDisjoint fiber) (clique : ∀ i∈U,(fiber i:Set V).Pairwise G.Adj)
    (big : ∀ i∈U,(d^2+d)*k≤(fiber i).card) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      Fintype.card W≤n → T.IsTree → (∀ x,T.degree x≤d) →
      ∃ f : (W × Fin k) ↪ V,(∀ w,∃ i∈U,f w∈fiber i) ∧
        ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → G.Adj (f a) (f b)) ∨
    ∃ P : Fin q → Finset I, (∀ i,P i⊆U ∧ U.card≤5*d^2*q*(P i).card) ∧
      ∀ i j,i≠j → Disjoint (P i) (P j) ∧
        ∀ a∈P i,∀ b∈P j,¬CompletePair G fiber ((d^2+d)*k) a b := by
  classical
  let s := (d^2+d)*k
  let H := aux G fiber s
  rcases TreeRamseyDichotomy.dichotomy H U n (d^2) q (by positivity) qp np room with blue|red
  · left
    intro W fw dw T dt size tree degree
    let root := tree.connected.nonempty.some
    let F := short T tree root
    have card : Fintype.card (Node T root)≤n := (Fintype.card_subtype_le _).trans size
    obtain ⟨g,gU,edges⟩ := blue (Node T root) F card (short_tree T tree root)
      (TreeBagSize.short_degree T tree root d dp degree)
    obtain ⟨f,mem,adj⟩ := TreeBlueLift.lift T tree root G d k dp degree (fun i => fiber (g i))
      (fun _ _ ne => dis (gU _) (gU _) (g.injective.ne ne)) (fun i => clique _ (gU i))
      (fun i => big _ (gU i)) (fun i ne => (edges _ _ (link T tree root i ne)).2)
    exact ⟨f,fun w => ⟨_,gU _,mem w⟩,adj⟩
  · obtain ⟨P,sets,cross⟩ := red
    right
    refine ⟨P,sets,?_⟩
    intro i j ne
    obtain ⟨sep,none⟩ := cross i j ne
    exact ⟨sep,fun a ha b hb h => none a ha b hb ⟨fun eq => disjoint_left.mp sep ha (eq ▸ hb),h⟩⟩

#print axioms dichotomy
end TreeBlowupDichotomy
