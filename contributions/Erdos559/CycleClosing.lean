import contributions.Erdos559.CycleArmGluing
import contributions.Erdos559.TwoRegularArms

namespace CycleClosing
open Finset Real SparseRamseySlicing SteinerBinomialCoupling BinomialLargeCuts
def idx (h t : ℕ) (c : Bool) (j : ℕ) := if c then 2*h+t-(j+1) else j+1

theorem close {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (X : Finset (Finset (Fin N)))
    (sub : G ≤ graph X) (p ε d M b : ℝ) (pp : 0 < p) (dp : 0 < d) (e4 : ε ≤ 1/4) (gap : ε*p ≤ d/4)
    (four : 4 ≤ M) (k t : ℕ) (tp : 0 < t) (D : ℕ → Finset (Fin N)) (root : (D 0).Nonempty)
    (size : ∀ i,i < 2*(k+1)+t → M≤(D i).card)
    (apart : ∀ i,i < 2*(k+1)+t → ∀ j,j < 2*(k+1)+t → i≠j →
      (i ≤ k+1 ∨ k+1+t ≤ i) → Disjoint (D i) (D j))
    (reg0 : ∀ c,RegularPair G p ε (D 0) (D (idx (k+1) t c 0)))
    (den0 : ∀ c,d≤(G.edgeDensity (D 0) (D (idx (k+1) t c 0)):ℝ))
    (reg : ∀ c j,j < k → RegularPair G p ε (D (idx (k+1) t c j)) (D (idx (k+1) t c (j+1))))
    (den : ∀ c j,j < k → d≤(G.edgeDensity (D (idx (k+1) t c j)) (D (idx (k+1) t c (j+1))):ℝ))
    (lg : 0 < log N) (enough : 56*log N ≤ d*M/4) (bM : b ≤ M)
    (reached : b ≤ min ((d*M/4)/(8*p)) (((d*M/4)/(8*log N))^(k+1)))
    (cut : ∀ S T : Finset (Fin N),((X∩cross S T).card:ℝ)<
      2*p*S.card*T.card+((S.card:ℝ)+T.card+6)*log N)
    (middle : ∀ T : ℕ → Finset (Fin N),(∀ j,j ≤ t → T j⊆D (k+1+j) ∧ b≤(T j).card) →
      ∃ f : Fin (t+1) ↪ Fin N,(∀ j,f j∈T j.val) ∧
        ∀ (j : ℕ) (hj : j < t),G.Adj (f ⟨j,by omega⟩) (f ⟨j+1,by omega⟩)) :
    ∃ f : Fin (2*(k+1)+t) ↪ Fin N,(∀ i,f i∈D i.val) ∧
      ∀ i : Fin (2*(k+1)+t),G.Adj (f i) (f ⟨(i.val+1)%(2*(k+1)+t),Nat.mod_lt _ (by omega)⟩) := by
  let h := k+1
  have endR : idx h t true k=h+t := by simp only [idx,if_true]; dsimp [h]; omega
  obtain ⟨a,ar,H,ends⟩ := TwoRegularArms.reach_ends G X sub p ε d M pp dp e4 gap four k
    (D 0) root (fun c j => D (idx h t c j))
    (fun c j hj => size _ (by cases c <;> simp only [h,idx,Bool.false_eq_true,if_false,if_true] <;> omega))
    reg0 den0 reg den lg enough cut
  let T (j : ℕ) := if j=0 then H false else if j=t then H true else D (h+j)
  have spec (j) (hj : j ≤ t) : T j⊆D (h+j) ∧ b≤(T j).card := by
    by_cases zero : j=0
    · subst j
      simpa [T,idx,h] using And.intro (ends false).1 (reached.trans (ends false).2.1)
    by_cases last : j=t
    · subst j
      simpa [T,zero,endR] using And.intro (ends true).1 (reached.trans (ends true).2.1)
    simp only [T,if_neg zero,if_neg last]
    exact ⟨Subset.rfl,bM.trans (size _ (by dsimp [h]; omega))⟩
  obtain ⟨f,mem,adj⟩ := middle T spec
  let m (j : ℕ) := f ⟨min j t,by omega⟩
  have atJ (j) (hj : j ≤ t) : m j=f ⟨j,by omega⟩ := by simp [m,min_eq_left hj]
  have inT (j) (hj : j ≤ t) : m j∈T j := by rw [atJ j hj]; exact mem _
  have ii : Set.InjOn m (range (t+1) : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [atJ i (by omega),atJ j (by omega)] at eq
    exact congrArg Fin.val (f.injective eq)
  obtain ⟨u,u0,ue,ul,ua⟩ := (ends false).2.2 _ (by simpa [T] using inT 0 (Nat.zero_le _))
  obtain ⟨v,v0,ve,vl,va⟩ := (ends true).2.2 _ (by simpa [T,Nat.ne_of_gt tp] using inT t le_rfl)
  apply CycleArmGluing.glue G h t (by dsimp [h]; omega) tp D u v m (v0.trans u0.symm) ue ve
  · intro j hj
    cases j with
    | zero => simpa [u0] using ar
    | succ j => exact ul j (by dsimp [h] at hj; omega)
  · intro j positive hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    exact vl j (by dsimp [h] at hj; omega)
  · exact fun j hj => (spec j hj).1 (inT j hj)
  · exact ua
  · exact va
  · intro j hj
    rw [atJ j hj.le,atJ (j+1) (by omega)]
    exact adj _ hj
  · exact ii
  · intro i hi j hj ne outside
    exact apart i hi j hj ne (by dsimp [h] at outside; omega)

#print axioms close
end CycleClosing
