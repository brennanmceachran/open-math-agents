import contributions.Erdos559.CycleClosing
import contributions.Erdos559.CycleArmReservation
import contributions.Erdos559.CycleListSlicing

namespace LongCycleLists
open Finset Real SparseRamseySlicing SteinerBinomialCoupling BinomialLargeCuts CycleClosing

def Adjacent (l i j : ℕ) := i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=l) ∨ (j=0 ∧ i+1=l)

theorem embed {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (X : Finset (Finset (Fin N)))
    (sub : G ≤ graph X) (p ε σ d b : ℝ) (pp : 0 < p) (dp : 0 < d) (sp : 0 ≤ σ) (s4 : σ ≤ 1/4)
    (dbl : 2*ε ≤ σ) (gap : σ*p ≤ d/8) (r k t : ℕ) (four : 4 ≤ r) (tp : 0 < t)
    (L : ℕ → Finset (Fin N)) (size : ∀ i,i < 2*(k+1)+t → (2*(k+1)+2)*r≤(L i).card)
    (sliceRoom : ∀ i,i < 2*(k+1)+t → ε*(L i).card ≤ σ*b)
    (pairs : ∀ i,i < 2*(k+1)+t → ∀ j,j < 2*(k+1)+t → Adjacent (2*(k+1)+t) i j →
      RegularPair G p ε (L i) (L j) ∧ d≤(G.edgeDensity (L i) (L j):ℝ))
    (lg : 0 < log N) (enough : 56*log N≤(d/2)*r/4) (br : b ≤ r)
    (reached : b ≤ min (((d/2)*r/4)/(8*p)) ((((d/2)*r/4)/(8*log N))^(k+1)))
    (cut : ∀ S T : Finset (Fin N),((X∩cross S T).card:ℝ)<
      2*p*S.card*T.card+((S.card:ℝ)+T.card+6)*log N)
    (middle : ∀ T : ℕ → Finset (Fin N),(∀ j,j ≤ t → T j⊆L (k+1+j) ∧ b≤(T j).card) →
      (∀ j,j < t → RegularPair G p σ (T j) (T (j+1)) ∧ d/2≤(G.edgeDensity (T j) (T (j+1)):ℝ)) →
      ∃ f : Fin (t+1) ↪ Fin N,(∀ j,f j∈T j.val) ∧
        ∀ (j : ℕ) (hj : j < t),G.Adj (f ⟨j,by omega⟩) (f ⟨j+1,by omega⟩)) :
    ∃ f : Fin (2*(k+1)+t) ↪ Fin N,(∀ i,f i∈L i.val) ∧
      ∀ i : Fin (2*(k+1)+t),G.Adj (f i) (f ⟨(i.val+1)%(2*(k+1)+t),Nat.mod_lt _ (by omega)⟩) := by
  classical
  let h := k+1
  let n := 2*h+t
  obtain ⟨D,rows,apart⟩ := CycleArmReservation.reserve h t r tp L size
  have slice (i j) (hi : i < n) (hj : j < n) (ij : Adjacent n i j)
      (A B : Finset (Fin N)) (sa : A⊆L i) (sb : B⊆L j) (ba : b ≤ A.card) (bb : b ≤ B.card) :
      RegularPair G p σ A B ∧ d/2≤(G.edgeDensity A B:ℝ) := by
    obtain ⟨reg,den⟩ := pairs i hi j hj ij
    obtain ⟨sl,delta⟩ := CycleListSlicing.slice G _ _ A B sa sb p ε σ pp.le (by linarith) dbl
      ((sliceRoom i hi).trans (mul_le_mul_of_nonneg_left ba sp))
      ((sliceRoom j hj).trans (mul_le_mul_of_nonneg_left bb sp)) reg
    exact ⟨sl,by nlinarith only [(neg_le_abs _).trans delta,den,gap,mul_le_mul_of_nonneg_right dbl pp.le,dp]⟩
  have regPair (i j) (hi : i < n) (hj : j < n) (ij : Adjacent n i j) :=
    slice i j hi hj ij _ _ (rows _ hi).1 (rows _ hj).1 (br.trans (Nat.cast_le.mpr (rows _ hi).2)) (br.trans (Nat.cast_le.mpr (rows _ hj).2))
  have bound (c j) (hj : j ≤ k) : idx h t c j < n := by cases c <;> simp [idx,n,h] <;> omega
  have base (c) := regPair 0 (idx h t c 0) (by dsimp [n,h]; omega) (bound c 0 (by omega))
    (by cases c <;> simp [Adjacent,idx,n,h] <;> omega)
  have step (c j) (hj : j < k) := regPair (idx h t c j) (idx h t c (j+1)) (bound c j hj.le) (bound c (j+1) hj)
    (by cases c <;> simp [Adjacent,idx,n,h] <;> omega)
  have success := CycleClosing.close G X sub p σ (d/2) r b pp (by positivity) s4 (by linarith) (by exact_mod_cast four) k t tp D
    (card_pos.mp (by have := (rows 0 (by dsimp [h]; omega)).2; omega))
    (fun i hi => Nat.cast_le.mpr (rows i hi).2) apart (fun c => (base c).1) (fun c => (base c).2)
    (fun c j hj => (step c j hj).1) (fun c j hj => (step c j hj).2) lg enough br reached cut
  have hm (T : ℕ → Finset (Fin N)) (prop : ∀ j,j ≤ t → T j⊆D (h+j) ∧ b≤(T j).card) :
      ∀ j,j ≤ t → T j⊆L (h+j) ∧ b≤(T j).card := by
    intro j hj
    exact ⟨(prop j hj).1.trans (rows _ (by dsimp [h]; omega)).1,(prop j hj).2⟩
  obtain ⟨f,mem,adj⟩ := success (fun T ht => middle T (hm T ht) (fun j hj =>
    slice (h+j) (h+(j+1)) (by dsimp [n,h]; omega) (by dsimp [n,h]; omega) (Or.inl (by omega))
      _ _ ((hm T ht j hj.le).1) ((hm T ht (j+1) hj).1) (ht j hj.le).2 (ht (j+1) hj).2))
  exact ⟨f,fun i => (rows i.val i.isLt).1 (mem i),adj⟩

#print axioms embed
end LongCycleLists
