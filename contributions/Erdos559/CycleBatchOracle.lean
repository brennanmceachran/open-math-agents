import contributions.Erdos559.CycleBatchLift

namespace CycleBatchOracle
open Finset Real SparseRamseySlicing SteinerBinomialCoupling CycleBatchLift CyclePrefixMap LongCycleLists
variable {N : ℕ} {W : Type*} [DecidableEq W]

def Cycles (X : Finset (Finset (Fin N))) (p α A γ c ε : ℝ) (ell : ℕ) :=
  ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G ≤ graph X →
  ∀ l : ℕ,ell ≤ l → (l:ℝ)≤c*N → ∀ (L : ℕ → Finset (Fin N)) (s : ℕ → Fin N),
    (∀ i,i < l → α*N*p≤(L i).card ∧ ((L i).card:ℝ)≤A*N*p) →
    (∀ i,i < l → ∀ j,j < l → Adjacent l i j → RegularPair G p ε (L i) (L j) ∧ γ*p≤(G.edgeDensity (L i) (L j):ℝ)) →
    (∀ i,i < l → ∀ y∈L i,(graph X).Adj (s i) y) →
    (∀ x,((range l).filter (fun i => s i=x)).card ≤ 3) →
    ∃ f : Fin l ↪ Fin N,(∀ i,f i∈L i.val) ∧ ∀ i,G.Adj (f i) (f (next i))

theorem batch (H : SimpleGraph W) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : Finset (Finset (Fin N))) (sub : G ≤ graph X) (p α A γ c ε : ℝ) (ell h l : ℕ)
    (all : Cycles X p α A γ c ε ell) (lp : 0 < l) (long : ell ≤ l) (short : (l:ℝ)≤c*N)
    (sz : α*N*p ≤ h ∧ (h:ℝ)≤A*N*p) (S : Finset W) (cycle : Batch H S l)
    (P Q : W → Finset (Fin N)) (s : W → Fin N) (near : ∀ v∈S,∀ x∈P v∪Q v,G.Adj (s v) x)
    (freq : ∀ x,(S.filter (fun v => s v=x)).card ≤ 3)
    (inherit : ∀ (i j : Fin l),Adjacent l i.val j.val → ∀ B D : Finset (Fin N),
      (B⊆P (cycle.label i) ∨ B⊆Q (cycle.label i)) → (D⊆P (cycle.label j) ∨ D⊆Q (cycle.label j)) →
      B.card=h → D.card=h → RegularPair G p ε B D ∧ γ*p≤(G.edgeDensity B D:ℝ))
    (L : W → Finset (Fin N)) (lists : ∀ v∈S,(L v).card=h ∧ (L v⊆P v ∨ L v⊆Q v)) :
    ∃ f : W → Fin N,Embedded H G L S f := by
  classical
  let w := readAt lp cycle.label
  have member (i : ℕ) : w i∈S := cycle.covers.le (mem_image_of_mem _ (mem_univ _))
  have eq (i : ℕ) (lt : i < l) : w i=cycle.label ⟨i,lt⟩ := by simp [w,readAt,Nat.mod_eq_of_lt lt]
  obtain ⟨f,inL,edges⟩ := all G sub l long short (fun i => L (w i)) (fun i => s (w i))
    (fun i _ => by simpa only [(lists _ (member i)).1] using sz)
    (by intro i hi j hj adj
        have ri := lists _ (member i)
        have rj := lists _ (member j)
        rw [eq i hi] at ri
        rw [eq j hj] at rj
        rw [eq i hi,eq j hj]
        exact inherit ⟨i,hi⟩ ⟨j,hj⟩ adj _ _ ri.2 rj.2 ri.1 rj.1)
    (fun i _ y hy => sub (near _ (member i) y ((lists _ (member i)).2.elim (fun q => mem_union_left _ (q hy))
      (fun q => mem_union_right _ (q hy)))))
    (fun x => (frequency lp H S cycle s x).trans (freq x))
  exact lift H G S L l lp cycle f (fun i => by simpa [w,on_range] using inL i) edges

#print axioms batch
end CycleBatchOracle
