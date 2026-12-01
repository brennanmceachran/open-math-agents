import contributions.Erdos559.PathBucketAdvance
import contributions.Erdos559.OrderedPathLists

namespace ConstrainedPath
open Finset OrderedBucketEmbedding OrderedPathLists CommonNeighborFixed SteinerBinomialCoupling
theorem embed {N : ℕ} [Nonempty (Fin N)] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : Finset (Finset (Fin N))) (sub : G≤graph X) (n z d k : ℕ) (U L : ℕ → Finset (Fin N))
    (s : ℕ → Fin N) (r η g q : ℝ) (r0 : 0≤r) (gp : 0<g)
    (dis : ∀ j≤z,∀ l≤z,j≠l → Disjoint (U j) (U l))
    (root : (U 0∩L 0).Nonempty)
    (near : ∀ i,i<n → ∀ y∈L i,(graph X).Adj (s i) y)
    (avoid : ∀ i,i+1<n → s (i+1)∉L i)
    (degrees : ∀ i,i+1<n → ∀ y∈L i,∀ j≤z,g≤((U j∩L (i+1)).filter (G.Adj y)).card)
    (multi : ∀ x,((range n).filter (fun i => s i=x)).card≤d)
    (hit : ∀ P : Finset (Finset (Fin N)),(P:Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ a∈P,a.card=2) → P.card*r≤8*η → Good P X r η)
    (cap : k*r≤8*η) (q0 : 0≤q) (rate : q*((2*(d+1):ℕ):ℝ)≤g-16*η*(r*N))
    (budget : ((2*(d+1):ℕ):ℝ)*n<(g-16*η*(r*N))*k) (depth : (n:ℝ)<q^z) :
    ∃ f : Fin n ↪ Fin N,(∀ i,f i∈L i.val) ∧
      ∀ (i : ℕ) (h : i+1<n),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,h⟩) := by
  classical
  let E := eligible G U L
  have past (i : ℕ) (f a : ℕ → Fin N) (eq : ∀ t,t < i → f t=a t) (j : ℕ) : E i f j=E i a j := by
    by_cases zero : i=0
    · simp [E,eligible,zero]
    · simp [E,eligible,zero,eq (i-1) (by omega)]
  have advance (l : ℕ) (ln : l<n) (f : ℕ → Fin N) (b : ℕ → ℕ) (pre : Prefix E z l f b) :
      ∃ j,j≤z ∧ ¬E l f j⊆used f l := by
    have fits (i) (hi : i<l) : f i∈L i := (mem_inter.mp (loc G U L _ _ _ (pre.fits i hi))).2
    by_cases zero : l=0
    · subst l
      refine ⟨0,Nat.zero_le _,?_⟩
      simpa [E,eligible,used] using root.ne_empty
    have nz (i) (hi : i<l) (pos : 0<b i) : i≠0 := by
      rintro rfl
      have o := pre.fits 0 hi
      simp [E,eligible,Nat.ne_of_gt pos] at o
    have room (i j : ℕ) (hi : i≤l) (ne : i≠0) (jz : j≤z) : g≤(E i f j).card := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      simpa [E,eligible] using degrees a (by omega) (f a) (fits a (by omega)) j jz
    apply PathBucketAdvance.advance E U X z l f b pre
      (fun i _ j _ => (loc G U L i f j).trans (inter_subset_left ..)) dis (anchors s f) 2 (d+1) k (by decide) (by omega)
      r η g q r0 hit
    · intro i hi pos
      have ne := nz i hi pos
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      have diff : s (a+1)≠f a := fun eq => avoid a (by omega) (eq ▸ fits a (by omega))
      simp [anchors,diff]
    · intro x
      apply (frequency s f l d x pre.inj ?_)
      exact (card_le_card (filter_subset_filter _ (range_mono ln.le))).trans (multi x)
    · exact cap
    · intro i hi j jlt
      exact common G U L s f X sub i j (nz i hi (by omega)) (near i (by omega))
    · intro i hi j jlt
      exact room i j hi.le (nz i hi (by omega)) (jlt.le.trans (pre.layer i hi))
    · exact q0
    · exact rate
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ln.le) (Nat.cast_nonneg _)).trans_lt budget
    · exact (Nat.cast_le.mpr ln.le).trans_lt depth
    · exact card_pos.mp (Nat.cast_pos.mp (gp.trans_le (room l z le_rfl zero le_rfl)))
  obtain ⟨f,b,done⟩ := OrderedBucketEmbedding.embed E z n past advance
  let emb : Fin n ↪ Fin N := ⟨fun i => f i.val,fun i j eq => Fin.ext (done.inj (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) eq)⟩
  refine ⟨emb,fun i => (mem_inter.mp (loc G U L _ _ _ (done.fits i.val i.isLt))).2,?_⟩
  intro i hi
  have e := done.fits (i+1) hi
  change G.Adj (f i) (f (i+1))
  exact (mem_filter.mp (show f (i+1)∈(U (b (i+1))∩L (i+1)).filter (G.Adj (f i)) by simpa [E,eligible] using e)).2

#print axioms embed
end ConstrainedPath
