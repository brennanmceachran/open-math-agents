import contributions.Erdos559.CycleAnchorMap
import contributions.Erdos559.CyclePackState
import contributions.Erdos559.CycleBatchOracle

namespace SequentialCycles
open Finset CyclePackState CyclePrefixMap CycleReserve CycleAnchorMap CycleBatchOracle CycleBatchLift
open SteinerBinomialCoupling SparseRamseySlicing LongCycleLists
variable {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ} [Nonempty (Fin N)]

theorem embed (H : SimpleGraph W) [DecidableRel H.Adj] (deg : ∀ v,H.degree v ≤ 3)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (X : Finset (Finset (Fin N))) (sub : G ≤ graph X)
    (p α A γ c ε τ : ℝ) (ell k h : ℕ) (pp : 0 ≤ p) (cut : Cuts X p) (all : Cycles X p α A γ c ε ell)
    (kn : k ≤ N) (scale : 4*p*k ≤ τ) (enough : 36*(N:ℝ)≤p*τ*k) (sz : α*N*p ≤ h ∧ (h:ℝ)≤A*N*p)
    (U V : Finset (Fin N)) (sep : Disjoint U V) (C : W → Finset (Fin N)) (prev : W → Option W) (ext : W → Fin N)
    (out : ∀ v,prev v=none → ext v∉U∪V) (reps : ∀ x,(univ.filter (fun v => prev v=none ∧ ext v=x)).card ≤ 3)
    (D S : ℕ → Finset W) (len : ℕ → ℕ) (t : ℕ) (base : D 0=∅)
    (dis : ∀ i,i < t → Disjoint (D i) (S i)) (succ : ∀ i,i < t → D (i+1)=D i∪S i)
    (budget : ∀ i,i < t → (D i).card ≤ k)
    (cycles : ∀ i,i < t → Batch H (S i) (len i))
    (length : ∀ i,i < t → 0 < len i ∧ ell ≤ len i ∧ (len i:ℝ)≤c*N)
    (parents : ∀ i,i < t → ∀ v∈D i∪S i,∀ u,prev v=some u → u∈D i ∧ H.Adj u v)
    (prepare : ∀ i (hi : i < t),∀ f : W → Fin N,Embedded H G C (D i) f → (D i).image f⊆U∪V →
      ∃ P Q : W → Finset (Fin N),
      (∀ v∈S i,P v⊆U ∧ Q v⊆V ∧ (h:ℝ)+τ≤(P v).card ∧ (h:ℝ)+τ≤(Q v).card) ∧
      (∀ v∈S i,∀ x∈P v∪Q v,G.Adj (anchor prev ext f v) x ∧ x∈C v ∧ ∀ u∈D i,H.Adj u v → G.Adj (f u) x) ∧
      ∀ (j l : Fin (len i)),Adjacent (len i) j.val l.val → ∀ Y Z : Finset (Fin N),
        (Y⊆P ((cycles i hi).label j) ∨ Y⊆Q ((cycles i hi).label j)) →
        (Z⊆P ((cycles i hi).label l) ∨ Z⊆Q ((cycles i hi).label l)) →
        Y.card=h → Z.card=h → RegularPair G p ε Y Z ∧ γ*p≤(G.edgeDensity Y Z:ℝ)) :
    ∃ f : W → Fin N,Embedded H G C (D t) f := by
  classical
  let s := anchor prev ext
  have run (i) (lim : i ≤ t) : ∃ f R A B,State H G C s U V τ (D i) f R A B := by
    induction i with
    | zero =>
      rw [base]
      exact ⟨fun _ => Classical.arbitrary (Fin N),∅,∅,∅,⟨by simp,by simp,by simp⟩,
        Subset.rfl,empty_subset _,empty_subset _,by simp,le_rfl,by simp⟩
    | succ i ih =>
      have it : i < t := by omega
      obtain ⟨f,R,A0,B0,old⟩ := ih (by omega)
      have use : (D i).image f⊆U∪V := old.occupied ▸ union_subset_union old.primary old.secondary
      obtain ⟨P,Q,sets,legal,inherit⟩ := prepare i it f old.embedding use
      have freq (I : Finset W) (subI : I⊆D i∪S i) (x : Fin N) :
          (I.filter (fun v => s f v=x)).card ≤ 3 :=
        CycleAnchorMap.frequency H (D i) I (U∪V) f ext prev 3 deg old.embedding.inj
          (fun u hu => use (mem_image_of_mem f hu)) (fun v hv => parents i it v (subI hv))
          (fun v _ => out v) (fun y => (card_le_card (filter_subset_filter _ (subset_univ I))).trans (reps y)) x
      rw [succ i it]
      apply CyclePackState.step H G X sub C s U V sep p τ pp cut (D i) (S i) R f A0 B0 old
        (dis i it) k h (budget i it) kn scale enough
        (fun x _ => freq R (old.witnesses.trans subset_union_left) x)
        (fun g eq => CycleAnchorMap.stable prev ext f g _ _ (fun v hv u vprev => (parents i it v hv u vprev).1) eq)
        P Q (fun v hv => (sets v hv).1) (fun v hv => (sets v hv).2.1)
        (fun v hv x px => (legal v hv x (mem_union_left _ px)).1)
        (fun v hv => (sets v hv).2.2.1) (fun v hv => (sets v hv).2.2.2)
        (fun v hv x hx => (legal v hv x hx).2)
      exact batch H G X sub p α A γ c ε ell h _ all (length i it).1 (length i it).2.1 (length i it).2.2
        sz _ (cycles i it) P Q (s f) (fun v hv x hx => (legal v hv x hx).1)
        (freq _ subset_union_right) inherit
  obtain ⟨f,_,_,_,state⟩ := run t le_rfl
  exact ⟨f,state.embedding⟩

#print axioms embed
end SequentialCycles
