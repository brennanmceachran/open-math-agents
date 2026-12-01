import contributions.Erdos559.CycleBucketStep

namespace CycleBucketHistory
open Finset CycleReserve SteinerBinomialCoupling
variable {N : ℕ} {X : Finset (Finset (Fin N))} {W : Type*} [DecidableEq W]

/-- Update both occupied buckets and the witnesses for the next cycle. For every
embedding of the current batch into the lists, its images avoid the whole
previous embedding, and the reserve occupancy remains bounded by its witnesses. -/
theorem extend (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (sub : G≤graph X)
    (p τ : ℝ) (p0 : 0≤p) (cut : Cuts X p) (A B : Finset (Fin N))
    (past batch : Finset W) (separate : Disjoint past batch) (anchor : W → Fin N) (k h : ℕ)
    (small : A.card≤k) (kn : k≤N) (scale : 4*p*k≤τ)
    (enough : 36*(N:ℝ)≤p*τ*k) (sc : B.card≤past.card)
    (fib : ∀ a∈past.image anchor,(past.filter (fun v => anchor v=a)).card≤3)
    (busy : ∀ v∈past,τ≤(A.filter (G.Adj (anchor v))).card)
    (P Q : W → Finset (Fin N)) (noB : ∀ v∈batch,Disjoint (P v) B)
    (noA : ∀ v∈batch,Disjoint (Q v) A)
    (adj : ∀ v∈batch,∀ x∈P v,G.Adj (anchor v) x)
    (lp : ∀ v∈batch,(h:ℝ)+τ≤(P v).card)
    (lq : ∀ v∈batch,(h:ℝ)+τ≤(Q v).card) :
    ∃ R⊆batch,∃ L : W → Finset (Fin N),
      (∀ v∈batch,(L v).card=h ∧ Disjoint (L v) (A∪B) ∧
        (if v∈R then L v⊆Q v else L v⊆P v)) ∧
      ∀ f : W → Fin N,(∀ v∈batch,f v∈L v) →
        let A' := A∪(batch\R).image f
        let B' := B∪R.image f
        A'∪B'=A∪B∪batch.image f ∧ B'.card≤(past∪R).card ∧
          ∀ v∈past∪R,τ≤(A'.filter (G.Adj (anchor v))).card := by
  classical
  obtain ⟨R,rsub,L,lists,busy'⟩ := CycleBucketStep.lists G sub p τ p0 cut A B past batch anchor k h
    small kn scale enough sc fib busy P Q adj lp lq
  refine ⟨R,rsub,L,?_,?_⟩
  · intro v hv
    obtain ⟨sz,inc⟩ := lists v hv
    refine ⟨sz,?_,?_⟩
    · apply disjoint_left.mpr
      intro x hx old
      by_cases hr : v∈R
      · rw [if_pos hr] at inc
        obtain ⟨xq,fresh⟩ := mem_sdiff.mp (inc hx)
        exact (mem_union.mp old).elim (disjoint_left.mp (noA v hv) xq) fresh
      · rw [if_neg hr] at inc
        obtain ⟨xp,fresh⟩ := mem_sdiff.mp (inc hx)
        exact (mem_union.mp old).elim fresh (disjoint_left.mp (noB v hv) xp)
    · split_ifs with hr
      · rw [if_pos hr] at inc
        exact inc.trans sdiff_subset
      · rw [if_neg hr] at inc
        exact inc.trans sdiff_subset
  · intro f _hf
    dsimp only
    have all : (batch\R).image f ∪ R.image f=batch.image f := by
      rw [←image_union,sdiff_union_of_subset rsub]
    refine ⟨by rw [←all]; ac_rfl,?_,?_⟩
    · rw [card_union_of_disjoint (separate.mono_right rsub)]
      exact (card_union_le ..).trans (Nat.add_le_add sc card_image_le)
    · intro v hv
      have low := (mem_union.mp hv).elim (busy v) (busy' v)
      exact low.trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_union_left ..))))

#print axioms extend
end CycleBucketHistory
