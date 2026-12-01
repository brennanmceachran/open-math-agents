import contributions.Erdos559.CyclePrefixMap
import contributions.Erdos559.CycleBucketHistory

namespace CyclePackState
open Finset CyclePrefixMap CycleReserve SteinerBinomialCoupling
variable {W : Type*} [DecidableEq W] {N : ℕ}
abbrev Host := Fin N
structure State (H : SimpleGraph W) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : W → Finset (Fin N)) (s : (W → Fin N) → W → Fin N) (U V : Finset (Fin N))
    (τ : ℝ) (D : Finset W) (f : W → Fin N) (R : Finset W) (A B : Finset (Fin N)) : Prop where
  embedding : Embedded H G C D f
  witnesses : R⊆D
  primary : A⊆U
  secondary : B⊆V
  occupied : A∪B=D.image f
  count : B.card≤R.card
  busy : ∀ w∈R,τ≤(A.filter (G.Adj (s f w))).card

theorem step (H : SimpleGraph W) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : Finset (Finset (Fin N))) (sub : G≤graph X) (C : W → Finset (Fin N)) (s : (W → Fin N) → W → Fin N)
    (U V : Finset (Fin N)) (sep : Disjoint U V) (p τ : ℝ) (pp : 0≤p) (cut : Cuts X p)
    (D S R : Finset W) (f : W → Fin N) (A B : Finset (Fin N)) (old : State H G C s U V τ D f R A B)
    (dis : Disjoint D S) (k h : ℕ) (budget : D.card≤k) (kn : k≤N) (scale : 4*p*k≤τ)
    (enough : 36*(N:ℝ)≤p*τ*k) (fib : ∀ a∈R.image (s f),(R.filter (fun v => s f v=a)).card≤3)
    (stable : ∀ g : W → Fin N,(∀ v∈D,g v=f v) → ∀ v∈D∪S,s g v=s f v)
    (P Q : W → Finset (Fin N))
    (pr : ∀ v∈S,P v⊆U) (qr : ∀ v∈S,Q v⊆V) (adj : ∀ v∈S,∀ x∈P v,G.Adj (s f v) x)
    (lp : ∀ v∈S,(h:ℝ)+τ≤(P v).card) (lq : ∀ v∈S,(h:ℝ)+τ≤(Q v).card)
    (legal : ∀ v∈S,∀ x∈P v∪Q v,x∈C v ∧ ∀ u∈D,H.Adj u v → G.Adj (f u) x)
    (one : ∀ L : W → Finset (Fin N),
      (∀ v∈S,(L v).card=h ∧ (L v⊆P v ∨ L v⊆Q v)) →
      ∃ g : W → Fin N,Embedded H G L S g) :
    ∃ f' R' A' B',State H G C s U V τ (D∪S) f' R' A' B' := by
  classical
  have small : A.card≤k := (card_le_card (show A⊆D.image f by rw [←old.occupied]; exact subset_union_left)).trans
    (card_image_le.trans budget)
  obtain ⟨T,ts,L,lists,update⟩ := CycleBucketHistory.extend G sub p τ pp cut A B R S
    (dis.mono_left old.witnesses) (s f) k h small kn scale enough old.count fib old.busy P Q
    (fun v hv => sep.mono (pr v hv) old.secondary) (fun v hv => sep.symm.mono (qr v hv) old.primary) adj lp lq
  have choice (v) (hv : v∈S) : L v⊆P v ∨ L v⊆Q v := by
    have c := (lists v hv).2.2
    by_cases a : v∈T
    · exact Or.inr (by simpa [a] using c)
    · exact Or.inl (by simpa [a] using c)
  obtain ⟨g,new⟩ := one L (fun v hv => ⟨(lists v hv).1,choice v hv⟩)
  have chosen (v) (hv : v∈S) : g v∈P v∪Q v :=
    (choice v hv).elim (fun a => mem_union_left _ (a (new.lists _ hv))) (fun a => mem_union_right _ (a (new.lists _ hv)))
  have fresh : Disjoint (D.image f) (S.image g) := by
    apply disjoint_left.mpr
    intro x oldX newX
    obtain ⟨v,hv,rfl⟩ := mem_image.mp newX
    exact disjoint_left.mp (lists v hv).2.1 (new.lists _ hv) (old.occupied.symm ▸ oldX)
  have base := CyclePrefixMap.extend dis old.embedding
    (show Embedded H G C S g from ⟨new.inj,fun v hv => (legal v hv _ (chosen v hv)).1,new.edges⟩) fresh
    (fun u hu v hv edge => (legal v hv _ (chosen v hv)).2 u hu edge)
  obtain ⟨total,card,busy⟩ := update g new.lists
  have agree := stable (merge S f g) (fun v hv => by simp [merge,disjoint_left.mp dis hv])
  have subR : R∪T⊆D∪S := union_subset_union old.witnesses ts
  refine ⟨merge S f g,R∪T,A∪(S\T).image g,B∪T.image g,base,subR,union_subset old.primary ?_,union_subset old.secondary ?_,?_,card,?_⟩
  · rintro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hv
    have c := (lists v hs).2.2
    rw [if_neg ht] at c
    exact pr v hs (c (new.lists _ hs))
  · rintro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have c := (lists v (ts hv)).2.2
    rw [if_pos hv] at c
    exact qr v (ts hv) (c (new.lists _ (ts hv)))
  · rw [total,old.occupied,image_merge D S f g dis]
  · intro v hv
    rw [agree v (subR hv)]
    exact busy v hv

#print axioms step
end CyclePackState
