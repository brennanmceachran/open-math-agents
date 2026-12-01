import contributions.Erdos559.SteinerSampledRegular
import contributions.Erdos559.SteinerFailureRate

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace SteinerTwentyOne
open Finset SparseRamseySlicing SteinerSampledRegular SteinerSampledHost SteinerSampling
variable {V : Type*} [DecidableEq V]

def qualifies (Y : Finset (Finset V)) (H : SimpleGraph V) (R : Finset V) (s C : ℕ)
    (ρ : ℝ) (B : Finset V) : Prop := ∃ D⊆R∩B, (D.card:ℝ)≤ρ*C ∧
    ∀ W⊆(R∩B)\D, W.card=s → ¬((host Y)\H).IsClique (W:Set V)

noncomputable def avoiding (Y : Finset (Finset V)) (H : SimpleGraph V) (R : Finset V)
    (s C : ℕ) (ρ : ℝ) : Finset (Finset V) := by
  classical
  exact Y.filter (qualifies Y H R s C ρ)

theorem avoiding_subset (Y : Finset (Finset V)) (H : SimpleGraph V) (R : Finset V)
    (s C : ℕ) (ρ : ℝ) : avoiding Y H R s C ρ ⊆ Y := by
  classical
  exact filter_subset (qualifies Y H R s C ρ) Y

theorem avoiding_spec (Y : Finset (Finset V)) (H : SimpleGraph V) (R : Finset V)
    (s C : ℕ) (ρ : ℝ) (B : Finset V) (h : B ∈ avoiding Y H R s C ρ) : qualifies Y H R s C ρ B := by
  classical
  change B∈Y.filter (qualifies Y H R s C ρ) at h
  exact (mem_filter.mp h).2

def ramseyBound (s : ℕ) := max 2 ((21+2*s).choose 21)
noncomputable def density (α : ℝ) (s : ℕ) :=
  (α/32/2-3*(α/3200))/((2:ℝ)^(ramseyBound s+1)*128*((2*s:ℕ):ℝ)^2)

/-- Quantitative high-probability form of Draganić–Petrova's Lemma 5.9.
The event is common to every red/blue coloring and every large vertex set. -/
theorem twenty_one (U : Finset V) (S : Finset (Finset V)) (C s : ℕ) (sp : 0<s)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (ε α ρ p : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1) (pp : 0<p) (p1 : p≤1)
    (loss : 16*ρ≤α/3200*α) (room : 2*(limit ε (ramseyBound s):ℝ)≤α*U.card)
    (blocksize : 16*(limit ε (ramseyBound s):ℝ)≤(α/3200)^2*α*C)
    (host_rate : 20*(C:ℝ)^2 ≤ p*U.card*(scale ε α (ramseyBound s))^2)
    (total_rate : 10*(C:ℝ)^2 ≤ p*U.card) (cell_rate : ((limit ε (ramseyBound s):ℝ)+2)*C^2 ≤ (α/3200)*p*U.card) :
    let T := limit ε (ramseyBound s)
    ∃ E⊆S.powerset, (∑ Y∈E, wt S Y p) ≤ Real.exp (-(U.card:ℝ))+
        ((T:ℝ)+1)*(U.card+1)*(2*Real.exp (-(U.card:ℝ))) ∧
      ∀ Y∈S.powerset\E, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H≤host Y →
      ∀ R⊆U, α*U.card≤R.card → α/32*Y.card≤(avoiding Y H R s C ρ).card →
        ∃ m : ℕ, α*U.card ≤ 2*T*m ∧ ∃ P : Fin 21 → Finset V,
        (∀ i, P i ⊆ R ∧ (P i).card=m) ∧ (∀ i j, i≠j → Disjoint (P i) (P j)) ∧
        ∀ i j, i<j → RegularPair H p ε (P i) (P j) ∧ density α s*p≤(H.edgeDensity (P i) (P j):ℝ) := by
  classical
  obtain ⟨E,sub,h,ok⟩ := regular_tuples U S C 21 (2*s) s (ramseyBound s) c2 cn size inside steiner
    (by omega) (by omega) (le_max_left ..) (le_max_right ..) ε α (α/3200) ρ (α/32) p ep ap a1
    (by positivity) (by linarith) loss (by linarith) pp p1 room blocksize
  refine ⟨E,sub,h.trans (SteinerFailureRate.bound U.card (limit ε (ramseyBound s)) C S.card p (α/3200) (scale ε α (ramseyBound s)) pp.le (by positivity) (by omega)
    (SteinerRegularConstants.design_mass U S C c2 cn size inside steiner) host_rate total_rate cell_rate),?_⟩
  intro Y hy H inst hH R rU large many
  let Z := avoiding Y H R s C ρ
  have zY : Z⊆Y := avoiding_subset Y H R s C ρ 
  have choices (B : Finset V) (hB : B∈Z) : ∃ D⊆R∩B, (D.card:ℝ)≤ρ*C ∧
      ∀ W⊆(R∩B)\D, W.card=s → ¬((host Y)\H).IsClique (W:Set V) :=
    avoiding_spec Y H R s C ρ B hB
  let D (B : Finset V) := if hB : B∈Z then (choices B hB).choose else ∅
  have props (B) (hb : B∈Z) : D B ⊆ R∩B ∧ ((D B).card:ℝ)≤ρ*C ∧
       ∀ W⊆(R∩B)\D B, W.card=s → ¬((host Y)\H).IsClique (W:Set V) := by
    simpa only [D,dif_pos hb] using (choices B hb).choose_spec
  let keep (B : Finset V) := B\D B
  have hit (B) (hb : B∈Z) (A : Finset V) (sub : A⊆R∩keep B) (sa : s≤A.card) :
      ∃ x∈A, ∃ y∈A, H.Adj x y := by
    by_contra! fail
    obtain ⟨W,wa,sz⟩ := exists_subset_card_eq sa
    have ww : W⊆(R∩B)\D B := by
      intro v hv
      obtain ⟨hr,hk⟩ := mem_inter.mp (sub (wa hv))
      obtain ⟨bb,nd⟩ := mem_sdiff.mp hk
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hr,bb⟩,nd⟩
    apply (props B hb).2.2 W ww sz
    intro x hx y hy ne
    refine ⟨⟨ne,B,zY hb,(mem_inter.mp (mem_sdiff.mp (ww hx)).1).2,(mem_inter.mp (mem_sdiff.mp (ww hy)).1).2⟩,?_⟩
    exact fail x (wa hx) y (wa hy)
  obtain ⟨t,_,_,P,Q,sz,pr,sc,lin,dis,pairs⟩ := ok Y hy H hH R rU large Z zY many keep
    (fun B _ => sdiff_subset) (fun B hb => (Nat.cast_le.mpr (card_le_card (show B\keep B⊆D B by
      intro v hv
      obtain ⟨vb,nn⟩ := mem_sdiff.mp hv
      by_contra hd
      exact nn (mem_sdiff.mpr ⟨vb,hd⟩)))).trans (props B hb).2.1) hit
  let f := Q.orderEmbOfFin sz
  exact ⟨_,lin,fun i => P (f i),fun i => ⟨pr _,sc _⟩,
    fun i j ne => dis _ _ (f.injective.ne ne),fun i j lt => pairs _ (Q.orderEmbOfFin_mem sz i) _
      (Q.orderEmbOfFin_mem sz j) (f.strictMono lt)⟩
#print axioms twenty_one
end SteinerTwentyOne
