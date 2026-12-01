import contributions.Erdos559.InheritanceCoverLaw

namespace InheritanceRectangle
open Finset InheritanceStars InheritanceCoverLaw InheritanceObstructions InheritanceWitnessLaw
open SteinerSampling SteinerBinomialCoupling BinomialLargeCuts
open scoped Classical
variable {N : ℕ}
/-- A family of eligible subgraphs can be chosen after exposing the rectangle.
The number of exposed host atoms costs no union-bound factor. -/
theorem select (A : Bool → Finset (V N)) (dis : Disjoint (A false) (A true)) (r h : ℕ)
    (q : Bool → ℕ) (p M : ℝ) (pp : 0≤p) (p1 : p≤1) (mp : 0≤M)
    (eligible : Finset (Finset (V N)) → Finset (Finset (Finset (V N)))) (pool : Finset (Finset (V N)) → Finset (Lists N))
    (sub : ∀ Y,eligible Y⊆Y.powerset)
    (valid : ∀ Y⊆cross (A false) (A true),Y.card≤h → ∀ J∈eligible Y,∀ L∈pool J,∀ b,L b⊆A b ∧ (L b).card=q b)
    (small : ∀ Y⊆cross (A false) (A true),Y.card≤h → ∀ J∈eligible Y,((pool J).card:ℝ)≤M) :
    let S := allEdges (V N)
    let R := cross (A false) (A true)
    ∃ E⊆S.powerset,(∑ X∈E,wt S X p)≤2^h*((N:ℝ)^2)^r*M^r*p^(r*(q false+q true)) ∧
      ∀ X∈S.powerset\E,(X∩R).card≤h → ∀ J∈eligible (X∩R),∃ B : Finset (V N),B.card<2*r-1 ∧
        ∀ e,obstructs A (pool J) X e → ¬Disjoint (ends e) B := by
  classical
  let S := allEdges (V N)
  let R := cross (A false) (A true)
  let atoms := R.powerset.filter (fun Y => Y.card≤h)
  let events (Y : Finset (Finset (V N))) := (eligible Y).biUnion (fun J => fails A Y (pool J) r)
  let K := (2:ℝ)^h*((N:ℝ)^2)^r*M^r*p^(r*(q false+q true))
  have inc (Y) (X) (hx : X∈events Y) : X∈S.powerset ∧ X∩R=Y := by
    obtain ⟨J,_,hj⟩ := mem_biUnion.mp hx
    obtain ⟨xs,eq,_⟩ := mem_filter.mp hj
    exact ⟨xs,eq⟩
  refine ⟨atoms.biUnion events,biUnion_subset.mpr (fun Y _ X hx => (inc Y X hx).1),?_,?_⟩
  · have bounds (Y) (hy : Y∈atoms) : (∑ X∈events Y,wt S X p)≤K*wt R Y p := by
      obtain ⟨yr,yh⟩ := mem_filter.mp hy
      have ys := mem_powerset.mp yr
      have wp : 0≤wt R Y p := by unfold wt; positivity
      have base := family_union S p pp p1 (eligible Y) (fun J => fails A Y (pool J) r)
        (((N:ℝ)^2)^r*(M^r*(wt R Y p*p^(r*(q false+q true))))) (fun J hj =>
          (mass A dis r Y ys (pool J) q (valid Y ys yh J hj) p pp p1).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (small Y ys yh J hj) _) (by positivity)) (by positivity)))
      have count : (eligible Y).card≤2^h := (card_le_card (sub Y)).trans (by rw [card_powerset]; gcongr <;> norm_num)
      apply base.trans
      calc _ ≤ (2:ℝ)^h*(((N:ℝ)^2)^r*(M^r*(wt R Y p*p^(r*(q false+q true))))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
           _ = _ := by unfold K; ring
    have ds : (atoms:Set (Finset (Finset (V N)))).PairwiseDisjoint events := by
      intro Y _ Z _ ne
      apply disjoint_left.mpr
      intro X h1 h2
      exact ne ((inc Y X h1).2.symm.trans (inc Z X h2).2)
    rw [sum_biUnion ds]
    apply (sum_le_sum bounds).trans
    rw [←mul_sum]
    have rate : 0≤K := by unfold K; positivity
    have sum1 : (∑ Y∈atoms,wt R Y p)≤1 := (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun X _ _ => by unfold wt; positivity)).trans_eq (total R p)
    exact (mul_le_mul_of_nonneg_left sum1 rate).trans_eq (mul_one _)
  · intro X hx smallY J hj
    obtain ⟨xs,skip⟩ := mem_sdiff.mp hx
    by_contra! fail
    exact skip (mem_biUnion.mpr ⟨X∩R,mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_right ..),smallY⟩,
      mem_biUnion.mpr ⟨J,hj,mem_filter.mpr ⟨xs,rfl,fun B hb => by
        obtain ⟨e,eb,ed⟩ := fail B hb
        exact ⟨e,eb,ed⟩⟩⟩⟩)

#print axioms select
end InheritanceRectangle
