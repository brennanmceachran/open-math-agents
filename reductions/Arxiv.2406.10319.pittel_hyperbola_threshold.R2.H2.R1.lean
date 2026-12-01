import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2
import Mathlib

/-! Extremal stable ranks, interior gaps, and an unconditional sparse-market bound. -/
open Filter MeasureTheory ProbabilityTheory StableMarriage Arxiv.«2406.10319»
open scoped Topology
namespace OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2_H2_R1



theorem gap_iff_consecutive (S : Finset ℝ) {t ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((∃ l ∈ S, l ≤ t) ∧ (∃ u ∈ S, t ≤ u) ∧ ∀ q ∈ S, ρ < |q-t|) ↔
    ∃ l ∈ S, ∃ u ∈ S, l + ρ < t ∧ t + ρ < u ∧ ∀ q ∈ S, q ≤ l ∨ u ≤ q := by
  classical
  constructor
  · rintro ⟨⟨l,hl,hlt⟩, ⟨u,hu,htu⟩, miss⟩
    let L := S.filter (· ≤ t)
    let U := S.filter (t ≤ ·)
    have hL : L.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl,hlt⟩⟩
    have hU : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu,htu⟩⟩
    have hmax := Finset.mem_filter.mp (L.max'_mem hL)
    have hmin := Finset.mem_filter.mp (U.min'_mem hU)
    refine ⟨_, hmax.1, _, hmin.1, ?_, ?_, ?_⟩
    · have h := miss _ hmax.1
      rw [abs_of_nonpos (sub_nonpos.mpr hmax.2)] at h
      linarith
    · have h := miss _ hmin.1
      rw [abs_of_nonneg (sub_nonneg.mpr hmin.2)] at h
      linarith
    · intro q hq
      rcases le_total q t with h|h
      · exact Or.inl (Finset.le_max' L q (Finset.mem_filter.mpr ⟨hq,h⟩))
      · exact Or.inr (Finset.min'_le U q (Finset.mem_filter.mpr ⟨hq,h⟩))
  · rintro ⟨l,hl,u,hu,hlt,htu,adj⟩
    refine ⟨⟨l,hl,by linarith⟩,⟨u,hu,by linarith⟩,?_⟩
    intro q hq
    rcases adj q hq with h|h
    · rw [abs_of_nonpos (by linarith : q-t ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ q-t)]
      linarith


/-- Any finite sequence crossing t in steps of size at most 2ρ visits the closed
ρ-neighborhood of t. The sequence may backtrack. -/
theorem crossing (q : ℕ → ℝ) (N : ℕ) {t ρ : ℝ} (hρ : 0 ≤ ρ)
    (hleft : q 0 ≤ t) (hright : t ≤ q N)
    (step : ∀ i < N, |q (i+1) - q i| ≤ 2*ρ) :
    ∃ i ≤ N, |q i-t| ≤ ρ := by
  induction N with
  | zero =>
    exact ⟨0, le_rfl, by rw [le_antisymm hleft hright, sub_self, abs_zero]; exact hρ⟩
  | succ N ih =>
    by_cases h : t ≤ q N
    · obtain ⟨i,hi,hit⟩ := ih h (fun i hi => step i (Nat.lt_succ_of_lt hi))
      exact ⟨i, Nat.le_succ_of_le hi, hit⟩
    · have hl := lt_of_not_ge h
      have hb := (abs_le.mp (step N (Nat.lt_succ_self N))).2
      by_cases hnear : t-q N ≤ ρ
      · exact ⟨N, Nat.le_succ _, by rw [abs_of_neg (sub_neg.mpr hl)]; linarith⟩
      · exact ⟨N+1, le_rfl, by rw [abs_of_nonneg (sub_nonneg.mpr hright)]; linarith⟩

/-- A missing target in a bracketed rank set forces a jump larger than twice its
tolerance along every path of attained ranks straddling the target. -/
theorem large_jump {S : Set ℝ} {t ρ : ℝ} (hρ : 0 ≤ ρ)
    (miss : ∀ x ∈ S, ρ < |x-t|) (q : ℕ → ℝ) (N : ℕ)
    (inside : ∀ i ≤ N, q i ∈ S) (hl : q 0 ≤ t) (hu : t ≤ q N) :
    ∃ i < N, 2*ρ < |q (i+1)-q i| := by
  by_contra! h
  obtain ⟨i,hi,hnear⟩ := crossing q N hρ hl hu h
  exact (miss _ (inside i hi)).not_ge hnear

theorem sparse_uniform (ε : ℝ) (he : ε ≤ 1/4) :
  let arc {n : ℕ} (p : unitInterval) (ε : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∀ t ∈ Set.Icc (2/3 : ℝ) (3/2), ∃ M, IsPartialStable ω.1 ω.2 M ∧
    |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ) * (n : ℝ)^3) - t| ≤ ε}
  Tendsto (fun n : ℕ => ⨆ p : {p : unitInterval // (n:ℝ)*p ≤ 1}, marketLaw n p.1 (arc p.1 ε)) atTop (𝓝 0) := by
  classical
  let bit (b : Bool) : ℝ := if b then 1 else 0

  let edges {n : ℕ} (A : Admissibility n) : ℝ := ∑ e, bit (A e)

  have rank_le_edges {n : ℕ} (P : Profile n) (A : Admissibility n) (M : PartialMatching n)
      (had : ∀ e ∈ M.pairs, A e) : (totalWifeRank P A M : ℝ) ≤ edges A := by
    classical
    let row (m : Fin n) := Finset.univ.filter fun w => A (m,w) = true
    have hrow (e : Fin n × Fin n) (he : e ∈ M.pairs) : wifeRank P A e.1 e.2 ≤ (row e.1).card := by
      unfold wifeRank
      let s := Finset.univ.filter fun v => A (e.1,v) = true ∧ P.manRank e.1 v < P.manRank e.1 e.2
      have hnot : e.2 ∉ s := by simp [s]
      have hsub : insert e.2 s ⊆ row e.1 := by
        intro w hw
        rcases Finset.mem_insert.mp hw with h|h
        · subst w
          simpa [row] using had e he
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      simpa [s, Finset.card_insert_of_notMem hnot, Nat.add_comm] using Finset.card_le_card hsub
    have htotal : totalWifeRank P A M ≤ ∑ m, (row m).card := by
      calc
        _ ≤ ∑ e ∈ M.pairs, (row e.1).card := Finset.sum_le_sum hrow
        _ = ∑ m ∈ M.pairs.image Prod.fst, (row m).card := (Finset.sum_image (f := fun m => (row m).card) M.left_inj).symm
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hid : edges A = ((∑ m, (row m).card : ℕ) : ℝ) := by
      simp only [edges, Fintype.sum_prod_type, row, Finset.card_filter, bit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hid]
    exact_mod_cast htotal

  have one_lp (p : unitInterval) : MemLp bit 2 (bernoulliMeasure true false p) := by
    apply MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    filter_upwards with b
    cases b <;> norm_num [bit]

  have one_mean (p : unitInterval) : ∫ b, bit b ∂bernoulliMeasure true false p = (p:ℝ) := by
    simp [integral_bernoulliMeasure, bit]

  have one_var (p : unitInterval) : variance bit (bernoulliMeasure true false p) = (p:ℝ)*(1-p) := by
    rw [variance_eq_sub (one_lp p), one_mean, integral_bernoulliMeasure]
    simp [bit]; ring

  have edges_mean (n : ℕ) (p : unitInterval) :
      ∫ A, edges A ∂Admissibility.law n p = (n:ℝ)^2*p := by
    unfold edges Admissibility.law
    rw [integral_finsetSum]
    · simp_rw [integral_comp_eval (μ := fun _ : Fin n × Fin n => bernoulliMeasure true false p) (one_lp p).1, one_mean]
      simp [pow_two, mul_assoc]
    · intro e _
      exact ((one_lp p).comp_measurePreserving (measurePreserving_eval _ e)).integrable (by norm_num)

  have edges_variance (n : ℕ) (p : unitInterval) :
      variance (@edges n) (Admissibility.law n p) = (n:ℝ)^2*p*(1-p) := by
    have he : @edges n = ∑ e : Fin n × Fin n, fun A : Admissibility n => bit (A e) := by
      funext A
      simp [edges, Finset.sum_apply]
    rw [he]
    rw [Admissibility.law, variance_sum_pi (X := fun _ : Fin n × Fin n => bit) (fun _ => one_lp p)]
    simp [one_var, pow_two, mul_assoc]

  let arc {n : ℕ} (p : unitInterval) (ε : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | ∀ t ∈ Set.Icc (2/3 : ℝ) (3/2), ∃ M, IsPartialStable ω.1 ω.2 M ∧
      |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ) * (n : ℝ)^3) - t| ≤ ε}

  have sparse_tail (n : ℕ) (hn : 0 < n) (p : unitInterval) (ε g : ℝ) (hg : 0 < g)
      (hgap : Real.sqrt ((n : ℝ)*p) + g ≤ 3/2 - ε) :
      ((uniformProfile n).toMeasure.prod (Admissibility.law n p)) (arc p ε) ≤
        ENNReal.ofReal (1 / ((n : ℝ)*g^2)) := by
    by_cases hp : (p : ℝ) = 0
    · have h : arc (n := n) p ε = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        obtain ⟨M, _, hm⟩ := hω (3/2) (by constructor <;> norm_num)
        rw [hp] at hm hgap
        norm_num at hm hgap
        linarith
      simp [h]
    have hp' : 0 < (p:ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let x := Real.sqrt ((n:ℝ)*p)
    have hx : 0 < x := Real.sqrt_pos.2 (mul_pos hn' hp')
    have hx2 : x^2 = (n:ℝ)*p := Real.sq_sqrt (by positivity)
    have hscale : Real.sqrt ((p:ℝ)*(n:ℝ)^3) = n*x := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hn' hx)).2
      calc n*x*(n*x) = (n:ℝ)^2*x^2 := by ring
           _ = _ := by rw [hx2]; ring
    let μ := Admissibility.law n p
    let X := @edges n
    let D := (n:ℝ)*x*g
    have hD : 0 < D := mul_pos (mul_pos hn' hx) hg
    have hmean : ∫ A, X A ∂μ = (n:ℝ)*x^2 := by
      rw [hx2, edges_mean]; ring
    have hsub : arc (n := n) p ε ⊆ Set.univ ×ˢ {A | D ≤ |X A - ∫ B, X B ∂μ|} := by
      intro ⟨P,A⟩ hω
      obtain ⟨M, hM, hm⟩ := hω (3/2) (by constructor <;> norm_num)
      rw [hscale] at hm
      have hr : (3/2-ε)*((n:ℝ)*x) ≤ (totalWifeRank P A M : ℝ) := by
        apply (le_div_iff₀ (mul_pos hn' hx)).mp
        linarith [(abs_le.mp hm).1]
      have he : (totalWifeRank P A M : ℝ) ≤ X A := rank_le_edges P A M hM.1
      refine ⟨Set.mem_univ _, ?_⟩
      change D ≤ |X A - ∫ B, X B ∂μ|
      rw [hmean]
      apply le_trans _ (le_abs_self _)
      have h := mul_le_mul_of_nonneg_right hgap (mul_pos hn' hx).le
      change (n:ℝ)*x*g ≤ _
      change (x+g)*((n:ℝ)*x) ≤ _ at h
      linarith only [show (n:ℝ)*x^2 + (n:ℝ)*x*g = (x+g)*((n:ℝ)*x) by ring, h, hr, he]
    have hLp : MemLp X 2 μ := by
      apply memLp_finsetSum (f := fun (e : Fin n × Fin n) (A : Admissibility n) => bit (A e)) _ (fun e _ => ?_)
      exact (one_lp p).comp_measurePreserving (measurePreserving_eval _ e)
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
    refine (meas_ge_le_variance_div_sq hLp hD).trans (ENNReal.ofReal_le_ofReal ?_)
    change variance (@edges n) (Admissibility.law n p) / ((n:ℝ)*x*g)^2 ≤ _
    rw [edges_variance]
    have hcancel : (n:ℝ)^2*(p:ℝ) = n*x^2 := by rw [hx2]; ring
    rw [hcancel]
    calc
      _ = (1-(p:ℝ))/((n:ℝ)*g^2) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

  let g : ℝ := 1/4
  have hg : 0 < g := by norm_num [g]
  have ht := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
    (tendsto_const_div_atTop_nhds_zero_nat (1/g^2))
  rw [ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply iSup_le
    intro p
    have hs := Real.sqrt_le_sqrt p.2
    have hh : Real.sqrt ((n:ℝ)*p.1)+g ≤ 3/2-ε := by rw [Real.sqrt_one] at hs; dsimp [g]; linarith
    have hb := sparse_tail n hn p.1 ε g hg hh
    change _ ≤ ENNReal.ofReal ((1/g^2) / (n:ℝ))
    rw [div_div, mul_comm (g^2)]
    exact hb

-- A threshold for the two extremal ranks. The lower estimate only needs np > 1.
def H1 : Prop :=
  let ranks (n : ℕ) (p : unitInterval) (ω : Profile n × Admissibility n) : Set ℝ :=
    {q | ∃ M, IsPartialStable ω.1 ω.2 M ∧ q =
      (totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p:ℝ)*(n:ℝ)^3)}
  let bracket (n : ℕ) (p : unitInterval) (η : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | (∃ l ∈ ranks n p ω, l ≤ 2/3 + η) ∧ (∃ u ∈ ranks n p ω, 3/2 - η ≤ u)}
  ∃ a : ℕ → Set.Ioo (0 : ℝ) 1,
    let d (n : ℕ) := min (a n : ℝ) (1-(a n : ℝ))
    (∀ᶠ n : ℕ in atTop, (9/4:ℝ)*(Real.log n)^2/n < (a n : ℝ)) ∧
    ∀ δ ∈ Set.Ioo (0:ℝ) 1,
      (∀ η > (0:ℝ), Tendsto (fun n : ℕ =>
        ⨆ p : {p : unitInterval // (a n : ℝ)+δ*d n ≤ (p:ℝ)},
          marketLaw n p.1 (bracket n p.1 η)ᶜ) atTop (𝓝 0)) ∧
      ∃ η > (0:ℝ), Tendsto (fun n : ℕ =>
        ⨆ p : {p : unitInterval // (p:ℝ) ≤ (a n : ℝ)-δ*d n ∧ 1 < (n:ℝ)*p},
          marketLaw n p.1 (bracket n p.1 η)) atTop (𝓝 0)

-- Gaps in the attained ranks inside their own span, above the logarithmic density floor.
def H2 : Prop :=
  let ranks (n : ℕ) (p : unitInterval) (ω : Profile n × Admissibility n) : Set ℝ :=
    {q | ∃ M, IsPartialStable ω.1 ω.2 M ∧ q =
      (totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p:ℝ)*(n:ℝ)^3)}
  let gap (n : ℕ) (p : unitInterval) (ρ : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | ∃ t ∈ Set.Icc (2/3 : ℝ) (3/2), (∃ l ∈ ranks n p ω, l ≤ t) ∧
      (∃ u ∈ ranks n p ω, t ≤ u) ∧ ∀ q ∈ ranks n p ω, ρ < |q-t|}
  ∀ ρ > (0:ℝ), Tendsto (fun n : ℕ =>
    ⨆ p : {p : unitInterval // (9/4:ℝ)*(Real.log n)^2/n < (p:ℝ)},
      marketLaw n p.1 (gap n p.1 ρ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2.H2 := by
  classical
  let ranks (n : ℕ) (p : unitInterval) (ω : Profile n × Admissibility n) : Set ℝ :=
    {q | ∃ M, IsPartialStable ω.1 ω.2 M ∧ q =
      (totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p:ℝ)*(n:ℝ)^3)}
  let bracket (n : ℕ) (p : unitInterval) (η : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | (∃ l ∈ ranks n p ω, l ≤ 2/3 + η) ∧ (∃ u ∈ ranks n p ω, 3/2 - η ≤ u)}
  let gap (n : ℕ) (p : unitInterval) (ρ : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | ∃ t ∈ Set.Icc (2/3 : ℝ) (3/2), (∃ l ∈ ranks n p ω, l ≤ t) ∧
      (∃ u ∈ ranks n p ω, t ≤ u) ∧ ∀ q ∈ ranks n p ω, ρ < |q-t|}
  let hit (n : ℕ) (p : unitInterval) (t ρ : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | ∃ M, IsPartialStable ω.1 ω.2 M ∧
      |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p:ℝ)*(n:ℝ)^3) - t| ≤ ρ}
  let arc (n : ℕ) (p : unitInterval) (ε : ℝ) : Set (Profile n × Admissibility n) :=
    {ω | ∀ t ∈ Set.Icc (2/3:ℝ) (3/2), ω ∈ hit n p t ε}
  intro hExt hGap
  obtain ⟨a, ha, h⟩ := hExt
  refine ⟨a, ha, ?_⟩
  intro δ hδ
  obtain ⟨hUpper, η, hη, hLower⟩ := h δ hδ
  let d (n : ℕ) := min (a n : ℝ) (1-(a n : ℝ))
  let U (n : ℕ) := {p : unitInterval // (a n : ℝ)+δ*d n ≤ (p:ℝ)}
  let V (n : ℕ) := {p : unitInterval // (9/4:ℝ)*(Real.log n)^2/n < (p:ℝ)}
  let L (n : ℕ) := {p : unitInterval // (p:ℝ) ≤ (a n : ℝ)-δ*d n}
  let D (n : ℕ) := {p : unitInterval // (p:ℝ) ≤ (a n : ℝ)-δ*d n ∧ 1 < (n:ℝ)*p}
  let S (n : ℕ) := {p : unitInterval // (n:ℝ)*p ≤ 1}
  constructor
  · intro t ht ρ hρ
    have h1 : Tendsto (fun n => ⨆ p : U n, marketLaw n p.1 (bracket n p.1 ρ)ᶜ) atTop (𝓝 0) :=
      hUpper ρ hρ
    have h2 : Tendsto (fun n => ⨆ p : V n, marketLaw n p.1 (gap n p.1 ρ)) atTop (𝓝 0) :=
      hGap ρ hρ
    have hs := h1.add h2
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [ha] with n hn
    refine iSup_le fun (p : U n) => ?_
    have hd : 0 ≤ d n := le_min (a n).2.1.le (sub_nonneg.mpr (a n).2.2.le)
    let v : V n := ⟨p.1, hn.trans_le ((le_add_of_nonneg_right (mul_nonneg hδ.1.le hd)).trans p.2)⟩
    have sub : (hit n p.1 t ρ)ᶜ ⊆ (bracket n p.1 ρ)ᶜ ∪ gap n p.1 ρ := by
      intro ω hmiss
      by_cases hb : ω ∈ bracket n p.1 ρ
      · right
        obtain ⟨⟨l, hl, hlo⟩, ⟨u, hu, hup⟩⟩ := hb
        have far (q : ℝ) (hq : q ∈ ranks n p.1 ω) : ρ < |q-t| := by
          obtain ⟨M, hM, rfl⟩ := hq
          exact lt_of_not_ge fun hh => hmiss ⟨M,hM,hh⟩
        refine ⟨t, ht, ⟨l,hl,?_⟩, ⟨u,hu,?_⟩, far⟩
        · by_contra! hn
          have hh := far l hl
          rw [abs_of_pos (sub_pos.mpr hn)] at hh
          linarith [ht.1]
        · by_contra! hn
          have hh := far u hu
          rw [abs_of_neg (sub_neg.mpr hn)] at hh
          linarith [ht.2]
      · exact Or.inl hb
    exact (measure_mono sub).trans ((measure_union_le _ _).trans
      (add_le_add (le_iSup (fun u : U n => marketLaw n u.1 (bracket n u.1 ρ)ᶜ) p)
        (le_iSup (fun v : V n => marketLaw n v.1 (gap n v.1 ρ)) v)))
  · let ε : ℝ := min η (1/4)
    have hε : 0 < ε := lt_min hη (by norm_num)
    have hsmall : Tendsto (fun n => ⨆ p : S n, marketLaw n p.1 (arc n p.1 ε)) atTop (𝓝 0) :=
      sparse_uniform ε (min_le_right _ _)
    have hlarge : Tendsto (fun n => ⨆ p : D n, marketLaw n p.1 (bracket n p.1 η)) atTop (𝓝 0) :=
      hLower
    have hs := hsmall.add hlarge
    rw [add_zero] at hs
    refine ⟨ε, hε, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => bot_le) (fun n => iSup_le fun (p : L n) => ?_)⟩
    by_cases hp : (n:ℝ)*(p.1:ℝ) ≤ 1
    · exact (le_iSup (fun s : S n => marketLaw n s.1 (arc n s.1 ε)) ⟨p.1,hp⟩).trans
        (le_add_of_nonneg_right bot_le)
    · have sub : arc n p.1 ε ⊆ bracket n p.1 η := by
        intro ω hω
        obtain ⟨M,hM,hm⟩ := hω (2/3) (by constructor <;> norm_num)
        obtain ⟨N,hN,hn⟩ := hω (3/2) (by constructor <;> norm_num)
        have he : ε ≤ η := min_le_left _ _
        exact ⟨⟨_, ⟨M,hM,rfl⟩, by linarith [(abs_le.mp hm).2]⟩,
          ⟨_,⟨N,hN,rfl⟩, by linarith [(abs_le.mp hn).1]⟩⟩
      exact (measure_mono sub).trans ((le_iSup (fun d : D n => marketLaw n d.1 (bracket n d.1 η))
        ⟨p.1,p.2,lt_of_not_ge hp⟩).trans (le_add_of_nonneg_left bot_le))

end OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2_H2_R1
