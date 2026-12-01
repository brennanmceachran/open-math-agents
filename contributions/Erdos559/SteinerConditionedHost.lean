import contributions.Erdos559.SteinerFrequentHost

namespace SteinerConditionedHost
open Finset Filter Topology Real SteinerSampling SteinerFrequentHost SteinerTwentyOne
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- A bad event of small total mass stays small conditionally on some good
first-stage host. The witness has strictly positive mass. The fine space can
include every subsequent random choice through a single projection. -/
theorem select (S : Finset V) (E : Finset (Finset V)) (sub : E⊆S.powerset)
    (J B : Finset I) (bad : B⊆J) (proj : I → Finset V) (w : I → ℝ) (p z θ : ℝ)
    (pp : 0≤p) (p1 : p≤1) (tp : 0≤θ) (pos : ∀ i∈J, 0≤w i)
    (support : ∀ i∈J, proj i∈S.powerset)
    (marginal : ∀ Y∈S.powerset, (∑ i∈J.filter (fun i => proj i=Y), w i)=wt S Y p)
    (small : (∑ Y∈E, wt S Y p)<z) (rare : (∑ i∈B,w i)<θ*(1-z)) :
    ∃ Y∈S.powerset\E, 0<wt S Y p ∧
      (∑ i∈B.filter (fun i => proj i=Y), w i) ≤ θ*(∑ i∈J.filter (fun i => proj i=Y),w i) := by
  classical
  let G := S.powerset\E
  have nonneg (Y : Finset V) : 0≤wt S Y p := by unfold wt; positivity
  have hg : 1-z ≤ ∑ Y∈G,wt S Y p := by
    have h := sum_sdiff (f:=fun Y => wt S Y p) sub
    rw [total] at h
    change (∑ Y∈G,wt S Y p)+_=1 at h
    linarith
  by_contra! no
  have each (Y) (hY : Y∈G) : θ*wt S Y p ≤ ∑ i∈B.filter (fun i => proj i=Y),w i := by
    rcases lt_or_ge 0 (wt S Y p) with h|h
    · rw [←marginal Y (mem_sdiff.mp hY).1]; exact (no Y hY h).le
    · rw [le_antisymm h (nonneg Y),mul_zero]
      exact sum_nonneg (fun i hi => pos i (bad (mem_filter.mp hi).1))
  have bound := sum_le_sum each
  rw [←mul_sum] at bound
  have full : (∑ Y∈S.powerset, ∑ i∈B.filter (fun i => proj i=Y),w i)=∑ i∈B,w i :=
    sum_fiberwise_of_maps_to (fun i hi => support i (bad hi)) _
  have mono := sum_le_sum_of_subset_of_nonneg (f:=fun Y => ∑ i∈B.filter (fun i => proj i=Y),w i)
    (sdiff_subset : G⊆S.powerset) (fun Y _ _ => sum_nonneg (fun i hi => pos i (bad (mem_filter.mp hi).1)))
  rw [full] at mono
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hg tp).trans (bound.trans mono))) rare

/-- For every large admissible order, a fine event of probability at least
0.99 has conditional probability at least 0.9 on a good sparse host. -/
theorem frequent_selection (q s : ℕ) (q2 : 2≤q) (sp : 0<s) (ε α ρ η : ℝ) (ep : 0<ε) (ap : 0<α)
    (a1 : α≤1) (loss : 16*ρ≤α/3200*α) (etap : 0<η) (eta1 : η≤1)
    (sizeq : 16*(SteinerSampledRegular.limit ε (ramseyBound s):ℝ)≤(α/3200)^2*α*q) :
    ∀ᶠ N : ℕ in atTop, ∀ (S : Finset (Finset (Fin N))) (p : ℝ), 0<p → p≤1 → sqrt N≤p*N →
      (∀ B∈S, B.card=q) → (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) →
      ∀ (J B : Finset I) (proj : I → Finset (Finset (Fin N))) (w : I → ℝ), B⊆J →
        (∀ i∈J, 0≤w i) → (∀ i∈J, proj i∈S.powerset) →
        (∀ Y∈S.powerset, (∑ i∈J.filter (fun i => proj i=Y),w i)=wt S Y p) → (∑ i∈B,w i)≤1/100 →
        ∃ Y⊆S, Good N q s ε α ρ η p Y ∧ 0<wt S Y p ∧
          (∑ i∈B.filter (fun i => proj i=Y),w i) ≤ (1/10)*(∑ i∈J.filter (fun i => proj i=Y),w i) := by
  filter_upwards [law q s q2 sp ε α ρ η ep ap a1 loss etap eta1 sizeq (1/2) (by norm_num)] with N main
  intro S p pp p1 den size unique J B proj w sub pos support marg rare
  obtain ⟨E,es,small,ok⟩ := main S p pp p1 den size unique
  obtain ⟨Y,hy,hp,hb⟩ := select S E es J B sub proj w p (1/2) (1/10) pp.le p1 (by norm_num)
    pos support marg small (rare.trans_lt (by norm_num))
  exact ⟨Y,mem_powerset.mp (mem_sdiff.mp hy).1,ok _ hy,hp,hb⟩
#print axioms frequent_selection
end SteinerConditionedHost
