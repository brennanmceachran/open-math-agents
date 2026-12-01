import contributions.Erdos559.InheritanceWitnessLaw

namespace InheritanceCoverLaw
open Finset InheritanceStars InheritanceObstructions InheritanceWitnessLaw SteinerSampling SteinerBinomialCoupling BinomialLargeCuts
open scoped Classical
variable {N : ℕ}
def outside (A : Bool → Finset (V N)) (e : V N × V N) := ∀ b t,center e b∉A t
def obstructs (A : Bool → Finset (V N)) (pool : Finset (Lists N)) (X : Finset (Finset (V N))) (e : V N × V N) :=
  outside A e ∧ ∃ L∈pool,∀ b,∀ x∈L b,(graph X).Adj (center e b) x

noncomputable def fails (A : Bool → Finset (V N)) (Y : Finset (Finset (V N))) (pool : Finset (Lists N)) (r : ℕ) := by
  classical
  exact (allEdges (V N)).powerset.filter (fun X => X∩cross (A false) (A true)=Y ∧
    ∀ B : Finset (V N),B.card<2*r-1 → ∃ e,obstructs A pool X e ∧ Disjoint (ends e) B)

/-- For one exposed rectangle and a fixed list of violating choices, bound
the probability that deletion of a small vertex set cannot repair inheritance. -/
theorem mass (A : Bool → Finset (V N)) (dis : Disjoint (A false) (A true)) (r : ℕ)
    (Y : Finset (Finset (V N))) (ys : Y⊆cross (A false) (A true))
    (pool : Finset (Lists N)) (q : Bool → ℕ)
    (valid : ∀ L∈pool,∀ b,L b⊆A b ∧ (L b).card=q b) (p : ℝ) (pp : 0≤p) (p1 : p≤1) :
    let S := allEdges (V N)
    let R := cross (A false) (A true)
    (∑ X∈fails A Y pool r,wt S X p)≤((N:ℝ)^2)^r*((pool.card:ℝ)^r*(wt R Y p*p^(r*(q false+q true)))) := by
  classical
  let S := allEdges (V N)
  let R := cross (A false) (A true)
  let raw := (univ : Finset (V N × V N)).powersetCard r
  let cand := raw.filter (fun F : Finset (V N × V N) => (F:Set (V N × V N)).PairwiseDisjoint ends ∧ ∀ e∈F,outside A e)
  let bad (F : Finset (V N × V N)) := S.powerset.filter
    (fun X => X∩R=Y ∧ ∀ e∈F,∃ L∈pool,∀ b,∀ x∈L b,(graph X).Adj (center e b) x)
  have inc : fails A Y pool r⊆cand.biUnion bad := by
    intro X hx
    obtain ⟨xs,atom,live⟩ := mem_filter.mp hx
    obtain ⟨F,sz,good,sep⟩ := matching (obstructs A pool X) r live
    refine mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,sep,
      fun e he => (good e he).1⟩,mem_filter.mpr ⟨xs,atom,fun e he => (good e he).2⟩⟩
  have each (F) (hF : F∈cand) : (∑ X∈bad F,wt S X p)≤(pool.card:ℝ)^r*(wt R Y p*p^(r*(q false+q true))) := by
    obtain ⟨hr,ds,out⟩ := mem_filter.mp hF
    have sz := (mem_powersetCard.mp hr).2
    simpa only [sz] using fixed_matching A dis F ds out Y ys pool q valid p pp p1
  have count : cand.card≤(N^2)^r := by
    apply (card_le_card (filter_subset ..)).trans
    change ((univ:Finset (Fin N × Fin N)).powersetCard r).card≤(N^2)^r
    rw [card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin,←sq]
    exact Nat.choose_le_pow ..
  have pos : 0≤(pool.card:ℝ)^r*(wt R Y p*p^(r*(q false+q true))) := by unfold wt; positivity
  apply (sum_le_sum_of_subset_of_nonneg inc (fun x _ _ => by unfold wt; positivity)).trans
  apply (family_union S p pp p1 cand bad _ each).trans
  apply mul_le_mul_of_nonneg_right _ pos
  exact_mod_cast count

end InheritanceCoverLaw
