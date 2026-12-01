import contributions.Erdos559.NeighborhoodInheritanceEvent
import contributions.Erdos559.InheritanceModes
import contributions.Erdos559.InheritanceUniformUnion
import contributions.Erdos559.InheritanceRate
import contributions.Erdos559.InheritanceMargin
import contributions.Erdos559.InheritanceScale
namespace NeighborhoodInheritanceHost
open Finset Real Filter SparseRamseySlicing InheritanceModes PreciseGraphDensity RegularWitnessPool FlexibleSampling
open SteinerSampling SteinerBinomialCoupling BinomialLargeCuts
open scoped Classical

/-- Uniform two-sided neighborhood inheritance for small prescribed lists.
Every regular subgraph of the same binomial host admits the asserted deletion
set. The input tolerance does not depend on the linear class fraction α. -/
theorem bySize (β γ θ ξ : ℝ) (bp : 0<β) (b1 : β≤1) (gp : 0<γ) (g1 : γ≤1) (tp : 0<θ) (t1 : θ≤1)
    (xp : 0<ξ) (xh : ξ<1/2) :
    ∃ e : ℝ,0<e ∧ ∀ α : ℝ,0<α → ∀ᶠ N : ℕ in atTop,
      ∀ p : ℝ,(N:ℝ)^(-1/2+ξ) ≤ p → p ≤ 1 → ∀ n : ℕ,⌊α*N⌋₊ ≤ n →
      let q := ⌊γ*n*p/20⌋₊
      let S := allEdges (Fin N)
      ∃ E⊆S.powerset,(∑ X∈E,wt S X p)≤(N+1:ℝ)^2*(2*exp (-6*log N))+2*exp (-(N:ℝ)) ∧
        ∀ X∈S.powerset\E,∀ A B : Finset (Fin N),Disjoint A B → A.card=n → B.card=n →
        ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X → RegularPair G p e A B →
        ∃ D : Finset (Fin N),(D.card:ℝ)≤β*n ∧ ∀ v∉A∪B∪D,∀ Y⊆A,Y.card=q → (∀ y∈Y,(graph X).Adj v y) →
      (RegularPair G p θ Y B ∧ |(G.edgeDensity Y B:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p) ∧
      ∀ w∉A∪B∪D,∀ Z⊆B,Z.card=q → (∀ z∈Z,(graph X).Adj w z) →
        RegularPair G p θ Y Z ∧ |(G.edgeDensity Y Z:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p := by
  classical
  let κ := 40*(3+48/β)/γ
  let δ := θ/16
  have δp : 0<δ := by dsimp [δ]; positivity
  have δ1 : δ≤1 := by dsimp [δ]; linarith
  obtain ⟨e,K,ep,Kp,select⟩ := NeighborhoodInheritanceEvent.select θ κ tp t1 (by dsimp [κ]; positivity)
  refine ⟨e,ep,?_⟩
  intro α ap
  let a := min e 1
  have apos : 0<a := lt_min ep one_pos
  filter_upwards [InheritanceScale.uniform α β γ ξ a K δ ap bp b1 gp g1 xp xh apos (min_le_right ..) δp] with N sc
  intro p above atMost n large
  specialize sc p above atMost n large
  let q := ⌊γ*n*p/20⌋₊
  let r := ⌊β*n/4⌋₊
  let h := ⌈2*(n:ℝ)^2*p⌉₊
  let m := a*q
  let S := allEdges (Fin N)
  obtain ⟨np,pp,p1,ml,logs,room,qn,budget,ql,rl,hu,growth,log4,four⟩ := sc
  change 0<p at pp
  change 2*q≤n at qn
  change 6 ≤ m at ml
  have small : m≤e*q := mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
  obtain ⟨cost,margin⟩ := InheritanceMargin.rates N n r q h p β γ κ pp.le bp gp ql rl hu growth log4 four le_rfl
  let I := (univ : Finset ((Finset (Fin N) × Finset (Fin N)) × Bool)).filter
    (fun z => Disjoint z.1.1 z.1.2 ∧ z.1.1.card=n ∧ z.1.2.card=n)
  have get (z) (mem : z∈I) :
      ∃ E⊆S.powerset,(∑ X∈E,wt S X p)≤exp (-(3*(N:ℝ))) ∧
      ∀ X∈S.powerset\E,Fine (graph X) p δ m → (X∩cross z.1.1 z.1.2).card≤h →
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X → RegularPair G p e z.1.1 z.1.2 →
        Tests X G z.1.1 z.1.2 p θ q r z.2 := by
    obtain ⟨dis,an,bn⟩ := (mem_filter.mp mem).2
    obtain ⟨E,sub,prob,good⟩ := select N z.1.1 z.1.2 z.2 q r h p m dis pp p1 (by linarith) small room (by simpa only [an] using qn) (by simpa only [bn] using qn)
    have lc := (InheritanceRate.lists z.1.1 z.1.2 n q an bn p κ pp.le z.2).trans cost
    exact ⟨E,sub,prob.trans (InheritanceRate.cancel h N r _ p _ _ pp.le (by positivity) np lc margin),good⟩
  let E (z) := if h : z∈I then (get z h).choose else ∅
  have cert (z) (hz : z∈I) := (get z hz).choose_spec
  obtain ⟨F,fs,fm,cut⟩ := SharpEntropyCuts.uniform N np p δ pp.le p1 δp δ1
  obtain ⟨isub,im,miss⟩ := InheritanceUniformUnion.combine N S p pp.le p1 I E
    (fun z hz => by simpa only [E,dif_pos hz] using (cert z hz).1)
    (fun z hz => by simpa only [E,dif_pos hz] using (cert z hz).2.1)
  refine ⟨F∪I.biUnion E,union_subset fs isub,(SteinerFrequentHost.union_bound S F _ p pp.le p1).trans (add_le_add fm im),?_⟩
  intro X hx A B dis an bn G _ sg reg
  change A.card=n at an
  change B.card=n at bn
  obtain ⟨xs,avoid⟩ := mem_sdiff.mp hx
  have fine := PreciseGraphDensity.fine X p δ m pp.le ml np logs (cut X (mem_sdiff.mpr ⟨xs,fun h => avoid (mem_union_left _ h)⟩))
  have act : (X∩cross A B).card≤h := by
    have nsmall : m≤n := (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right ..)).trans
      (Nat.cast_le.mpr (show q≤n by omega))
    have acc := fine A B dis (by simpa only [an] using nsmall) (by simpa only [bn] using nsmall)
    have eq := DisjointCutEdges.observed X A B dis
    have cnt : (X∩cross A B).card=((graph X).interedges A B).card := by
      rw [eq,SimpleGraph.interedges_def]
      apply congrArg Finset.card
      apply filter_congr
      intro z hz
      have ne : z.1≠z.2 := fun h => disjoint_left.mp dis (mem_product.mp hz).1 (h ▸ (mem_product.mp hz).2)
      change _ ↔ _ ∧ _
      tauto
    rw [cnt]
    apply (Nat.cast_le (α:=ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil (2*(n:ℝ)^2*p))
    have den := SamplingGraphRows.density_mul (graph X) A B
    rw [SamplingGraphRows.count,an,bn] at den
    have d2 : ((graph X).edgeDensity A B:ℝ)≤2*p := by linarith only [(le_abs_self _).trans acc,mul_le_mul_of_nonneg_right δ1 pp.le]
    linarith only [den,mul_le_mul_of_nonneg_right d2 (sq_nonneg (n:ℝ))]
  apply InheritanceModes.combine X G A B p θ β q r n budget
  intro two
  let z := ((A,B),two)
  have hz : z∈I := mem_filter.mpr ⟨mem_univ _,dis,an,bn⟩
  have nmem := miss X (mem_sdiff.mpr ⟨xs,fun h => avoid (mem_union_right _ h)⟩) z hz
  simp only [E,dif_pos hz] at nmem
  exact (cert z hz).2.2 X (mem_sdiff.mpr ⟨xs,nmem⟩) fine act G sg reg
theorem whp (β γ θ ξ : ℝ) (bp : 0<β) (b1 : β≤1) (gp : 0<γ) (g1 : γ≤1) (tp : 0<θ) (t1 : θ≤1)
    (xp : 0<ξ) (xh : ξ<1/2) :
    ∃ e : ℝ,0<e ∧ ∀ α : ℝ,0<α → ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      let n := ⌊α*N⌋₊
      let q := ⌊γ*n*p/20⌋₊
      let S := allEdges (Fin N)
      ∃ E⊆S.powerset,(∑ X∈E,wt S X p)≤(N+1:ℝ)^2*(2*exp (-6*log N))+2*exp (-(N:ℝ)) ∧
        ∀ X∈S.powerset\E,∀ A B : Finset (Fin N),Disjoint A B → A.card=n → B.card=n →
        ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X → RegularPair G p e A B →
        ∃ D : Finset (Fin N),(D.card:ℝ)≤β*n ∧ ∀ v∉A∪B∪D,∀ Y⊆A,Y.card=q → (∀ y∈Y,(graph X).Adj v y) →
      (RegularPair G p θ Y B ∧ |(G.edgeDensity Y B:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p) ∧
      ∀ w∉A∪B∪D,∀ Z⊆B,Z.card=q → (∀ z∈Z,(graph X).Adj w z) →
        RegularPair G p θ Y Z ∧ |(G.edgeDensity Y Z:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p := by
  obtain ⟨e,ep,run⟩ := bySize β γ θ ξ bp b1 gp g1 tp t1 xp xh
  refine ⟨e,ep,fun α ap => ?_⟩
  filter_upwards [run α ap,eventually_ge_atTop 1] with N choose hn
  exact choose _ le_rfl (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)) _ le_rfl
end NeighborhoodInheritanceHost
