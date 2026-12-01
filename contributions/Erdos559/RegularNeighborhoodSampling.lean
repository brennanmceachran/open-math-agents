import contributions.Erdos559.FlexibleSampling
import contributions.Erdos559.RegularSampleCriterion
namespace RegularNeighborhoodSampling
open Finset Real FlexibleSampling InheritanceTypicalRows SamplingGraphRows PreciseGraphDensity SparseRamseySlicing
open scoped Classical

noncomputable def poor {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N))
    (two : Bool) (q : ℕ) (p θ d : ℝ) := (pairs A B two q).filter
      (fun z => ¬(RegularPair G p θ z.1 z.2 ∧ |(G.edgeDensity z.1 z.2:ℝ)-d|≤θ*p))

/-- Exponentially few pairs of small subsets of a regular bipartite subgraph
of a pseudorandom host violate two-sided regularity or the density estimate.
The second class may also be kept whole. -/
theorem sample (θ κ : ℝ) (tp : 0<θ) (t1 : θ≤1) (cp : 0<κ) :
    ∃ e K : ℝ,0<e ∧ 0<K ∧ ∀ N (Γ G : SimpleGraph (Fin N)) [DecidableRel Γ.Adj] [DecidableRel G.Adj],
      G≤Γ → ∀ (A B : Finset (Fin N)) (q : ℕ) (p m : ℝ),Disjoint A B → 0<p → p≤1 → 0 < m →
      Fine Γ p (θ/16) m → m≤e*q → K≤p*q → 2*q≤A.card → 2*q≤B.card →
      RegularPair G p e A B → ∀ two,((poor G A B two q p θ (G.edgeDensity A B)).card:ℝ)≤
        4*exp (-κ*q)*(pairs A B two q).card := by
  classical
  let g := θ/16
  have gp : 0<g := by dsimp [g]; positivity
  obtain ⟨η,K,ep,Kp,all⟩ := FlexibleSampling.universal θ g κ tp gp cp
  let e := min η g
  have epos : 0<e := lt_min ep gp
  refine ⟨e,K,epos,Kp,?_⟩
  intro N Γ G _ _ sg A B q p m dis pp p1 mp host small room qa qb reg two
  let sampler := all (Fin N)
  let C := Γ ⊓ Gᶜ
  let d : ℝ := G.edgeDensity A B
  have part (x y : Fin N) : Γ.Adj x y ↔ G.Adj x y ∨ C.Adj x y := by
    constructor
    · intro h
      by_cases adj : G.Adj x y
      · exact Or.inl adj
      · exact Or.inr ⟨h,(G.compl_adj _ _).mpr ⟨h.ne,adj⟩⟩
    · exact fun h => h.elim (fun adj => sg adj) (fun adj => adj.1)
  have sep (x y : Fin N) (adj : G.Adj x y) (both : C.Adj x y) := ((G.compl_adj _ _).mp both.2).2 adj
  have cg : C≤Γ := inf_le_left
  have eη : e≤η := min_le_left ..
  have eg : e≤g := min_le_right ..
  have g1 : g≤1 := by dsimp [g]; linarith
  have et : e≤θ := by dsimp [g] at eg; linarith
  have Xlarge {n : ℕ} (nq : q≤n) {u : ℝ} (eu : e≤u) : m≤u*n :=
    small.trans (mul_le_mul eu (Nat.cast_le.mpr nq) (Nat.cast_nonneg _) (epos.le.trans eu))
  have enough {n : ℕ} (nq : q≤n) : m≤(n:ℝ) := by simpa using Xlarge nq (eg.trans g1)
  have aq : q≤A.card := by omega
  have bq : q≤B.card := by omega
  have close := host A B dis (enough aq) (enough bq)
  change |(Γ.edgeDensity A B:ℝ)-p|≤g*p at close
  have sum : (Γ.edgeDensity A B:ℝ)=d+(C.edgeDensity A B:ℝ) := SamplingComplement.split Γ G C part sep A B
  have dc : d≤2*p := by
    have cn : 0≤(C.edgeDensity A B:ℝ) := by rw [SimpleGraph.edgeDensity_def]; positivity
    linarith only [sum,cn,(le_abs_self _).trans close,mul_le_mul_of_nonneg_right g1 pp.le]
  let dc' := p-d-(g+e)*p
  have dpos : 0≤d := by dsimp [d]; rw [SimpleGraph.edgeDensity_def]; positivity
  have loss0 : 0≤(g+e)*p := mul_nonneg (add_nonneg gp.le epos.le) pp.le
  have baseG := fromRegular G A B p e (d-e*p) reg (by dsimp [d]; linarith only)
  have baseC := FineSamplingRows.rows Γ G C p g m host part sep A B dis e d reg rfl
    (Xlarge aq le_rfl) (Xlarge bq le_rfl)
  have use (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (sub : H≤Γ) (a : ℝ) (ac : a≤2*p)
      (reg' : Lower A B (row H) e a) :
      ((failed A B two q (row H) θ (a-g*p)).card:ℝ)≤2*exp (-κ*q)*(pairs A B two q).card := by
    apply sampler A B (row H) (fun x _ y _ => by simp [row,H.adj_comm]) p a q pp p1 ac room qa qb
      (SamplingLoss.mono reg' eη le_rfl)
    · exact FineSamplingRows.upper Γ H p g m host sub A B dis η (Xlarge aq eη) (enough bq) pp.le g1
    · intro Q hq
      obtain ⟨qs,sz⟩ := mem_powersetCard.mp hq
      exact FineSamplingRows.upper Γ H p g m host sub B Q (dis.symm.mono_right qs) η
        (Xlarge bq eη) (enough sz.ge) pp.le g1
  have M := use G sg (d-e*p) (by linarith only [dc,mul_nonneg epos.le pp.le]) baseG
  have M' := use C cg dc' (by dsimp [dc']; linarith only [loss0,dpos,pp]) baseC
  let P := failed A B two q (row G) θ (d-e*p-g*p)
  let Q := failed A B two q (row C) θ (dc'-g*p)
  have cover : poor G A B two q p θ d⊆P∪Q := by
    rintro ⟨Y,Z⟩ hx
    obtain ⟨inPair,bad⟩ := mem_filter.mp hx
    by_contra neither
    have ng : (Y,Z)∉P := fun h => neither (mem_union_left _ h)
    have nc : (Y,Z)∉Q := fun h => neither (mem_union_right _ h)
    have gl : Lower Y Z (row G) θ (d-e*p-g*p) := by by_contra h; exact ng (mem_filter.mpr ⟨inPair,h⟩)
    have cl : Lower Y Z (row C) θ (dc'-g*p) := by by_contra h; exact nc (mem_filter.mpr ⟨inPair,h⟩)
    obtain ⟨yq,zq⟩ := mem_product.mp inPair
    obtain ⟨ya,ys⟩ := mem_powersetCard.mp yq
    have right : Z⊆B ∧ q≤Z.card := by
      cases two
      · have eq : Z=B := mem_singleton.mp zq
        rw [eq]; exact ⟨Subset.rfl,bq⟩
      · obtain ⟨s,c⟩ := mem_powersetCard.mp zq
        exact ⟨s,c.ge⟩
    apply bad
    exact RegularSampleCriterion.good Γ G C p g m θ e g d host pp mp gp.le tp t1
      (by dsimp [g] at eg ⊢; linarith only [eg,tp]) part sep Y Z (dis.mono ya right.1)
      (Xlarge ys.ge et) (Xlarge right.2 et) gl cl
  have card := (card_le_card cover).trans (card_union_le ..)
  have bound : ((poor G A B two q p θ d).card:ℝ)≤P.card+Q.card := by exact_mod_cast card
  change (P.card:ℝ)≤_ at M
  change (Q.card:ℝ)≤_ at M'
  linarith only [bound,M,M']
end RegularNeighborhoodSampling
