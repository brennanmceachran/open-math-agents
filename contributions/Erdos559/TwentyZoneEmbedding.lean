import contributions.Erdos559.CycleDecompositionData
import contributions.Erdos559.TwentyZoneRows
import contributions.Erdos559.SequentialCycleHost

namespace TwentyZoneEmbedding
open Finset TwentyZones CycleDecompositionData SparseRamseySlicing SteinerBinomialCoupling CycleReserve CycleBatchOracle
variable {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ}

structure Conditions (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Z : Key → Finset (Fin N))
    (prev : W → Option W) (ext : W → Fin N) (C : W → Finset (Fin N)) (low p ε γ : ℝ) (h : ℕ) : Prop where
  dis : Pairwise (fun i j => Disjoint (Z i) (Z j))
  external : ∀ v,prev v=none → ∀ y∈C v,G.Adj (ext v) y
  outside : ∀ v,prev v=none → ext v∉side Z false∪side Z true
  uses : ∀ x,(univ.filter (fun v => prev v=none ∧ ext v=x)).card≤3
  externalSize : ∀ v,prev v=none → ∀ j,low≤(Z j∩C v).card
  degree : ∀ i j : Key,i≠j → ∀ x∈Z i,low≤((Z j).filter (G.Adj x)).card
  regular : ∀ i j : Key,i≠j → ∀ Y D,admissible G Z prev C i j Y → admissible G Z prev C j i D →
    Y.card=h → D.card=h → RegularPair G p ε Y D ∧ γ*p≤(G.edgeDensity Y D:ℝ)

theorem embed [Nonempty (Fin N)] (H : SimpleGraph W) [DecidableRel H.Adj] (deg : ∀ v,H.degree v≤3)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (X : Finset (Finset (Fin N))) (sub : G≤graph X)
    (p α A γ c ε τ low : ℝ) (ell k h : ℕ) (pp : 0≤p) (cut : Cuts X p) (all : Cycles X p α A γ c ε ell)
    (kn : k≤N) (scale : 4*p*k≤τ) (enough : 36*(N:ℝ)≤p*τ*k) (sz : α*N*p≤h ∧ (h:ℝ)≤A*N*p)
    (room : (h:ℝ)+τ≤low) (T : Ordered H ell) (budget : Fintype.card W≤k) (bound : (Fintype.card W:ℝ)≤c*N)
    (Z : Key → Finset (Fin N)) (ext : W → Fin N) (C : W → Finset (Fin N))
    (conditions : Conditions G Z T.prev ext C low p ε γ h) :
    ∃ f : W ↪ Fin N,(∀ v,f v∈side Z false∪side Z true ∧ (T.prev v=none → f v∈C v)) ∧
      ∀ u v,H.Adj u v → G.Adj (f u) (f v) := by
  classical
  obtain ⟨φ,color⟩ := CycleZoneColors.palette H deg
  apply Exists.elim (SequentialCycles.embed H deg G X sub p α A γ c ε τ ell k h pp cut all kn scale enough sz
    _ _ (separated Z conditions.dis) (allowed Z φ T.prev C) T.prev ext conditions.outside conditions.uses
    T.seen T.part T.length T.stages T.start T.separate T.advance (fun i _ => (card_le_univ _).trans budget)
    T.cycle (fun i hi => ⟨(T.sizes i hi).1,(T.sizes i hi).2,(Nat.cast_le.mpr (length_bound T i hi)).trans bound⟩)
    T.parents ?_)
  · intro f old
    rw [T.complete] at old
    refine ⟨⟨f,fun _ _ eq => old.inj (mem_univ _) (mem_univ _) eq⟩,?_,fun u v => old.edges u (mem_univ _) v (mem_univ _)⟩
    intro v
    have good := old.lists v (mem_univ _)
    obtain ⟨b,hb⟩ := zone_of_mem good
    constructor
    · cases b
      · exact mem_union_left _ (inSide _ _ _ hb)
      · exact mem_union_right _ (inSide _ _ _ hb)
    · intro hv
      simp only [allowed,hv,if_true] at good
      exact (mem_inter.mp good).2
  · intro i hi f old _
    let P := candidates G Z φ T.prev C f
    have row (v) (hv : v∈T.part i) (b) := TwentyZoneRows.row G H Z φ T.prev C ext f (T.seen i) v b low
      (fun y hy hv0 => conditions.external v hv0 y hy) (fun hv0 => conditions.externalSize v hv0 _)
      conditions.degree (fun u pu => by
        obtain ⟨hu,e⟩ := T.parents i hi v (mem_union_right _ hv) u pu
        exact ⟨old.lists u hu,(color u v e).1⟩) (T.only_parent i hi v hv)
    refine ⟨P false,P true,fun v hv => ⟨(row v hv false).1,(row v hv true).1,room.trans (row v hv false).2.1,
      room.trans (row v hv true).2.1⟩,?_,?_⟩
    · intro v hv x hx
      exact (mem_union.mp hx).elim ((row v hv false).2.2 x) ((row v hv true).2.2 x)
    · intro j l adj Y D ychoice dchoice yc dc
      let B := T.cycle i hi
      have mem (t) : B.label t∈T.part i := by
        exact B.covers.le (mem_image_of_mem B.label (mem_univ t))
      have edge := CycleOrderEdges.actual H B.label (T.edges i hi) j l adj
      have third (v w) (hv : v∈T.part i) (hw : w∈T.part i) (vw : H.Adj v w) (u) (pu : T.prev v=some u) :
          φ u≠φ v ∧ φ u≠φ w ∧ f u∈allowed Z φ T.prev C u := by
        obtain ⟨hu,uv⟩ := T.parents i hi v (mem_union_right _ hv) u pu
        have ne : u≠w := fun eq => disjoint_left.mp (T.separate i hi) hu (eq ▸ hw)
        obtain ⟨a,b⟩ := (color v w vw).2.1 u uv ne
        exact ⟨a,b,old.lists u hu⟩
      obtain ⟨b,yb⟩ : ∃ b,Y⊆P b (B.label j) := ychoice.elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)
      obtain ⟨e,de⟩ : ∃ e,D⊆P e (B.label l) := dchoice.elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)
      exact conditions.regular (b,φ (B.label j)) (e,φ (B.label l)) (fun eq => (color _ _ edge).1 (congrArg Prod.snd eq))
        Y D (valid G Z φ T.prev C f _ _ b e Y yb (third _ _ (mem j) (mem l) edge))
        (valid G Z φ T.prev C f _ _ e b D de (third _ _ (mem l) (mem j) edge.symm)) yc dc

#print axioms embed
end TwentyZoneEmbedding
