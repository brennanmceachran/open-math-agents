import contributions.Erdos559.CleanZoneConditions
import contributions.Erdos559.LayerTailSchedule
import contributions.Erdos559.ExteriorAnchors
import contributions.Erdos559.CoreCycleGlue
namespace ReservedZoneEmbedding
open Finset TwentyZones LayerTimeline LayerBirth LayerPredecessor SparseRamseySlicing
open SteinerBinomialCoupling CycleReserve CycleBatchOracle
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
abbrev Cell := Option Key
structure Ready (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (Z : Cell → Finset (Fin N))
    (h : ℕ) (low p ε γ : ℝ) : Prop where
  sep : Pairwise (fun i j => Disjoint (Z i) (Z j))
  degree : ∀ i j : Cell,i≠j → ∀ x∈Z i,low ≤ ((Z j).filter (F.Adj x)).card
  inherit : ∀ i j : Key,i≠j → ∀ a b : Cell,a≠some i → a≠some j → b≠some i → b≠some j →
    ∀ x∈Z a,∀ y∈Z b,∀ U⊆Z (some i),∀ D⊆Z (some j),U.card=h → D.card=h →
    (∀ u∈U,F.Adj x u) → (∀ v∈D,F.Adj y v) →
      RegularPair F p ε U D ∧ γ*p ≤ (F.edgeDensity U D:ℝ)

theorem conditions (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (Z : Cell → Finset (Fin N))
    (h : ℕ) (low p ε γ : ℝ) (ready : Ready F Z h low p ε γ)
    (prev : V → Option V) (ext : V → Fin N) (loc : ∀ v,ext v∈Z none)
    (freq : ∀ y,(univ.filter (fun v => ext v=y)).card ≤ 3) :
    TwentyZoneEmbedding.Conditions F (fun i => Z (some i)) prev ext (fun v => CleanZoneConditions.neighbors F (ext v)) low p ε γ h := by
  apply CleanZoneConditions.conditions F _ (Z none) prev ext h low p ε γ
    (fun _ _ ne => ready.sep (fun eq => ne (Option.some.inj eq))) (fun i => ready.sep (by simp))
    (fun v _ => loc v) freq (fun x hx i => ready.degree none (some i) (by simp) x hx)
    (fun i j ne => ready.degree (some i) (some j) (fun eq => ne (Option.some.inj eq)))
  intro i j ne x y hx hy
  have tag (v : Fin N) (hv : v∈Z none ∨ ∃ a : Key,a≠i ∧ a≠j ∧ v∈Z (some a)) :
      ∃ a : Cell,a≠some i ∧ a≠some j ∧ v∈Z a := by
    rcases hv with inside|⟨a,ai,aj,av⟩
    · exact ⟨none,by simp,by simp,inside⟩
    · exact ⟨some a,fun e => ai (Option.some.inj e),fun e => aj (Option.some.inj e),av⟩
  obtain ⟨a,ai,aj,xa⟩ := tag x hx
  obtain ⟨b,bi,bj,yb⟩ := tag y hy
  exact ready.inherit i j ne a b ai aj bi bj x xa y yb

/-- Extend a monochromatic core in the reserved cell by the entire subcubic
target. The core may use edges of a larger graph than the sampled cycle host. -/
theorem extend [Nonempty (Fin N)] (G : SimpleGraph V) [DecidableRel G.Adj] (deg : ∀ v,G.degree v ≤ 3)
    (H F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (color : F ≤ H) (X : Finset (Finset (Fin N))) (sub : F ≤ graph X)
    (p α A γ c ε τ low : ℝ) (ell k h : ℕ) (ep : 0 < ell) (pp : 0 ≤ p)
    (cut : Cuts X p) (cycles : Cycles X p α A γ c ε ell) (kn : k ≤ N) (scale : 4*p*k ≤ τ)
    (enough : 36*(N:ℝ) ≤ p*τ*k) (sz : α*N*p ≤ h ∧ (h:ℝ) ≤ A*N*p) (room : (h:ℝ)+τ ≤ low)
    (Z : Cell → Finset (Fin N)) (ready : Ready F Z h low p ε γ) (reserve : Fintype.card V ≤ (Z none).card)
    (budget : Fintype.card V ≤ k) (bound : (Fintype.card V:ℝ) ≤ c*N)
    (core : Finset V) (L : Timeline G ell core univ) (a : core ↪ Fin N) (inside : ∀ v,a v∈Z none)
    (coreEdges : ∀ u v : core,G.Adj u.val v.val → H.Adj (a u) (a v)) :
    ∃ f : V ↪ Fin N,∀ u v,G.Adj u v → H.Adj (f u) (f v) := by
  classical
  let T := LayerTailSchedule.ordered L ep
  let J := LayerTailSchedule.graph G core
  have bornAt (x : Tail core) : ∃ i,i < L.count ∧ x.val∈L.part i :=
    covered L _ le_rfl (by rw [L.final]; exact mem_univ _) x.property
  have anchor (x : Tail core) (u : core) (ux : G.Adj u.val x.val) : parent L x=none ∧ ∀ v : core,G.Adj v.val x.val → v=u := by
    obtain ⟨i,it,xi⟩ := bornAt x
    exact core_anchor L x u i it xi ux
  obtain ⟨ext,loc,hits,freq⟩ := ExteriorAnchors.assign G core (Z none) a inside reserve 3 (by decide) deg
    (fun x u v ux vx => ((anchor x u ux.symm).2 v vx.symm).symm)
  have cap : Fintype.card (Tail core) ≤ Fintype.card V := Fintype.card_le_of_injective _ Subtype.val_injective
  have degree (x : Tail core) : J.degree x ≤ 3 := by
    let emb := Function.Embedding.subtype (fun v => v∉core)
    have ss : (J.neighborFinset x).map emb ⊆ G.neighborFinset x.val := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
      exact (G.mem_neighborFinset ..).mpr ((J.mem_neighborFinset ..).mp hy)
    have d := (card_le_card ss).trans (deg x.val)
    simpa only [card_map,SimpleGraph.card_neighborFinset_eq_degree] using d
  let P := fun i : Key => Z (some i)
  obtain ⟨b,legal,edges⟩ := TwentyZoneEmbedding.embed J degree F X sub p α A γ c ε τ low ell k h pp cut cycles kn scale
    enough sz room T (cap.trans budget) ((Nat.cast_le.mpr cap).trans bound) P ext _ (conditions F Z h low p ε γ ready _ ext loc freq)
  refine CoreCycleGlue.glue G H core a b ?_ coreEdges (fun u v e => color (edges u v e)) ext ?_
  · intro u v eq
    have zr : b v∈Z none := eq ▸ inside u
    rcases mem_union.mp (legal v).1 with l|l
    all_goals obtain ⟨j,_,z⟩ := mem_biUnion.mp l; exact disjoint_left.mp (ready.sep (show (none : Cell)≠some _ by simp)) zr z
  · intro x y e
    exact ⟨hits x y e,color ((CleanZoneConditions.mem_neighbors F).mp ((legal x).2 (anchor x y e.symm).1))⟩
end ReservedZoneEmbedding
