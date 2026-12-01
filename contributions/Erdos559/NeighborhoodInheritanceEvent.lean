import contributions.Erdos559.RegularWitnessPool
import contributions.Erdos559.InheritanceRectangleGraph
namespace NeighborhoodInheritanceEvent
open Finset Real RegularWitnessPool InheritanceWitnessLaw InheritanceCoverLaw FlexibleSampling RegularNeighborhoodSampling
open InheritanceObstructions PreciseGraphDensity SteinerBinomialCoupling BinomialLargeCuts SteinerSampling SparseRamseySlicing
open scoped Classical

/-- A fixed pair of vertex classes, simultaneously for all regular subgraphs
selected after the host is observed. The internal atom is exposed once. -/
theorem select (θ κ : ℝ) (tp : 0<θ) (t1 : θ≤1) (cp : 0<κ) :
    ∃ e K : ℝ,0<e ∧ 0<K ∧ ∀ N (A B : Finset (Fin N)) (two : Bool) (q r h : ℕ) (p m : ℝ),
      Disjoint A B → 0<p → p≤1 → 0 < m → m≤e*q → K≤p*q → 2*q≤A.card → 2*q≤B.card →
      let R := cross A B
      let S := allEdges (Fin N)
      let M := 4*exp (-κ*q)*(pairs A B two q).card
      ∃ E⊆S.powerset,(∑ X∈E,wt S X p)≤2^h*((N:ℝ)^2)^r*M^r*p^(r*(sizes two q false+sizes two q true)) ∧
        ∀ X∈S.powerset\E,Fine (graph X) p (θ/16) m → (X∩R).card≤h →
        ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X → RegularPair G p e A B →
        ∃ D : Finset (Fin N),D.card<2*r-1 ∧ ∀ v w,
          outside (zones A B) (v,w) → Disjoint (ends (v,w)) D →
          ∀ Y Z,(Y,Z)∈pairs A B two q → (∀ y∈Y,(graph X).Adj v y) →
          (two=true → ∀ z∈Z,(graph X).Adj w z) →
          RegularPair G p θ Y Z ∧ |(G.edgeDensity Y Z:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p := by
  classical
  obtain ⟨e,K,ep,Kp,sample⟩ := RegularNeighborhoodSampling.sample θ κ tp t1 cp
  refine ⟨e,K,ep,Kp,?_⟩
  intro N A B two q r h p m dis pp p1 mp small size qa qb
  let R := cross A B
  let M := 4*exp (-κ*q)*(pairs A B two q).card
  let compatible (Y : Finset (Finset (Fin N))) := ∃ X,X∩R=Y ∧ Fine (graph X) p (θ/16) m
  let eligible (Y : Finset (Finset (Fin N))) := Y.powerset.filter (fun J => compatible Y ∧ RegularPair (graph J) p e A B)
  let pool' (J : Finset (Finset (Fin N))) := pool (graph J) A B two q p θ
  have bounded (Y) (_ : Y⊆R) (_ : Y.card≤h) (J) (hj : J∈eligible Y) : ((pool' J).card:ℝ)≤M := by
    obtain ⟨jy,⟨X,atom,fine⟩,reg⟩ := mem_filter.mp hj
    have jx : J⊆X := (mem_powerset.mp jy).trans (by rw [←atom]; exact inter_subset_left ..)
    have sg : graph J≤graph X := fun _ _ adj => ⟨adj.1,jx adj.2⟩
    exact (Nat.cast_le.mpr (RegularWitnessPool.card (graph J) A B two q p θ)).trans
      (sample N (graph X) (graph J) sg A B q p m dis pp p1 mp fine small size qa qb reg two)
  obtain ⟨E,es,em,cover⟩ := InheritanceRectangle.select (zones A B) dis r h (sizes two q) p M pp.le p1 (by dsimp [M]; positivity)
    eligible pool' (fun _ => filter_subset ..) (fun _ _ _ J _ => valid (graph J) A B two q p θ) bounded
  refine ⟨E,es,em,?_⟩
  intro X hx fine cap G _ sg reg
  let J := InheritanceRectangleGraph.encode G A B
  have agree := InheritanceRectangleGraph.local_adj G A B dis
  have sub := InheritanceRectangleGraph.subset X G sg A B dis
  have hin : J∈eligible (X∩R) := mem_filter.mpr ⟨mem_powerset.mpr sub,⟨X,rfl,fine⟩,
    (InheritanceRectangleGraph.regular agree Subset.rfl Subset.rfl p e).mpr reg⟩
  obtain ⟨D,ds,safe⟩ := cover X hx cap J hin
  refine ⟨D,ds,?_⟩
  intro v w out clear Y Z yz neigh neigh'
  obtain ⟨yc,zc⟩ := mem_product.mp yz
  have ya := (mem_powersetCard.mp yc).1
  have zb : Z⊆B := by
    cases two
    · exact (mem_singleton.mp zc).le
    · exact (mem_powersetCard.mp zc).1
  by_contra fail
  have bad : (Y,Z)∈poor (graph J) A B two q p θ ((graph J).edgeDensity A B) := by
    apply mem_filter.mpr
    refine ⟨yz,fun hh => fail ⟨(InheritanceRectangleGraph.regular agree ya zb p θ).mp hh.1,?_⟩⟩
    have eq1 : (graph J).edgeDensity Y Z=G.edgeDensity Y Z := InheritanceRectangleGraph.density agree ya zb
    have eq2 : (graph J).edgeDensity A B=G.edgeDensity A B := InheritanceRectangleGraph.density agree Subset.rfl Subset.rfl
    rw [←eq1,←eq2]
    exact hh.2
  apply safe (v,w) ?_ clear
  refine ⟨out,RegularWitnessPool.encode two (Y,Z),mem_image_of_mem _ bad,?_⟩
  intro b
  cases b
  · exact neigh
  · cases two
    · simp [RegularWitnessPool.encode]
    · exact neigh' rfl
end NeighborhoodInheritanceEvent
