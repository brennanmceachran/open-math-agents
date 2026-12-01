import contributions.Erdos559.SequentialCycles
import contributions.Erdos559.CycleBucketScale

namespace SequentialCycleHost
open Finset Real Filter SteinerSampling SteinerBinomialCoupling CycleReserve CycleBatchOracle
/-- A single event usable throughout an adaptive cycle packing. The same c
bounds total occupancy and the lengths of every individual cycle. -/
theorem whp (a γ ξ : ℝ) (ap : 0<a) (gp : 0<γ) (g1 : γ≤1) (xp : 0<ξ) (half : ξ<1/2) :
    ∃ ell : ℕ,∃ c ε : ℝ,0<c ∧ 0<ε ∧ ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      let k := ⌊c*N⌋₊
      let h := ⌊a*N*p/20⌋₊
      let τ := a*N*p/8
      0<p ∧ k≤N ∧ 4*p*k≤τ ∧ 36*(N:ℝ)≤p*τ*k ∧ (h:ℝ)+τ≤a*N*p/4 ∧
      (a/40)*N*p≤h ∧ (h:ℝ)≤(a/20)*N*p ∧
      ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤
        (2/(N:ℝ)^2+(N+1:ℝ)^2*exp (-6*log N))+exp (-(N:ℝ)) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,Cuts X p ∧ Cycles X p (a/40) (a/20) γ c ε ell := by
  classical
  obtain ⟨ell,b,ε,bp,ep,graphs⟩ := RandomLongCycles.whp (a/40) (a/20) γ ξ (by positivity) (by positivity) gp g1 xp half 3
  let c := min b (min (1/2) (a/64))
  have cp : 0<c := lt_min bp (lt_min (by norm_num) (by positivity))
  have cb : c≤b := min_le_left ..
  have c1 : c≤1/2 := (min_le_right ..).trans (min_le_left ..)
  have cs : 32*c≤a := by
    have h : c≤a/64 := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨z,grow⟩ := PathGrowth.growth ξ xp half
  refine ⟨ell,c,ε,cp,ep,?_⟩
  filter_upwards [graphs,CycleBucketScale.parameters c a ξ cp (by linarith) ap xp cs,
    grow (40/a) 1 1 (by positivity) one_pos one_pos] with N graphs params scale
  let p := (N:ℝ)^(-1/2+ξ)
  obtain ⟨_,pp,p1,_,_,large,_⟩ := scale
  change 0<p at pp
  change 40/a≤N*p at large
  obtain ⟨_,kn,sc,enough,room⟩ := params p le_rfl
  have lo : (a/40)*N*p≤(⌊a*N*p/20⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one (a*N*p/20),(div_le_iff₀ ap).mp large]
  have hi : (⌊a*N*p/20⌋₊:ℝ)≤(a/20)*N*p := by
    have base := Nat.floor_le (show 0≤a*N*p/20 by positivity)
    linarith only [base]
  obtain ⟨F,fs,fm,univCycles⟩ := graphs
  obtain ⟨B,bs,bm,hit⟩ := BinomialLargeCuts.uniform N p pp.le p1
  refine ⟨pp,kn,sc,enough,room,lo,hi,F∪B,union_subset fs bs,
    (SteinerFrequentHost.union_bound _ F B p pp.le p1).trans (add_le_add fm bm),?_⟩
  intro X hx
  obtain ⟨xs,miss⟩ := mem_sdiff.mp hx
  refine ⟨hit X (mem_sdiff.mpr ⟨xs,fun hb => miss (mem_union_right _ hb)⟩),?_⟩
  intro G _ sub l long short
  exact univCycles X (mem_sdiff.mpr ⟨xs,fun hf => miss (mem_union_left _ hf)⟩) G sub l long
    (short.trans (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _)))

#print axioms whp
end SequentialCycleHost
