import contributions.Erdos559.RegularListPath
import contributions.Erdos559.CommonNeighborOutcome
import contributions.Erdos559.PathBudget
import contributions.Erdos559.PathGrowth

/-! List-constrained paths in a subgraph of the fine binomial graph.
This is the path case of the tree embedding input of Conlon–Nenadov–Trujić,
Lemma 4.1, at density N^(-1/2+ξ). It supplies the middle segment in Lemma 4.2. -/
namespace RandomListPath
open Finset Filter Real CommonNeighborFixed CommonNeighborLaw SteinerBinomialCoupling SteinerSampling SparseRamseySlicing

theorem whp (α γ ξ : ℝ) (ap : 0<α) (gp : 0<γ) (g1 : γ≤1) (xp : 0<ξ) (half : ξ<1/2) (d : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤2/(N:ℝ)^2 ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G≤graph X →
      ∀ n : ℕ,((n+1:ℕ):ℝ)≤c*N → ∀ ε : ℝ,ε≤γ/4 →
      ∀ (L : ℕ → Finset (Fin N)) (s : ℕ → Fin N),
      (∀ i,i≤n → α*N*p≤(L i).card) →
      (∀ i,i<n → RegularPair G p ε (L i) (L (i+1))) →
      (∀ i,i<n → γ*p≤(G.edgeDensity (L i) (L (i+1)):ℝ)) →
      (∀ i,i≤n → ∀ y∈L i,(graph X).Adj (s i) y) →
      (∀ y,((range (n+1)).filter (fun i => s i=y)).card≤d) →
      ∃ f : Fin (n+1) ↪ Fin N,(∀ i,f i∈L i.val) ∧
        ∀ (i : ℕ) (h : i<n),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,by omega⟩) := by
  classical
  obtain ⟨z,grow⟩ := PathGrowth.growth ξ xp half
  let a := α*γ/4/4^(z+1)
  let M : ℝ := ((2*(d+1):ℕ):ℝ)
  have weight : 0<a := by dsimp [a]; positivity
  have mp : 0<M := by dsimp [M]; positivity
  obtain ⟨η,b,c,ep,e1,bp,cp,c1,params⟩ := PathBudget.constants M a mp weight
  obtain ⟨K,kp,uniform⟩ := CommonNeighborOutcome.whp 2 (by decide) (8*η) (by positivity) e1
  let H := max K (max (128/a) (4/α))
  have kh : K≤H := le_max_left .. 
  have ah : 128/a≤H := (le_max_left ..).trans (le_max_right ..)
  have fourH : 4/α≤H := (le_max_right ..).trans (le_max_right ..)
  refine ⟨c,cp,?_⟩
  filter_upwards [grow H b η (kp.trans_le kh) bp ep,uniform] with N scales uniform
  let p := (N:ℝ)^(-1/2+ξ)
  obtain ⟨n2,pp,p1,sm,lg,size,depth⟩ := scales
  change 0<p at pp
  change p≤1 at p1
  change H*log N≤N*p^2 at lg
  change H≤N*p at size
  have np : 0<N := by omega
  have pos : (0:ℝ)<N := Nat.cast_pos.mpr np
  have ne : Nonempty (Fin N) := ⟨⟨0,np⟩⟩
  have l0 := log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega))
  have Klog : K*log N≤N*p^2 := (mul_le_mul_of_nonneg_right kh l0).trans lg
  obtain ⟨E,inside,mass,hit⟩ := uniform p pp.le p1 Klog
  refine ⟨E,inside,mass,?_⟩
  intro X hx G _ sub n length ε eps L s big reg den near multi
  have lim : ((n+1:ℕ):ℝ)<N := length.trans_lt (by nlinarith only [mul_le_mul_of_nonneg_right c1 pos.le,pos])
  have natural : n+1≤N := Nat.cast_le.mp lim.le
  obtain ⟨k,cap,rate,budget⟩ := params N (n+1) (p^2) np (sq_pos_of_pos pp) sm length
  have room : 4≤α*N*p := by nlinarith only [(div_le_iff₀ ap).mp (fourH.trans size)]
  have logroom : 128*log N≤a*N*p^2 := by
    have h := (mul_le_mul_of_nonneg_right ah l0).trans lg
    rw [div_mul_eq_mul_div] at h
    nlinarith only [(div_le_iff₀ weight).mp h]
  exact RegularListPath.embed G X sub n z d k L s p α γ ε η (b*N*p^2)
    pp ap gp (by nlinarith only [mul_le_mul_of_nonneg_right g1 pp.le,p1]) (by linarith) eps room big reg den near multi
    (fun P dis sz small => hit X hx P dis sz small) cap (by positivity)
    (PathBudget.entropy N (n+1) n2 natural a (p^2) logroom) rate budget (lim.trans_le depth)

#print axioms whp
end RandomListPath
