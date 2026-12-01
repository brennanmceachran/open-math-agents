import contributions.Erdos559.SteinerMonochromaticTrees
import contributions.Erdos559.SteinerJointOutcome

namespace SteinerRamseyOutcome
open Finset Filter Real SteinerSampling SteinerLayerDegrees SteinerPowerHost SteinerFrequentHost
open SteinerBinomialCoupling SteinerMarginals CubeRamseyHost CubeColoredTrees SteinerRichBlocks

/-- A single edge-budgeted host, independent of all subsequent colorings and
test sets. The first-stage conditional binomial guarantee is retained. -/
theorem exists_host (s d k : ℕ) (sp : 0<s) (dp : 0<d) (kp : 0<k) (ε α ρ δ γ : ℝ)
    (ep : 0<ε) (ap : 0<α) (a1 : α≤1) (loss : 16*ρ≤α/3200*α)
    (delta : 0<δ) (half : δ<1/2) (gp : 0<γ) :
    ∃ q : ℕ,q.Prime ∧ ∀ η : ℝ,0<η → η≤1/2 → η≤γ/4 → ∃ β : ℝ,0<β ∧ ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ,n≤N ∧ N≤q*n ∧ ∃ S : Finset (Finset (Fin N)),
      (∀ B∈S,B.card=q) ∧ (∀ x y : Fin N,x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) ∧
      let u := (N:ℝ)^(-1/2+δ)
      let p := 1-(1-u)^(q.choose 2)
      ∀ Bad⊆(allEdges (Fin N)).powerset,(∑ X∈Bad,wt (allEdges (Fin N)) X u)≤1/100 →
      ∃ Y⊆S,Good N q s ε α ρ η p Y ∧ 0<wt S Y p ∧
        (∑ X∈Bad.filter (fun X => active S pairs X=Y),wt (allEdges (Fin N)) X u)≤(1/10)*wt S Y p ∧
        ∃ z : ℕ,0<z ∧ ∃ M : Fin z → Finset (Finset (Fin N)),
        (∀ i,M i⊆Y ∧ (M i:Set (Finset (Fin N))).PairwiseDisjoint id ∧
          (1-η)*N≤((SteinerAlmostMatchings.covers (M i)).card:ℝ)) ∧
        (∀ i j,i≠j → Disjoint (M i) (M j)) ∧ ∃ X⊆ground M,
          ((gamma M X Y).edgeFinset.card:ℝ)≤(n:ℝ)^(3/2+2*δ) ∧
          ∀ red blue : SimpleGraph (Fin N),gamma M X Y≤red⊔blue →
            ∀ i,∀ V : Finset (Fin N),γ*N≤V.card →
              let R := rich (M i) V (fiberSize d k)
              let A := fun B : Finset (Fin N) => B∩V
              Universal blue R A k ⌊β*N⌋₊ d ∨ Universal red R A k ⌊β*N⌋₊ d := by
  classical
  let minimum := ⌈4*(fiberSize d k:ℝ)/γ⌉₊
  obtain ⟨q,mq,prime,orig⟩ := SteinerLayerScale.full_host_above minimum s sp ε α ρ δ ep ap a1 loss delta half
  have mwide := (Nat.le_ceil (4*(fiberSize d k:ℝ)/γ)).trans (Nat.cast_le.mpr mq)
  have width : (fiberSize d k:ℝ)≤γ*q/4 := by linarith only [(div_le_iff₀ gp).mp mwide]
  refine ⟨q,prime,?_⟩
  intro η hp eta lossEta
  obtain ⟨β,bp,event⟩ := SteinerMonochromaticTrees.whp q d k prime.pos dp kp γ η gp width lossEta
  obtain ⟨n₀,large⟩ := eventually_atTop.mp event
  refine ⟨β,bp,?_⟩
  filter_upwards [orig η hp (by linarith), eventually_ge_atTop (max 16 (max n₀ q))] with n pick limit
  obtain ⟨N,nN,Nq,S,sz,uniq,fine⟩ := pick
  refine ⟨N,nN,Nq,S,sz,uniq,?_⟩
  dsimp only
  intro Bad sub rare
  obtain ⟨Y,ys,good,mass,cond,z,low,high,M,mat,dis,E,eP,emass,edges⟩ := fine Bad sub rare
  let u := (N:ℝ)^(-1/2+δ)
  let p := 1-(1-u)^(q.choose 2)
  let D := (N-1)/(q-1)
  have n16 : 16≤N := by omega
  have pos : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have up : 0<u := rpow_pos_of_pos pos _
  obtain ⟨lo,_,p1⟩ := SteinerCoupledScale.activation (q.choose 2) (Nat.choose_pos prime.two_le) u up.le
    (rpow_le_one_of_one_le_of_nonpos one (by linarith))
  have pp : 0<p := up.trans_le lo
  have Dpos : 0<D := Nat.div_pos (by omega) (by have := prime.two_le; omega)
  have dN : D≤N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  change (1-η)*(p*D)≤(z:ℝ) at low
  change (z:ℝ)≤(1+η)*(p*D) at high
  have zp : 0<(z:ℝ) := lt_of_lt_of_le (mul_pos (by linarith) (mul_pos pp (Nat.cast_pos.mpr Dpos))) low
  have zz : (z:ℝ)≤2*N := by
    calc _ ≤ (1+η)*(p*D) := high
         _ ≤ 2*(1*(N:ℝ)) := by gcongr; linarith
         _ = _ := by ring
  have mc (i) := And.intro (mat i).1 (And.intro (mat i).2.1 (And.intro (fun B hb => sz B (ys ((mat i).1 hb))) (mat i).2.2))
  obtain ⟨F,fP,fmass,colors⟩ := large N (by omega) z Y M mc
  have r0 := div_nonneg (log_nonneg one) pos.le
  have r1 : log N/N≤1 := (div_le_one pos).mpr (log_le_self pos.le)
  obtain ⟨X,xsub,xE,xF⟩ := SteinerJointOutcome.choose (ground M) (log N/N) r0 r1 E F eP fP
    ((add_le_add emass fmass).trans_lt (SteinerJointOutcome.error_lt_one N z n16 zz))
  have xin := mem_powerset.mpr xsub
  exact ⟨Y,ys,good,mass,cond,z,Nat.cast_pos.mp zp,M,mat,dis,X,xsub,
    edges X (mem_sdiff.mpr ⟨xin,xE⟩),colors X (mem_sdiff.mpr ⟨xin,xF⟩)⟩

#print axioms exists_host
end SteinerRamseyOutcome
