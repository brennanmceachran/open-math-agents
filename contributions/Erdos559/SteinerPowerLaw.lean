import contributions.Erdos559.SteinerPowerHost

namespace SteinerPowerLaw
open Finset Real SteinerPowerHost SteinerLayerDegrees SteinerSampledHost SteinerSampling
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The third-power layer blow-ups added to a fixed first-stage host. -/
theorem edge_event {z : ℕ} (Y : Finset (Finset V)) (M : Fin z → Finset (Finset V))
    (q : ℕ) (qp : 0<q) (n2 : 2≤Fintype.card V) (p : ℝ) (pp : 0≤p) (p1 : p≤1)
    (layerCount : (z:ℝ)≤2*p*Fintype.card V) (baseCount : ((host Y).edgeFinset.card:ℝ)≤3*p*(Fintype.card V:ℝ)^2)
    (matching : ∀ i,(M i:Set (Finset V)).PairwiseDisjoint id) (size : ∀ i, ∀ b∈M i,b.card=q) :
    let N := Fintype.card V
    let r := log N/N
    ∃ E⊆(ground M).powerset, (∑ X∈E,wt (ground M) X r)≤2/(N:ℝ)^4 ∧
      ∀ X∈(ground M).powerset\E, ((gamma M X Y).edgeFinset.card:ℝ) ≤
        p*(N:ℝ)^2*(3+2*q*(8*log N+2)^3) := by
  classical
  let N := Fintype.card V
  have counts (i : Fin z) : (M i).card≤N := by
    have h := card_le_univ ((M i).biUnion id)
    rw [card_biUnion (matching i)] at h
    simp only [id_eq,sum_const_nat (size i)] at h
    exact (Nat.le_mul_of_pos_right _ qp).trans h
  have zz : z≤2*N := by
    exact_mod_cast (show (z:ℝ)≤2*N by
      change (z:ℝ)≤2*p*N at layerCount
      linarith only [layerCount,mul_le_mul_of_nonneg_right p1 (Nat.cast_nonneg (α:=ℝ) N)])
  obtain ⟨E,sub,mass,ok⟩ := bounds M N n2 zz counts
  refine ⟨E,sub,mass,?_⟩
  intro X hy
  let d := ⌈8*log N⌉₊
  have pos : 0≤log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1≤N by dsimp [N]; omega))
  have dc : ∀ i, ∀ a∈M i,(neighbors M X i a).card≤d := by
    intro i a ha; apply (Nat.cast_le (α:=ℝ)).mp; exact (ok X hy i a ha).le.trans (Nat.le_ceil _)
  have de : (d:ℝ)+1≤8*log N+2 := by linarith only [Nat.ceil_lt_add_one (show 0≤8*log N by positivity)]
  have edges := gamma_edges M X Y q d matching size dc
  have bound : ((gamma M X Y).edgeFinset.card:ℝ) ≤ (host Y).edgeFinset.card + z*(N:ℝ)*q*((d:ℝ)+1)^3 := by exact_mod_cast edges
  change (z:ℝ)≤2*p*N at layerCount
  change ((host Y).edgeFinset.card:ℝ) ≤ 3*p*(N:ℝ)^2 at baseCount
  have main : (z:ℝ)*N*q*((d:ℝ)+1)^3 ≤ (2*p*N)*N*q*(8*log N+2)^3 := by gcongr
  change ((gamma M X Y).edgeFinset.card:ℝ) ≤ p*(N:ℝ)^2*(3+2*q*(8*log N+2)^3)
  linarith only [baseCount,bound,main]
#print axioms edge_event
end SteinerPowerLaw
