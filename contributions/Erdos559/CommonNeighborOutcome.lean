import contributions.Erdos559.CommonNeighborUniform

/-! Conlon–Nenadov–Trujić, The size-Ramsey number of cubic graphs,
Lemma 3.1. The density assumption is written as N p^m ≥ K log N. -/
namespace CommonNeighborOutcome
open Finset Real Filter CommonNeighborLaw SteinerBinomialCoupling SteinerSampling

theorem whp (m : ℕ) (mp : 0 < m) (δ : ℝ) (dp : 0<δ) (d1 : δ≤1) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ N : ℕ in atTop,∀ p : ℝ,0≤p → p≤1 → K*log N≤N*p^m →
      ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤2/(N:ℝ)^2 ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ P : Finset (Finset (Fin N)),
      (P:Set (Finset (Fin N))).PairwiseDisjoint id → (∀ A∈P,A.card=m) → P.card*p^m≤δ →
        let t := P.card*p^m*N
        (1-δ)*t≤((hits (graph X) P univ).card:ℝ) ∧
        ((hits (graph X) P univ).card:ℝ)≤(1+δ)*t := by
  let η := δ/8
  have ep : 0<η := by dsimp [η]; positivity
  let A := 16*((m:ℝ)+3)/η^2
  let B := (m:ℝ)/η
  let K := A+B
  have ab : 0<A := by dsimp [A]; positivity
  have bb : 0≤B := by dsimp [B]; positivity
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N lg np
  change 1≤log (N:ℝ) at lg
  intro p p0 p1 bound
  have dense : m≤η*N*p^m := by
    have h : B≤N*p^m := by
      calc B ≤ B*log N := by simpa using mul_le_mul_of_nonneg_left lg bb
           _ ≤ K*log N := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by linarith)
           _ ≤ _ := bound
    nlinarith only [(div_le_iff₀ ep).mp h]
  have entropy : (m+3:ℝ)*log N≤η^2*N*p^m/16 := by
    have h : A*log N≤N*p^m := (mul_le_mul_of_nonneg_right (show A≤K by dsimp [K]; linarith) (by linarith)).trans bound
    dsimp [A] at h
    rw [div_mul_eq_mul_div] at h
    nlinarith only [(div_le_iff₀ (sq_pos_of_pos ep)).mp h]
  obtain ⟨E,inc,mass,hit⟩ := CommonNeighborUniform.uniform N m np mp p η p0 p1 ep (by dsimp [η]; linarith) dense entropy
  refine ⟨E,inc,mass,?_⟩
  intro X hx P dis sz rare
  have eq : 8*η=δ := by dsimp [η]; ring
  have h := hit X hx P dis sz (by rwa [eq])
  simpa only [CommonNeighborFixed.Good,eq] using h

#print axioms whp
end CommonNeighborOutcome
