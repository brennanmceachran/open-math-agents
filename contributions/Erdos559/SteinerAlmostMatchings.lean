import contributions.Erdos559.SteinerReservoir

namespace SteinerAlmostMatchings
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def covers (M : Finset (Finset V)) := M.biUnion id

/-- Convert a near-optimal proper coloring of the sampled block hypergraph
to almost-perfect matchings. Counts use the actual union of vertices. -/
theorem extract {k : ℕ} (Y : Finset (Finset V)) (M : Fin k → Finset (Finset V))
    (split : univ.biUnion M=Y) (sep : ∀ i j, i≠j → Disjoint (M i) (M j))
    (matching : ∀ i, ((M i:Set (Finset V))).PairwiseDisjoint id)
    (D η γ : ℝ) (dp : 0<D) (np : 0<Fintype.card V) (ep : 0<η) (e1 : η≤1)
    (small : 0≤γ) (gap : 2*γ≤η^2)
    (lower : ∀ x : V, (1-γ)*D ≤ ((Y.filter (fun B => x∈B)).card:ℝ))
    (upper : (k:ℝ)≤(1+γ)*D) :
    let good := univ.filter (fun i => (1-η)*Fintype.card V≤(covers (M i)).card)
    (1-η)*D ≤ (good.card:ℝ) ∧ (good.card:ℝ) ≤ (1+η)*D ∧
    (∀ i∈good, (1-η)*Fintype.card V ≤ ((covers (M i)).card:ℝ)) ∧
    (∀ i∈good, M i⊆Y) ∧ (∀ i∈good, ∀ j∈good, i≠j → Disjoint (M i) (M j)) := by
  classical
  let n := Fintype.card V
  let good := univ.filter (fun i => (1-η)*n≤(covers (M i)).card)
  change (1-η)*D≤(good.card:ℝ) ∧ _
  have cover (i : Fin k) : (covers (M i)).card = ∑ B∈M i, B.card := card_biUnion (matching i)
  have count : ∑ i, (covers (M i)).card = ∑ x : V, (Y.filter (fun B => x∈B)).card := by
    simp_rw [cover]
    rw [← sum_biUnion (fun i _ j _ ne => sep i j ne),split]
    simpa only [filter_mem_eq_inter,univ_inter] using
      (SteinerBlockMoments.switch_count Y univ (fun B (x : V) => x∈B))
  have low : (n:ℝ)*((1-γ)*D)≤∑ i, ((covers (M i)).card:ℝ) := by
    have h := sum_le_sum (s:=(univ:Finset V)) (fun x _ => lower x)
    simp only [sum_const,card_univ,nsmul_eq_mul] at h
    have eqv : (∑ i, ((covers (M i)).card:ℝ))= ∑ x : V, ((Y.filter (fun B => x∈B)).card:ℝ) := by exact_mod_cast count
    rw [eqv]; exact h
  let base := (1-η)*n
  have point (i : Fin k) : ((covers (M i)).card:ℝ) ≤ base + if i∈good then η*n else 0 := by
    by_cases hi : i∈good
    · rw [if_pos hi]
      have bound : ((covers (M i)).card:ℝ)≤n := by exact_mod_cast card_le_univ (covers (M i))
      dsimp [base]; linarith only [bound]
    · rw [if_neg hi,add_zero]
      exact (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  have hi := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_mem,univ_inter] at hi
  have nz : (0:ℝ)<n := by exact_mod_cast np
  have ne0 : 0≤(1-η)*(n:ℝ) := mul_nonneg (by linarith) nz.le
  have mid : ((1-γ)*D) ≤ (1+γ)*D*(1-η)+(good.card:ℝ)*η := by
    apply le_of_mul_le_mul_right _ nz
    dsimp [base] at hi
    nlinarith only [low,hi,mul_le_mul_of_nonneg_right upper ne0]
  have eo : γ≤η := by nlinarith only [gap,mul_nonneg ep.le (show 0≤1-η by linarith),ep]
  refine ⟨?_,?_,fun i hi => (mem_filter.mp hi).2,?_,fun i _ j _ => sep i j⟩
  · apply le_of_mul_le_mul_right _ ep
    nlinarith only [mid,mul_le_mul_of_nonneg_right gap dp.le,mul_nonneg (mul_nonneg small ep.le) dp.le]
  · have le : good.card≤k := by simpa using card_le_univ good
    exact (Nat.cast_le.mpr le).trans (upper.trans (mul_le_mul_of_nonneg_right (by linarith) dp.le))
  · intro i _ B hB
    rw [←split]; exact mem_biUnion.mpr ⟨i,mem_univ _,hB⟩
#print axioms extract
end SteinerAlmostMatchings
