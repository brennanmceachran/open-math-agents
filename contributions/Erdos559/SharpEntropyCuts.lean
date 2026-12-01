import contributions.Erdos559.SharpCutTails
import contributions.Erdos559.DisjointCutEdges
namespace SharpEntropyCuts
open Finset Real SteinerSampling SteinerBinomialCoupling BinomialLargeCuts
def Precise {N : ℕ} (X : Finset (Finset (Fin N))) (p η : ℝ) :=
  ∀ A B : Finset (Fin N),Disjoint A B →
    4*((A.card:ℝ)+B.card+6)*log N≤η^2*(p*(A.card*B.card)) →
    (1-η)*(p*(A.card*B.card))<((X∩cross A B).card:ℝ) ∧ ((X∩cross A B).card:ℝ)<(1+η)*(p*(A.card*B.card))
theorem uniform (N : ℕ) (np : 0<N) (p η : ℝ) (p0 : 0≤p) (p1 : p≤1) (ep : 0<η) (e1 : η≤1) :
    ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤
      (N+1:ℝ)^2*(2*exp (-6*log N)) ∧ ∀ X∈(allEdges (Fin N)).powerset\E,Precise X p η := by
  classical
  let S := allEdges (Fin N)
  let good (ab : Finset (Fin N) × Finset (Fin N)) := Disjoint ab.1 ab.2 ∧
    4*((ab.1.card:ℝ)+ab.2.card+6)*log N≤η^2*(p*(ab.1.card*ab.2.card))
  let bad (ab : Finset (Fin N) × Finset (Fin N)) := if good ab then SharpCutTails.bad S (cross ab.1 ab.2) p η else ∅
  let P (i : ℕ) := (univ:Finset (Fin N)).powersetCard i
  let F (ij : ℕ × ℕ) := P ij.1 ×ˢ P ij.2
  let E (ij : ℕ × ℕ) := (F ij).biUnion bad
  let J := range (N+1) ×ˢ range (N+1)
  have mass (A B : Finset (Fin N)) : (∑ X∈bad (A,B),wt S X p)≤2*exp (-(((A.card:ℝ)+B.card+6)*log N)) := by
    by_cases h : good (A,B)
    · simp only [bad,if_pos h]
      have prob := SharpCutTails.mass S (cross A B) (inter_subset_left ..) p η p0 p1 ep e1
      rw [DisjointCutEdges.size A B h.1,Nat.cast_mul] at prob
      apply prob.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      linarith only [h.2]
    · simp [bad,h,(exp_pos _).le]
  have each (ij : ℕ × ℕ) (_ : ij∈J) : (∑ X∈E ij,wt S X p)≤2*exp (-6*log N) := by
    obtain ⟨i,j⟩ := ij
    have cap : (F (i,j)).card≤N^(i+j) := by
      simp only [F,P,card_product,card_powersetCard,card_univ,Fintype.card_fin,pow_add]
      exact Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.choose_le_pow ..)
    have mono : ((F (i,j)).card:ℝ)≤exp (((i+j:ℕ):ℝ)*log N) := by
      rw [exp_nat_mul,exp_log (Nat.cast_pos.mpr np)]
      exact_mod_cast cap
    apply (family_union S p p0 p1 (F (i,j)) bad (2*exp (-(((i:ℝ)+j+6)*log N))) ?_).trans
    · apply (mul_le_mul_of_nonneg_right mono (by positivity)).trans
      rw [mul_left_comm,←exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      push_cast
      linarith
    · rintro ⟨A,B⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      simpa only [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] using mass A B
  have inside (A : Finset (Fin N)) : A.card∈range (N+1) := mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A))
  have member (A : Finset (Fin N)) : A∈P A.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  refine ⟨J.biUnion E,?_,?_,?_⟩
  · apply biUnion_subset.mpr
    intro ij _
    apply biUnion_subset.mpr
    intro ab _
    dsimp only [bad]; split
    · exact filter_subset ..
    · exact empty_subset _
  · apply (family_union S p p0 p1 J E _ each).trans
    simp [J,sq]
  · intro X hx A B dis scale
    have h : good (A,B) := ⟨dis,scale⟩
    have miss : X∉bad (A,B) := fun hb => (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨(A.card,B.card),mem_product.mpr ⟨inside A,inside B⟩,mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨member A,member B⟩,hb⟩⟩)
    simp only [bad,if_pos h,SharpCutTails.bad,mem_filter,DisjointCutEdges.size A B dis,Nat.cast_mul] at miss
    exact ⟨lt_of_not_ge (fun no => miss ⟨(mem_sdiff.mp hx).1,Or.inl no⟩),
      lt_of_not_ge (fun no => miss ⟨(mem_sdiff.mp hx).1,Or.inr no⟩)⟩
end SharpEntropyCuts
