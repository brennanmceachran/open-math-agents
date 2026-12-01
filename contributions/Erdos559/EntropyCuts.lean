import contributions.Erdos559.BinomialLargeCuts

namespace EntropyCuts
open Finset Real SteinerSampling SteinerBinomialCoupling BinomialLargeCuts
theorem uniform (N : ℕ) (np : 0<N) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤
      (N+1:ℝ)^2*exp (-6*log N) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ A B : Finset (Fin N),
      ((X∩cross A B).card:ℝ)<2*p*A.card*B.card+((A.card:ℝ)+B.card+6)*log N := by
  classical
  let S := allEdges (Fin N)
  let bad (ab : Finset (Fin N) × Finset (Fin N)) := S.powerset.filter (fun X =>
    2*p*ab.1.card*ab.2.card+((ab.1.card:ℝ)+ab.2.card+6)*log N≤(X∩cross ab.1 ab.2).card)
  let P (i : ℕ) := (univ:Finset (Fin N)).powersetCard i
  let F (ij : ℕ × ℕ) := P ij.1 ×ˢ P ij.2
  let E (ij : ℕ × ℕ) := (F ij).biUnion bad
  let J := range (N+1) ×ˢ range (N+1)
  have mass (A B : Finset (Fin N)) : (∑ X∈bad (A,B),wt S X p)≤exp (-(((A.card:ℝ)+B.card+6)*log N)) := by
    have bound := tail S (cross A B) (inter_subset_left ..) p 1
      (2*p*A.card*B.card+((A.card:ℝ)+B.card+6)*log N) p0 p1
    simp only [one_mul] at bound
    apply bound.trans
    apply exp_le_exp.mpr
    have card : ((cross A B).card:ℝ)≤(A.card:ℝ)*B.card := by exact_mod_cast card_cross A B
    nlinarith only [mul_le_mul_of_nonneg_left card p0,
      mul_le_mul_of_nonneg_right (show exp 1-1≤2 by linarith only [exp_one_lt_d9]) (mul_nonneg p0 (Nat.cast_nonneg (α:=ℝ) (cross A B).card))]
  have each (ij : ℕ × ℕ) (_ : ij∈J) : (∑ X∈E ij,wt S X p)≤exp (-6*log N) := by
    obtain ⟨i,j⟩ := ij
    have cap : (F (i,j)).card≤N^(i+j) := by
      simp only [F,P,card_product,card_powersetCard,card_univ,Fintype.card_fin,pow_add]
      exact Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.choose_le_pow ..)
    have mono : ((F (i,j)).card:ℝ)≤exp (((i+j:ℕ):ℝ)*log N) := by
      rw [exp_nat_mul,exp_log (Nat.cast_pos.mpr np)]
      exact_mod_cast cap
    apply (family_union S p p0 p1 (F (i,j)) bad (exp (-(((i:ℝ)+j+6)*log N))) ?_).trans
    · apply (mul_le_mul_of_nonneg_right mono (exp_pos _).le).trans
      rw [←exp_add]
      apply exp_le_exp.mpr
      push_cast
      linarith
    · rintro ⟨A,B⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      simpa only [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] using mass A B
  refine ⟨J.biUnion E,biUnion_subset.mpr (fun _ _ => biUnion_subset.mpr (fun _ _ => filter_subset ..)),?_,?_⟩
  · apply (family_union S p p0 p1 J E _ each).trans
    simp [J,sq]
  · intro X hx A B
    by_contra! dense
    have inside (C : Finset (Fin N)) : C.card∈range (N+1) := mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ C))
    have member (C : Finset (Fin N)) : C∈P C.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨(A.card,B.card),mem_product.mpr ⟨inside A,inside B⟩,
      mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨member A,member B⟩,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,dense⟩⟩⟩)

#print axioms uniform
end EntropyCuts
