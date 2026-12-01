import contributions.Erdos559.SteinerBinomialCoupling

/-! Simultaneous large-cut estimate for the fine binomial graph. The two test
sets may overlap. Each unordered edge is counted once. -/
namespace BinomialLargeCuts
open Real Finset SteinerBinomialCoupling SteinerSampling
variable {N : ℕ}
def cross (A B : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  allEdges (Fin N) ∩ (A ×ˢ B).image (fun e => {e.1,e.2})

theorem card_cross (A B : Finset (Fin N)) : (cross A B).card ≤ A.card*B.card := by
  calc _ ≤ ((A ×ˢ B).image (fun e => ({e.1,e.2}:Finset (Fin N)))).card := card_le_card (inter_subset_right ..)
       _ ≤ (A ×ˢ B).card := card_image_le
       _ = _ := card_product ..

theorem uniform (N : ℕ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) :
    ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤exp (-(N:ℝ)) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ A B : Finset (Fin N),
        12*(N:ℝ)≤p*A.card*B.card → ((X∩cross A B).card:ℝ)<2*p*A.card*B.card := by
  classical
  let S := allEdges (Fin N)
  let I := (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter
    (fun ab => 12*(N:ℝ)≤p*ab.1.card*ab.2.card)
  let bad (ab : Finset (Fin N) × Finset (Fin N)) := S.powerset.filter
    (fun X => 2*p*ab.1.card*ab.2.card≤(X∩cross ab.1 ab.2).card)
  refine ⟨I.biUnion bad,?_,?_,?_⟩
  · exact biUnion_subset.mpr (fun _ _ => filter_subset ..)
  · apply (family_union S p p0 p1 I bad (exp (-3*(N:ℝ))) ?_).trans
    · have sz : I.card≤4^N := by
        apply (card_le_univ I).trans
        simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,←mul_pow]
        norm_num
      have e : (4:ℝ)≤exp 2 := by
        rw [show (2:ℝ)=1+1 by norm_num,exp_add]
        nlinarith only [exp_one_gt_d9,sq_nonneg (exp 1-2)]
      have denom : (I.card:ℝ)≤exp ((N:ℝ)*2) := by
        rw [exp_nat_mul]
        exact (show (I.card:ℝ)≤(4:ℝ)^N by exact_mod_cast sz).trans (pow_le_pow_left₀ (by norm_num) e N)
      calc _ ≤ exp ((N:ℝ)*2)*exp (-3*(N:ℝ)) := mul_le_mul_of_nonneg_right denom (exp_pos _).le
           _ = _ := by rw [←exp_add]; congr 1; ring
    · rintro ⟨A,B⟩ hab
      have big : 12*(N:ℝ)≤p*A.card*B.card := (mem_filter.mp hab).2
      have tailBound := tail S (cross A B) (inter_subset_left ..) p 1 (2*p*A.card*B.card) p0 p1
      simp only [one_mul] at tailBound
      apply tailBound.trans
      apply exp_le_exp.mpr
      have size : ((cross A B).card:ℝ)≤(A.card:ℝ)*B.card := by exact_mod_cast card_cross A B
      have coeff : exp 1-1≤7/4 := by linarith only [exp_one_lt_d9]
      nlinarith only [big,mul_le_mul_of_nonneg_right coeff (mul_nonneg p0 (Nat.cast_nonneg (α:=ℝ) (cross A B).card)),
        mul_le_mul_of_nonneg_left size p0]
  · intro X hx A B big
    by_contra! h
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,big⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩⟩)

#print axioms uniform
end BinomialLargeCuts
