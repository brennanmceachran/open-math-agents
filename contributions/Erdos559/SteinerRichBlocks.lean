import contributions.Erdos559.SteinerAlmostMatchings

namespace SteinerRichBlocks
open Finset SteinerAlmostMatchings
variable {V : Type*} [DecidableEq V] [Fintype V]

def rich (M : Finset (Finset V)) (S : Finset V) (k : ℕ) :=
  M.filter (fun B => k≤(B∩S).card)

/-- In any test set, vertices outside the rich blocks either lie outside the
matching altogether or in blocks contributing fewer than k vertices each. -/
theorem count (M : Finset (Finset V)) (S : Finset V) (q k : ℕ)
    (size : ∀ B∈M, B.card=q) :
    S.card ≤ (Fintype.card V - (covers M).card) + k*M.card + q*(rich M S k).card := by
  classical
  let U := covers M
  let R := rich M S k
  have outside : (S\U).card≤Fintype.card V-U.card := by
    have h : S\U ⊆ univ\U := sdiff_subset_sdiff_left U (subset_univ _)
    simpa only [card_sdiff_of_subset (subset_univ U),card_univ] using card_le_card h
  have eq : U∩S = M.biUnion (fun B => B∩S) := by
    ext x
    simp only [U,covers,mem_inter,mem_biUnion,id_eq]
    tauto
  have pieces : (U∩S).card ≤ ∑ B∈M,(B∩S).card := eq ▸ card_biUnion_le
  have bound : (∑ B∈M,(B∩S).card) ≤ k*M.card+q*R.card := by
    have hsplit := sum_sdiff (s₁:=R) (s₂:=M) (f:=fun B : Finset V => (B∩S).card) (filter_subset .. : R⊆M)
    have thin : (∑ B∈M\R,(B∩S).card) ≤ M.card*k := by
      calc _ ≤ ∑ _B∈M\R,k := by
             apply sum_le_sum
             intro B hb
             obtain ⟨bm,bn⟩ := mem_sdiff.mp hb
             have hn : ¬k≤(B∩S).card := fun h => bn (mem_filter.mpr ⟨bm,h⟩)
             omega
           _ ≤ _ := by simpa using Nat.mul_le_mul_right k (card_le_card (sdiff_subset : M\R ⊆ M))
    have thick : (∑ B∈R,(B∩S).card) ≤ R.card*q := by
      calc _ ≤ ∑ _B∈R,q := sum_le_sum (fun B hB =>
             (card_le_card (inter_subset_left ..)).trans_eq (size B (mem_filter.mp hB).1))
           _ = _ := by simp
    rw [←hsplit,Nat.mul_comm k,Nat.mul_comm q]
    exact Nat.add_le_add thin thick
  have all := card_sdiff_add_card_inter S U
  rw [inter_comm S U] at all
  change S.card ≤ (Fintype.card V-U.card)+k*M.card+q*R.card
  omega

theorem many (M : Finset (Finset V)) (S : Finset V) (q k : ℕ) (γ η : ℝ)
    (dis : (M:Set (Finset V)).PairwiseDisjoint id) (size : ∀ B∈M, B.card=q)
    (γ0 : 0≤γ) (loss : η≤γ/4) (ks : (k:ℝ)≤γ*q/4)
    (cover : (1-η)*Fintype.card V ≤ ((covers M).card:ℝ))
    (test : γ*Fintype.card V≤(S.card:ℝ)) :
    γ*Fintype.card V/2≤(q:ℝ)*(rich M S k).card := by
  have total : (covers M).card=M.card*q := by
    rw [covers,card_biUnion dis]
    exact sum_const_nat size
  have lim := card_le_univ (covers M)
  have cap : (M.card:ℝ)*q ≤ Fintype.card V := by exact_mod_cast (total ▸ lim)
  have raw := count M S q k size
  have norm : (S.card:ℝ)≤(Fintype.card V:ℝ)-(covers M).card+(k:ℝ)*M.card+(q:ℝ)*(rich M S k).card := by
    rw [←Nat.cast_sub lim]
    exact_mod_cast raw
  nlinarith only [norm,cover,test,mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)),
    mul_le_mul_of_nonneg_right ks (Nat.cast_nonneg (α:=ℝ) M.card),mul_le_mul_of_nonneg_left cap γ0]

#print axioms many
#print axioms count
end SteinerRichBlocks
