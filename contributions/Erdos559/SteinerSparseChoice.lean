import contributions.Erdos559.SteinerUniformHost

namespace SteinerSparseChoice
open Finset SteinerSampling SteinerSampledHost
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deterministically bound the actual edge set of the union of sampled cliques. -/
theorem edges (Y : Finset (Finset V)) (C : ℕ) (sz : ∀ B∈Y, B.card=C) :
    (host Y).edgeFinset.card ≤ Y.card*(C*(C-1)) := by
  classical
  let E (B : Finset V) := B.offDiag.image (fun z => s(z.1,z.2))
  have sub : (host Y).edgeFinset ⊆ Y.biUnion E := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨ne,B,hB,hx,hy⟩ := (host Y).mem_edgeSet.mp ((host Y).mem_edgeFinset.mp he)
      exact mem_biUnion.mpr ⟨B,hB,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have h (B : Finset V) (hb : B∈Y) : (E B).card≤C*(C-1) := by
    apply card_image_le.trans
    rw [offDiag_card,sz B hb]
    simp [Nat.mul_sub]
  simpa using sum_le_sum h

theorem choose_sparse (S : Finset (Finset V)) (bad : Finset (Finset (Finset V))) (C : ℕ) (p err : ℝ)
    (pp : 0≤p) (p1 : p≤1) (sz : ∀ B∈S, B.card=C)
    (mass : (S.card:ℝ)*(C*(C-1:ℕ):ℕ) ≤ (Fintype.card V:ℝ)^2)
    (small : (∑ Y∈bad, wt S Y p) ≤ err) (room : err+Real.exp (-(p*S.card))<1) :
    ∃ Y∈S.powerset\bad, ((host Y).edgeFinset.card:ℝ) ≤ 3*p*(Fintype.card V:ℝ)^2 := by
  classical
  let high := S.powerset.filter (fun Y => 3*p*S.card ≤ (Y∩S).card)
  have h := upper_bad S S Subset.rfl p 1 pp p1 (by simp)
  simp only [mul_one,one_mul] at h
  change ∑ Y∈high, wt S Y p ≤ Real.exp (-(p*S.card)) at h
  have good : ∃ Y∈S.powerset, Y∉bad ∧ Y∉high := by
    by_contra! hn
    have sub : S.powerset⊆bad∪high := by
      intro Y hY
      by_cases hb : Y∈bad
      · exact mem_union_left _ hb
      · exact mem_union_right _ (hn Y hY hb)
    have pos (Y : Finset (Finset V)) : 0≤wt S Y p := by unfold wt; positivity
    have lo := sum_le_sum_of_subset_of_nonneg (f:=fun Y => wt S Y p) sub (fun Y _ _ => pos Y)
    have mid : (∑ Y∈bad∪high, wt S Y p)+(∑ Y∈bad∩high, wt S Y p) =
      (∑ Y∈bad, wt S Y p)+(∑ Y∈high, wt S Y p) := sum_union_inter
    rw [total] at lo
    linarith only [lo,mid,small,h,room,sum_nonneg (s:=bad∩high) (fun Y _ => pos Y)]
  obtain ⟨Y,ys,nb,nh⟩ := good
  have sub := mem_powerset.mp ys
  have num : (Y.card:ℝ) ≤ 3*p*S.card := by
    by_contra! no
    exact nh (mem_filter.mpr ⟨ys,by simpa [inter_eq_left.mpr sub] using no.le⟩)
  refine ⟨Y,mem_sdiff.mpr ⟨ys,nb⟩,?_⟩
  have lo : ((host Y).edgeFinset.card:ℝ) ≤ Y.card*((C*(C-1):ℕ):ℝ) := by
    exact_mod_cast edges Y C (fun B hb => sz B (sub hb))
  linarith only [lo,mul_le_mul_of_nonneg_right num (Nat.cast_nonneg (α:=ℝ) (C*(C-1))),
    mul_le_mul_of_nonneg_left mass (show 0≤3*p by positivity)]

theorem capacity (S : Finset (Finset V)) (C : ℕ) (sz : ∀ B∈S, B.card=C)
    (uniq : ∀ x y : V, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) :
    (S.card:ℝ)*((C*(C-1):ℕ):ℝ) ≤ (Fintype.card V:ℝ)^2 := by
  classical
  have lin (B : Finset V) (hb : B∈S) (D : Finset V) (hd : D∈S) (x) (xb : x∈B) (y) (yb : y∈B)
      (ne : x≠y) (xd : x∈D) (yd : y∈D) : B=D := by
    obtain ⟨K,hK⟩ := card_eq_one.mp (uniq x y ne)
    have b : B∈S.filter (fun T => x∈T ∧ y∈T) := mem_filter.mpr ⟨hb,xb,yb⟩
    have d : D∈S.filter (fun T => x∈T ∧ y∈T) := mem_filter.mpr ⟨hd,xd,yd⟩
    rw [hK,mem_singleton] at b d
    exact b.trans d.symm
  have bound := SteinerBlockMoments.pair_sum S univ lin
  have ident (B : Finset V) (hb : B∈S) : (B∩univ).offDiag.card=C*(C-1) := by
    simp [offDiag_card,sz _ hb,Nat.mul_sub]
  rw [sum_const_nat ident,offDiag_card,card_univ] at bound
  rw [sq]
  exact_mod_cast (bound.trans (Nat.sub_le ..) : S.card*(C*(C-1))≤Fintype.card V*Fintype.card V)
#print axioms edges
#print axioms choose_sparse
#print axioms capacity
end SteinerSparseChoice
