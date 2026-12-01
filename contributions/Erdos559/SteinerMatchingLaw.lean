import contributions.Erdos559.SteinerDegreeEvent
import contributions.Erdos559.SteinerAlmostMatchings

namespace SteinerMatchingLaw
open Finset SteinerSampling SteinerAlmostMatchings SteinerDegreeEvent
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The precise hypergraph edge-coloring input used here (Lemma 3.15),
kept as an explicit hypothesis. Each color class consists of disjoint blocks. -/
def ColoringInput (C : ℕ) (β γ : ℝ) : Prop :=
  ∀ (Y : Finset (Finset V)) (D : ℝ), 0<D → (∀ B∈Y, B.card=C) →
    (∀ x : V, (1-β)*D < ((Y.filter (fun B => x∈B)).card:ℝ) ∧
      ((Y.filter (fun B => x∈B)).card:ℝ) < (1+β)*D) →
    (∀ x y : V, x≠y → ((Y.filter (fun B => x∈B ∧ y∈B)).card:ℝ)<β*D) →
    ∃ k : ℕ, (k:ℝ)≤(1+γ)*D ∧ ∃ M : Fin k → Finset (Finset V),
      univ.biUnion M=Y ∧ (∀ i j, i≠j → Disjoint (M i) (M j)) ∧
      (∀ i, (M i:Set (Finset V)).PairwiseDisjoint id)

def HasMatchings (Y : Finset (Finset V)) (D η : ℝ) : Prop :=
  ∃ z : ℕ, (1-η)*D≤z ∧ (z:ℝ)≤(1+η)*D ∧ ∃ M : Fin z → Finset (Finset V),
    (∀ i, M i ⊆ Y ∧ (M i:Set (Finset V)).PairwiseDisjoint id ∧
      (1-η)*Fintype.card V ≤ ((covers (M i)).card:ℝ)) ∧
    (∀ i j, i≠j → Disjoint (M i) (M j))

theorem almost_perfect (S : Finset (Finset V)) (C : ℕ) (c2 : 2≤C) (cn : C≤Fintype.card V)
    (size : ∀ B∈S, B.card=C) (unique : ∀ x y : V, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (p β γ η : ℝ) (pp : 0<p) (p1 : p≤1) (bp : 0<β) (bg : β≤γ) (ep : 0<η) (e1 : η≤1)
    (gap : 2*γ≤η^2) (coloring : ColoringInput (V:=V) C β γ)
    (grow : 1<β*(p*(((Fintype.card V-1)/(C-1):ℕ):ℝ))) :
    let D := p*(((Fintype.card V-1)/(C-1):ℕ):ℝ)
    ∃ E⊆S.powerset, (∑ Y∈E, wt S Y p) ≤ Fintype.card V*(2*Real.exp (-(β^2*D)/4)) ∧
      ∀ Y∈S.powerset\E, HasMatchings Y D η := by
  classical
  let d := (Fintype.card V-1)/(C-1)
  let D := p*d
  have regular (x : V) (_ : x∈(univ:Finset V)) : (S.filter (fun B => x∈B)).card=d := by
    have h := SteinerBlockMoments.degree univ S C size (fun _ _ => subset_univ _) (fun a _ b _ => unique a b) x (mem_univ x)
    simp only [card_univ] at h
    dsimp [d]; rw [←h,Nat.mul_div_cancel _ (by omega : 0<C-1)]
  have g0 := bp.le.trans bg
  have g1 : γ≤1 := by nlinarith only [gap,mul_nonneg ep.le (show 0≤1-η by linarith),e1]
  have dpos : 0<D := mul_pos pp (Nat.cast_pos.mpr (Nat.div_pos (by omega) (by omega)))
  obtain ⟨E,sub,small,law⟩ := degree_event univ S d regular p β pp.le p1 bp (bg.trans g1)
  refine ⟨E,sub,by simpa only [card_univ] using small,?_⟩
  intro Y hy
  have yS := mem_powerset.mp (mem_sdiff.mp hy).1
  have degrees (x : V) := law Y hy x (mem_univ _)
  have codeg (x y : V) (ne : x≠y) : ((Y.filter (fun B => x∈B ∧ y∈B)).card:ℝ) < β*D := by
    have le := card_le_card (filter_subset_filter (fun B => x∈B ∧ y∈B) yS)
    rw [unique x y ne] at le
    exact (Nat.cast_le.mpr le).trans_lt (by simpa only [Nat.cast_one] using grow)
  obtain ⟨k,upper,M,split,sep,matchp⟩ := coloring Y D dpos (fun B hb => size B (yS hb)) degrees codeg
  obtain ⟨low,hi,cov,mY,_⟩ := extract Y M split sep matchp D η γ dpos (by omega) ep e1 g0 gap
    (fun x => (mul_le_mul_of_nonneg_right (sub_le_sub_left bg 1) dpos.le).trans (degrees x).1.le) upper
  let G := univ.filter (fun i => (1-η)*Fintype.card V ≤ ((covers (M i)).card:ℝ))
  let f := G.orderEmbOfFin (rfl : G.card=G.card)
  exact ⟨G.card,low,hi,fun i => M (f i),
    fun i => ⟨mY _ (G.orderEmbOfFin_mem rfl i),matchp _,cov _ (G.orderEmbOfFin_mem rfl i)⟩,
    fun i j ne => sep _ _ (f.injective.ne ne)⟩
#print axioms almost_perfect
end SteinerMatchingLaw
