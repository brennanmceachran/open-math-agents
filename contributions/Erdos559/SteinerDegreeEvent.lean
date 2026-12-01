import contributions.Erdos559.SteinerReservoir

namespace SteinerDegreeEvent
open Finset SteinerSampling
variable {L V : Type*} [DecidableEq L] [DecidableEq V]

/-- The exponent is quadratic in the relative deviation and linear in the mean. -/
theorem side (S F : Finset L) (sf : F⊆S) (p β θ : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (absθ : |θ|≤1) (halve : θ^2=β^2/4) :
    let μ := p*F.card
    let c := θ*μ+β^2/2*μ
    (∑ Y∈S.powerset.filter (fun Y => c≤θ*(Y∩F).card), wt S Y p) ≤ Real.exp (-(β^2*μ)/4) := by
  dsimp only
  apply (tail S F sf p θ _ p0 p1).trans
  apply Real.exp_le_exp.mpr
  have q := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le absθ)).2
  rw [halve] at q
  nlinarith only [mul_le_mul_of_nonneg_right q (mul_nonneg p0 (Nat.cast_nonneg (α:=ℝ) F.card))]

theorem degree_event (U : Finset V) (S : Finset (Finset V)) (d : ℕ)
    (regular : ∀ x∈U, (S.filter (fun B => x∈B)).card=d)
    (p β : ℝ) (p0 : 0≤p) (p1 : p≤1) (bp : 0<β) (b1 : β≤1) :
    ∃ E⊆S.powerset, (∑ Y∈E, wt S Y p) ≤ U.card*(2*Real.exp (-(β^2*(p*d))/4)) ∧
      ∀ Y∈S.powerset\E, ∀ x∈U, (1-β)*(p*d) < ((Y.filter (fun B => x∈B)).card:ℝ) ∧
        ((Y.filter (fun B => x∈B)).card:ℝ) < (1+β)*(p*d) := by
  classical
  let F (x : V) := S.filter (fun B => x∈B)
  let μ := p*d
  let ev (x : V) (θ : ℝ) := S.powerset.filter (fun Y => θ*μ+β^2/2*μ≤θ*(Y∩F x).card)
  let E (x : V) := ev x (-β/2) ∪ ev x (β/2)
  let rate := Real.exp (-(β^2*μ)/4)
  have estimate (x) (hx : x∈U) (θ : ℝ) (a : |θ|≤1) (h : θ^2=β^2/4) :
      (∑ Y∈ev x θ, wt S Y p) ≤ rate := by
    have q := side S (F x) (filter_subset ..) p β θ p0 p1 a h
    have fx : (F x).card=d := regular x hx
    simpa only [ev,rate,μ,fx] using q
  have both (x) (hx : x∈U) : (∑ Y∈E x, wt S Y p)≤2*rate := by
    have lo := estimate x hx (-β/2) (abs_le.mpr (by constructor <;> linarith)) (by ring)
    have hi := estimate x hx (β/2) (abs_le.mpr (by constructor <;> linarith)) (by ring)
    have eqv : (∑ Y∈E x, wt S Y p)+(∑ Y∈ev x (-β/2)∩ev x (β/2), wt S Y p) =
      (∑ Y∈ev x (-β/2), wt S Y p)+(∑ Y∈ev x (β/2), wt S Y p) := sum_union_inter
    have pos (Y : Finset (Finset V)) : 0≤wt S Y p := by unfold wt; positivity
    linarith only [eqv,lo,hi,sum_nonneg (s:=ev x (-β/2)∩ev x (β/2)) (fun Y _ => pos Y)]
  refine ⟨U.biUnion E,biUnion_subset.mpr (fun x _ => union_subset (filter_subset ..) (filter_subset ..)),
    family_union S p p0 p1 U E (2*rate) both,?_⟩
  intro Y hy x hx
  obtain ⟨ys,ng⟩ := mem_sdiff.mp hy
  have ne : Y∉E x := fun h => ng (mem_biUnion.mpr ⟨x,hx,h⟩)
  have inter : Y∩F x=Y.filter (fun B => x∈B) := by
    ext B
    simp only [F,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_powerset.mp ys h.1,h.2⟩⟩
  have lt (θ : ℝ) (absent : Y∉ev x θ) : θ*((Y.filter (fun B => x∈B)).card:ℝ) < θ*μ+β^2/2*μ := by
    rw [←inter]; exact lt_of_not_ge (fun h => absent (mem_filter.mpr ⟨ys,h⟩))
  have lo := lt (-β/2) (fun h => ne (mem_union_left _ h))
  have hi := lt (β/2) (fun h => ne (mem_union_right _ h))
  change (1-β)*μ < _ ∧ _ < (1+β)*μ
  constructor
  · apply lt_of_mul_lt_mul_left (a:=β) _ bp.le
    linarith only [lo]
  · apply lt_of_mul_lt_mul_left (a:=β) _ bp.le
    linarith only [hi]
#print axioms degree_event
end SteinerDegreeEvent
