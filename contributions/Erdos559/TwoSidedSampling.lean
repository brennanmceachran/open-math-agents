import contributions.Erdos559.OneSidedSampling
import contributions.Erdos559.LowerPairTranspose

namespace TwoSidedSampling
open Finset Real InheritanceTypicalRows LowerPairTranspose
open scoped Classical
variable {V U : Type*} [DecidableEq V] [DecidableEq U]

/-- Two independent scales may be prescribed for the samples. The full-target
upper bound in the second pass is needed only on the sampled first class. -/
theorem universal (θ g κ : ℝ) (hp : 0<θ) (gp : 0<g) (cp : 0<κ) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (U V : Type*) [DecidableEq U] [DecidableEq V] (A : Finset U) (B : Finset V) (T : U → Finset V) (S : V → Finset U),
      (∀ x∈A,∀ y∈B,y∈T x ↔ x∈S y) → ∀ (p d : ℝ) (l r : ℕ),0<p → p≤1 → g*p/2≤d → d≤2*p →
      C≤p*l → C≤p*r → 2*l≤A.card → 2*r≤B.card → Lower A B T η d → Upper A B T η (2*p) →
      (∀ Q∈A.powersetCard l,Upper B Q S η (2*p)) →
      let bad := (A.powersetCard l ×ˢ B.powersetCard r).filter
        (fun z => ¬Lower z.1 z.2 T θ (d-g*p))
      (bad.card:ℝ)≤(exp (-κ*l)+exp (-κ*r))*(A.card.choose l:ℝ)*(B.card.choose r:ℝ) := by
  classical
  obtain ⟨b,D,bp,Dp,second⟩ := OneSidedSampling.universal θ (g/2) κ hp (by positivity) cp
  obtain ⟨e,K,ep,Kp,first⟩ := OneSidedSampling.universal b (g/2) κ bp (by positivity) cp
  let η := min e b
  refine ⟨η,max K D,lt_min ep bp,Kp.trans_le (le_max_left ..),?_⟩
  intro U V _ _ A B T S sym p d l r pp p1 dlo dhi kl kr la rb lo hi smallUpper
  have eη (n : ℕ) : η*n≤e*n := mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
  have bη (n : ℕ) : η*n≤b*n := mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
  let d' := d-g/2*p
  have dp : 0≤d' := by dsimp [d']; linarith
  let F := (A.powersetCard l).filter (fun Q => ¬Lower Q B T b d')
  let H (Q : Finset U) := (B.powersetCard r).filter (fun Y => ¬Lower Y Q S θ (d'-g/2*p))
  have fm : (F.card:ℝ)≤exp (-κ*l)*(A.card.choose l:ℝ) :=
    first U V A B T p d l pp p1 (by nlinarith only [mul_pos gp pp,dlo]) dhi ((le_max_left ..).trans kl) la
      (fun X xs xl Y ys yl => lo X xs ((eη _).trans xl) Y ys ((eη _).trans yl))
      (fun X xs xl => hi X xs ((eη _).trans xl))
  let P := A.powersetCard l
  let Z := fun Q : Finset U => ({Q}:Finset (Finset U)) ×ˢ H Q
  have hm (Q) (hq : Q∈P\F) : ((Z Q).card:ℝ)≤exp (-κ*r)*(B.card.choose r:ℝ) := by
    obtain ⟨qp,nf⟩ := mem_sdiff.mp hq
    have good : Lower Q B T b d' := by by_contra h; exact nf (mem_filter.mpr ⟨qp,h⟩)
    have sub := (mem_powersetCard.mp qp).1
    have g' := swap Q B T S b d' (fun x hx => sym x (sub hx)) good
    have m := second V U B Q S p d' r pp p1 dp (by dsimp [d']; nlinarith only [dhi,mul_pos gp pp])
      ((le_max_right ..).trans kr) rb g' (fun Y ys yl => smallUpper Q qp Y ys ((bη _).trans yl))
    simpa only [Z,card_product,card_singleton,one_mul] using m
  let bad := (P ×ˢ B.powersetCard r).filter (fun z => ¬Lower z.1 z.2 T θ (d-g*p))
  have cover : bad⊆(F ×ˢ B.powersetCard r)∪((P\F).biUnion Z) := by
    rintro ⟨Q,Y⟩ hz
    obtain ⟨qY,fail⟩ := mem_filter.mp hz
    obtain ⟨qp,yb⟩ := mem_product.mp qY
    by_cases qf : Q∈F
    · exact mem_union_left _ (mem_product.mpr ⟨qf,yb⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨Q,mem_sdiff.mpr ⟨qp,qf⟩,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨yb,?_⟩⟩⟩
      intro good
      have qs := (mem_powersetCard.mp qp).1
      have ys := (mem_powersetCard.mp yb).1
      have rev := swap Y Q S T θ (d'-g/2*p) (fun y hy x hx => (sym x (qs hx) y (ys hy)).symm) good
      exact fail ((show d'-g/2*p=d-g*p by dsimp [d']; ring) ▸ rev)
  have sc : ((P\F).card:ℝ)≤(A.card.choose l:ℝ) := by exact_mod_cast (card_le_card (sdiff_subset : P\F⊆P)).trans_eq (card_powersetCard ..)
  have m := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_product,card_powersetCard] at m
  have h := sum_le_sum (s:=P\F) hm
  simp only [sum_const,nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_right fm (Nat.cast_nonneg (α:=ℝ) (B.card.choose r))
  have h2 := mul_le_mul_of_nonneg_right sc (show 0≤exp (-κ*r)*(B.card.choose r:ℝ) by positivity)
  have m' : (bad.card:ℝ)≤F.card*(B.card.choose r:ℝ)+∑ Q∈P\F,((Z Q).card:ℝ) := by exact_mod_cast m
  dsimp only
  change (bad.card:ℝ)≤_
  linarith only [m',h,h1,h2]
theorem sample (θ g κ : ℝ) (hp : 0<θ) (gp : 0<g) (cp : 0<κ) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (A : Finset U) (B : Finset V) (T : U → Finset V) (S : V → Finset U),
      (∀ x∈A,∀ y∈B,y∈T x ↔ x∈S y) → ∀ (p d : ℝ) (l r : ℕ),0<p → p≤1 → g*p/2≤d → d≤2*p →
      C≤p*l → C≤p*r → 2*l≤A.card → 2*r≤B.card → Lower A B T η d → Upper A B T η (2*p) →
      (∀ Q∈A.powersetCard l,Upper B Q S η (2*p)) →
      let bad := (A.powersetCard l ×ˢ B.powersetCard r).filter
        (fun z => ¬Lower z.1 z.2 T θ (d-g*p))
      (bad.card:ℝ)≤(exp (-κ*l)+exp (-κ*r))*(A.card.choose l:ℝ)*(B.card.choose r:ℝ) := by
  obtain ⟨η,C,ep,Cp,all⟩ := universal θ g κ hp gp cp
  exact ⟨η,C,ep,Cp,all U V⟩
end TwoSidedSampling
