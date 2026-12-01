import contributions.Erdos559.SamplingLoss
namespace FlexibleSampling
open Finset Real InheritanceTypicalRows
open scoped Classical
variable {V : Type*} [DecidableEq V]
def seconds (B : Finset V) (two : Bool) (q : ℕ) := if two then B.powersetCard q else {B}
def pairs (A B : Finset V) (two : Bool) (q : ℕ) := A.powersetCard q ×ˢ seconds B two q
noncomputable def failed (A B : Finset V) (two : Bool) (q : ℕ) (T : V → Finset V) (θ a : ℝ) :=
  (pairs A B two q).filter (fun z => ¬Lower z.1 z.2 T θ a)

theorem universal (θ g κ : ℝ) (hp : 0<θ) (gp : 0<g) (cp : 0<κ) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (V : Type*) [DecidableEq V] (A B : Finset V) (T : V → Finset V),
      (∀ x∈A,∀ y∈B,y∈T x ↔ x∈T y) → ∀ (p d : ℝ) (q : ℕ),0<p → p≤1 → d≤2*p → C≤p*q →
      2*q≤A.card → 2*q≤B.card → Lower A B T η d → Upper A B T η (2*p) →
      (∀ Q∈A.powersetCard q,Upper B Q T η (2*p)) → ∀ two,
      ((failed A B two q T θ (d-g*p)).card:ℝ)≤2*exp (-κ*q)*(pairs A B two q).card := by
  classical
  obtain ⟨e,C,ep,Cp,one⟩ := OneSidedSampling.universal θ g κ hp gp cp
  obtain ⟨f,D,fp,Dp,both⟩ := TwoSidedSampling.universal θ g κ hp gp cp
  let η := min e f
  refine ⟨η,max C D,lt_min ep fp,Cp.trans_le (le_max_left ..),?_⟩
  intro V _ A B T sym p d q pp p1 dc room qa qb lower upper small two
  by_cases low : d-g*p≤0
  · have empty : failed A B two q T θ (d-g*p)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (mem_filter.mp hz).2 (SamplingLoss.nonpositive z.1 z.2 T θ _ low)
    rw [empty,card_empty,Nat.cast_zero]; positivity
  have dp : 0≤d := by nlinarith only [low,mul_pos gp pp]
  have U {A' B' : Finset V} {η' : ℝ} (u : Upper A' B' T η (2*p)) (relax : η≤η') : Upper A' B' T η' (2*p) :=
    fun X xs xl => u X xs ((mul_le_mul_of_nonneg_right relax (Nat.cast_nonneg _)).trans xl)
  cases two with
  | false =>
    let F := (A.powersetCard q).filter (fun Q => ¬Lower Q B T θ (d-g*p))
    have ident : failed A B false q T θ (d-g*p)=F ×ˢ {B} := by
      ext ⟨Q,Y⟩
      simp only [failed,pairs,seconds,Bool.false_eq_true,if_false,mem_filter,mem_product,mem_singleton,F]
      constructor
      · rintro ⟨⟨hq,rfl⟩,bad⟩; exact ⟨⟨hq,bad⟩,rfl⟩
      · rintro ⟨⟨hq,bad⟩,rfl⟩; exact ⟨⟨hq,rfl⟩,bad⟩
    have h := one V V A B T p d q pp p1 dp dc ((le_max_left ..).trans room) qa
      (SamplingLoss.mono lower (min_le_left ..) le_rfl) (U upper (min_le_left ..))
    change (F.card:ℝ)≤_ at h
    rw [ident]
    simp only [pairs,seconds,Bool.false_eq_true,if_false,card_product,card_singleton,mul_one,card_powersetCard]
    linarith only [h,mul_nonneg (exp_pos (-κ*q)).le (Nat.cast_nonneg (α:=ℝ) (A.card.choose q))]
  | true =>
    have h := both V V A B T T sym p d q q pp p1 (by linarith only [low,mul_pos gp pp]) dc
      ((le_max_right ..).trans room) ((le_max_right ..).trans room) qa qb
      (SamplingLoss.mono lower (min_le_right ..) le_rfl) (U upper (min_le_right ..))
      (fun Q hq => U (small Q hq) (min_le_right ..))
    simp only [failed,pairs,seconds,if_true,card_product,card_powersetCard,Nat.cast_mul]
    convert h using 1 <;> ring
theorem bound (θ g κ : ℝ) (hp : 0<θ) (gp : 0<g) (cp : 0<κ) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ ∀ (A B : Finset V) (T : V → Finset V),
      (∀ x∈A,∀ y∈B,y∈T x ↔ x∈T y) → ∀ (p d : ℝ) (q : ℕ),0<p → p≤1 → d≤2*p → C≤p*q →
      2*q≤A.card → 2*q≤B.card → Lower A B T η d → Upper A B T η (2*p) →
      (∀ Q∈A.powersetCard q,Upper B Q T η (2*p)) → ∀ two,
      ((failed A B two q T θ (d-g*p)).card:ℝ)≤2*exp (-κ*q)*(pairs A B two q).card := by
  obtain ⟨η,C,ep,Cp,all⟩ := universal θ g κ hp gp cp
  exact ⟨η,C,ep,Cp,all V⟩
end FlexibleSampling
