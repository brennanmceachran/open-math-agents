import contributions.Erdos559.SteinerLayerTrees

namespace SteinerUniversalTrees
open Finset Filter Real SteinerSampling SteinerLayerDegrees SteinerRichBlocks SteinerPowerHost

/-- Uniform over the matching layers, the large test set chosen after sampling,
and all trees of the indicated degree and linear order. -/
theorem whp (q k d : ℕ) (qp : 0<q) (γ η : ℝ) (gp : 0<γ) (loss : η≤γ/4)
    (width : (k:ℝ)≤γ*q/4) :
    ∃ β : ℝ, 0<β ∧ ∀ᶠ N : ℕ in atTop, ∀ (z : ℕ) (Y : Finset (Finset (Fin N)))
      (M : Fin z → Finset (Finset (Fin N))),
      (∀ i,M i⊆Y ∧ (M i:Set (Finset (Fin N))).PairwiseDisjoint id ∧
        (∀ B∈M i,B.card=q) ∧ (1-η)*N≤((SteinerAlmostMatchings.covers (M i)).card:ℝ)) →
      ∃ E⊆(ground M).powerset, (∑ X∈E,wt (ground M) X (log N/N))≤z*exp (-(N:ℝ)) ∧
      ∀ X∈(ground M).powerset\E, ∀ i,∀ S : Finset (Fin N), γ*N≤S.card →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
        T.IsTree → (∀ w,T.degree w≤d) → 2*(Fintype.card W:ℝ)≤β*N →
        ∃ f : (W × Fin k) ↪ ↑S, (∃ g : W ↪ Finset (Fin N),
        (∀ w,g w∈rich (M i) S k ∧ ∀ j,(f (w,j):Fin N)∈g w) ∧
        ∀ a b,T.Adj a b → (layer M X i).Adj (g a) (g b)) ∧ ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) →
          (gamma M X Y).Adj (f a) (f b) := by
  classical
  let C := 2*(d+2)+2
  let β := γ/(4*q*(C:ℝ))
  have cp : 0<C := by dsimp [C]; omega
  have bp : 0<β := by dsimp [β]; positivity
  refine ⟨β,bp,?_⟩
  have Nbig := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/β)
  filter_upwards [SteinerJointScale.uniform_joints β bp,Nbig] with N hit large
  intro z Y M mat
  have sizes (i) : (M i).card≤N := by
    have h := card_le_univ ((M i).biUnion id)
    rw [card_biUnion (mat i).2.1] at h
    simp only [id_eq,sum_const_nat (mat i).2.2.1,Fintype.card_fin] at h
    exact (Nat.le_mul_of_pos_right _ qp).trans h
  obtain ⟨E,eU,mass,allX⟩ := hit (Finset (Fin N)) z M sizes
  refine ⟨E,eU,mass,?_⟩
  intro X hx i S big W fw dw T dt tree deg ord
  let s := ⌈β*N⌉₊
  have richSize := many (M i) S q k γ η (mat i).2.1 (mat i).2.2.1 gp.le loss width
    (by simpa using (mat i).2.2.2) (by simpa using big)
  simp only [Fintype.card_fin] at richSize
  have low : 1≤β*N := by
    change 1/β≤(N:ℝ) at large
    linarith only [(div_le_iff₀ bp).mp large]
  have bs : (s:ℝ)≤2*(β*N) := by
    have h := Nat.ceil_lt_add_one (show 0≤β*N by positivity)
    change (s:ℝ)<_ at h
    linarith
  have eq : β*(4*q*(C:ℝ))=γ := div_mul_cancel₀ _ (by positivity)
  have room : C*s≤(rich (M i) S k).card := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    have pos : 0<(q:ℝ) := by exact_mod_cast qp
    apply (le_of_mul_le_mul_left (a:=(q:ℝ)) _ pos)
    nlinarith only [mul_le_mul_of_nonneg_left bs (mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) C)),richSize,
      (show β*(4*q*(C:ℝ))*N=γ*N by rw [eq])]
  apply SteinerLayerTrees.embed M X Y i S k s d (mat i).1 (mat i).2.1 room _ T tree deg
  · have sz : (2*Fintype.card W:ℕ) ≤ s := by
      exact_mod_cast ord.trans (Nat.le_ceil (β*N))
    have : Nonempty W := tree.connected.nonempty
    have := Fintype.card_pos (α:=W)
    omega
  · apply SteinerLayerTrees.layer_joint M X i _ (filter_subset ..)
    intro A ha D hd dis as ds
    exact allX X hx i A ha D hd dis ((Nat.le_ceil _).trans (Nat.cast_le.mpr as)) ((Nat.le_ceil _).trans (Nat.cast_le.mpr ds))

#print axioms whp
end SteinerUniversalTrees
