import contributions.Erdos559.BinomialCutDegrees

/-! The occupancy bound in the two-bucket argument of Draganić–Petrova,
Theorem 3.11. The conclusion is uniform in the embedded prefix and subgraph. -/
namespace CycleReserve
open Finset SteinerBinomialCoupling BinomialLargeCuts SteinerSampling Real
def Cuts {N : ℕ} (X : Finset (Finset (Fin N))) (p : ℝ) :=
  ∀ A B : Finset (Fin N),12*(N:ℝ)≤p*A.card*B.card →
    ((X∩cross A B).card:ℝ)<2*p*A.card*B.card

theorem crowded {N : ℕ} {X : Finset (Finset (Fin N))} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (sub : G≤graph X) (p τ : ℝ) (cut : Cuts X p)
    (A B : Finset (Fin N)) (k : ℕ) (bsmall : B.card≤k) (kn : k≤N)
    (scale : 4*p*k≤τ) (many : ∀ a∈A,τ≤(B.filter (G.Adj a)).card) :
    p*A.card*k<12*N := by
  classical
  obtain ⟨B',inc,_,sz⟩ := exists_subsuperset_card_eq (subset_univ B) bsmall (by simpa using kn)
  by_contra! big
  have hit := cut A B' (by rwa [sz])
  rw [sz] at hit
  have low (a) (ha : a∈A) : τ≤((B'.filter (G.Adj a)).card:ℝ) :=
    (many a ha).trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ inc)))
  have sumlow := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul] at sumlow
  have high : (∑ a∈A,((B'.filter (G.Adj a)).card:ℝ)) ≤ 2*((X∩cross A B').card:ℝ) := by
    exact_mod_cast BinomialCutDegrees.count X G sub A B'
  nlinarith only [sumlow,high,hit,mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem fallback {N : ℕ} {X : Finset (Finset (Fin N))} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (sub : G≤graph X) (p τ : ℝ) (p0 : 0≤p) (cut : Cuts X p)
    {V : Type*} [DecidableEq V] (T : Finset V) (anchor : V → Fin N) (B : Finset (Fin N))
    (k : ℕ) (bsmall : B.card≤k) (kn : k≤N) (scale : 4*p*k≤τ)
    (fiberBound : ∀ a∈T.image anchor,(T.filter (fun v => anchor v=a)).card≤3)
    (many : ∀ v∈T,τ≤(B.filter (G.Adj (anchor v))).card) : p*T.card*k<36*N := by
  classical
  have size := card_le_mul_card_image T 3 fiberBound
  have few := crowded G sub p τ cut (T.image anchor) B k bsmall kn scale
    (by rintro a ha; obtain ⟨v,hv,rfl⟩ := mem_image.mp ha; exact many v hv)
  have cap : (T.card:ℝ)≤3*((T.image anchor).card:ℝ) := by exact_mod_cast size
  nlinarith only [few,mul_le_mul_of_nonneg_right cap (mul_nonneg p0 (Nat.cast_nonneg (α:=ℝ) k))]

#print axioms crowded
#print axioms fallback
end CycleReserve
