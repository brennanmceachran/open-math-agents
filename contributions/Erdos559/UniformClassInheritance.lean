import contributions.Erdos559.NeighborhoodInheritanceHost
namespace UniformClassInheritance
open Finset Real Filter SparseRamseySlicing SteinerSampling SteinerBinomialCoupling
open scoped Classical
def good {N : ℕ} (X : Finset (Finset (Fin N))) (p e β γ θ : ℝ) (n : ℕ) :=
  let q := ⌊γ*n*p/20⌋₊
  ∀ A B : Finset (Fin N),Disjoint A B → A.card=n → B.card=n →
  ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G ≤ graph X → RegularPair G p e A B →
    ∃ D : Finset (Fin N),(D.card:ℝ) ≤ β*n ∧ ∀ v∉A∪B∪D,∀ Y⊆A,Y.card=q → (∀ y∈Y,(graph X).Adj v y) →
      (RegularPair G p θ Y B ∧ |(G.edgeDensity Y B:ℝ)-(G.edgeDensity A B:ℝ)| ≤ θ*p) ∧
      ∀ w∉A∪B∪D,∀ Z⊆B,Z.card=q → (∀ z∈Z,(graph X).Adj w z) →
        RegularPair G p θ Y Z ∧ |(G.edgeDensity Y Z:ℝ)-(G.edgeDensity A B:ℝ)| ≤ θ*p

noncomputable def rate (N : ℕ) := (N+1:ℝ)*((N+1:ℝ)^2*(2*exp (-6*log N))+2*exp (-(N:ℝ)))

/-- One event covers all linear class sizes, even when a coloring determines
their size after exposure. The density may vary above the displayed power. -/
theorem whp (β γ θ ξ : ℝ) (bp : 0<β) (b1 : β≤1) (gp : 0<γ) (g1 : γ≤1) (tp : 0<θ) (t1 : θ≤1)
    (xp : 0<ξ) (xh : ξ<1/2) :
    ∃ e : ℝ,0 < e ∧ ∀ α : ℝ,0 < α → ∀ᶠ N : ℕ in atTop,
      ∀ p : ℝ,(N:ℝ)^(-1/2+ξ) ≤ p → p ≤ 1 →
        let S := allEdges (Fin N)
        ∃ E⊆S.powerset,(∑ X∈E,wt S X p) ≤ rate N ∧
          ∀ X∈S.powerset\E,∀ n,⌊α*N⌋₊ ≤ n → n ≤ N → good X p e β γ θ n := by
  classical
  obtain ⟨e,ep,run⟩ := NeighborhoodInheritanceHost.bySize β γ θ ξ bp b1 gp g1 tp t1 xp xh
  refine ⟨e,ep,fun α ap => ?_⟩
  filter_upwards [run α ap] with N pick
  intro p above atMost
  let S := allEdges (Fin N)
  let I := (range (N+1)).filter (fun n => ⌊α*N⌋₊ ≤ n)
  let cost := (N+1:ℝ)^2*(2*exp (-6*log N))+2*exp (-(N:ℝ))
  have cp : 0 ≤ cost := by dsimp [cost]; positivity
  have prob : 0 ≤ p := (rpow_nonneg (Nat.cast_nonneg _) _).trans above
  let E (n : ℕ) := if hn : n∈I then (pick p above atMost n (mem_filter.mp hn).2).choose else ∅
  have cert (n) (hn : n∈I) : E n⊆S.powerset ∧ (∑ X∈E n,wt S X p) ≤ cost ∧
      ∀ X∈S.powerset\E n,good X p e β γ θ n := by
    simp only [E,dif_pos hn,good,S,cost]
    exact (pick p above atMost n (mem_filter.mp hn).2).choose_spec
  have cnt : (I.card:ℝ) ≤ (N+1:ℝ) := by exact_mod_cast (card_le_card (show I ⊆ range (N+1) from filter_subset ..)).trans_eq (card_range (N+1))
  refine ⟨I.biUnion E,biUnion_subset.mpr (fun n hn => (cert n hn).1),
    (family_union S p prob atMost I E cost (fun n hn => (cert n hn).2.1)).trans (mul_le_mul_of_nonneg_right cnt cp),?_⟩
  intro X hx n lower upper
  have hn : n∈I := mem_filter.mpr ⟨mem_range.mpr (by omega),lower⟩
  exact (cert n hn).2.2 X (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨n,hn,h⟩)⟩)
end UniformClassInheritance
