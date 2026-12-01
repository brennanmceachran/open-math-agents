import contributions.Erdos559.RegularWitnessPool
namespace InheritanceModes
open Finset InheritanceCoverLaw InheritanceObstructions RegularWitnessPool FlexibleSampling SparseRamseySlicing SteinerBinomialCoupling
open scoped Classical
variable {N : ℕ}
def Tests (X : Finset (Finset (Fin N))) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A B : Finset (Fin N)) (p θ : ℝ) (q r : ℕ) (two : Bool) :=
  ∃ D : Finset (Fin N),D.card<2*r-1 ∧ ∀ v w,outside (zones A B) (v,w) → Disjoint (ends (v,w)) D →
    ∀ Y Z,(Y,Z)∈pairs A B two q → (∀ y∈Y,(graph X).Adj v y) →
    (two=true → ∀ z∈Z,(graph X).Adj w z) → RegularPair G p θ Y Z ∧
      |(G.edgeDensity Y Z:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p

theorem combine (X : Finset (Finset (Fin N))) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A B : Finset (Fin N)) (p θ β : ℝ) (q r n : ℕ) (budget : 4*(r:ℝ)≤β*n)
    (modes : ∀ two,Tests X G A B p θ q r two) :
    ∃ D : Finset (Fin N),(D.card:ℝ)≤β*n ∧ ∀ v∉A∪B∪D,∀ Y⊆A,Y.card=q → (∀ y∈Y,(graph X).Adj v y) →
      (RegularPair G p θ Y B ∧ |(G.edgeDensity Y B:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p) ∧
      ∀ w∉A∪B∪D,∀ Z⊆B,Z.card=q → (∀ z∈Z,(graph X).Adj w z) →
        RegularPair G p θ Y Z ∧ |(G.edgeDensity Y Z:ℝ)-(G.edgeDensity A B:ℝ)|≤θ*p := by
  obtain ⟨D,ds,one⟩ := modes false
  obtain ⟨F,fs,two⟩ := modes true
  refine ⟨D∪F,(Nat.cast_le.mpr (show (D∪F).card≤4*r by have h := card_union_le D F; omega)).trans (by exact_mod_cast budget),?_⟩
  intro v hv Y ya yc yv
  have out (w) (hw : w∉A∪B∪(D∪F)) : outside (zones A B) (v,w) := by
    intro b t
    cases b <;> cases t <;> simp_all only [zones,InheritanceStars.center,Bool.false_eq_true,if_false,if_true,mem_union,not_or] <;> trivial
  have clear (w) (hw : w∉A∪B∪(D∪F)) : Disjoint (ends (v,w)) (D∪F) := by
    apply disjoint_left.mpr
    intro x hx hin
    simp only [ends,mem_insert,mem_singleton] at hx
    exact hx.elim (fun e => hv (mem_union_right _ (e ▸ hin))) (fun e => hw (mem_union_right _ (e ▸ hin)))
  constructor
  · exact one v v (out v hv) ((clear v hv).mono_right subset_union_left) Y B
      (mem_product.mpr ⟨mem_powersetCard.mpr ⟨ya,yc⟩,mem_singleton_self _⟩) yv (by simp)
  · intro w hw Z zb zc zw
    exact two v w (out w hw) ((clear w hw).mono_right subset_union_right) Y Z
      (mem_product.mpr ⟨mem_powersetCard.mpr ⟨ya,yc⟩,mem_powersetCard.mpr ⟨zb,zc⟩⟩) yv (fun _ => zw)
end InheritanceModes
