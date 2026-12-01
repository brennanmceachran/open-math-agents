import contributions.Erdos559.InheritedZoneTuple
import contributions.Erdos559.UniformClassInheritance
namespace InheritedCellsReady
open Finset ReservedZoneEmbedding SparseRamseySlicing SteinerBinomialCoupling
open scoped Classical
variable {N : ℕ}
/-- Explicit simultaneous cleaning with half of each original equal-sized
class retained. The starting density is at least densityp. -/
theorem prepare (X : Finset (Finset (Fin N))) (F : SimpleGraph (Fin N)) [DecidableRel F.Adj]
    (sub : F ≤ graph X) (p e e₀ γ density θ : ℝ) (pp : 0 ≤ p) (ep : 0 ≤ e) (ee : e ≤ e₀)
    (small : e ≤ 1/4000) (loss : e ≤ density/2) (theta : θ ≤ density/2)
    (n : ℕ) (large : 100 ≤ n) (event : UniformClassInheritance.good X p e₀ (1/4000) γ θ n)
    (P : Cell → Finset (Fin N)) (size : ∀ i,(P i).card=n)
    (sep : Pairwise (fun i j => Disjoint (P i) (P j)))
    (reg : ∀ i j,i≠j → RegularPair F p e (P i) (P j))
    (den : ∀ i j,i≠j → density*p ≤ (F.edgeDensity (P i) (P j):ℝ)) :
    ∃ Z : Cell → Finset (Fin N),(∀ i,Z i⊆P i ∧ n/2+1 ≤ (Z i).card) ∧
      Ready F Z ⌊γ*n*p/20⌋₊ (density/2*p*(n/2:ℕ)) p θ (density/2) := by
  classical
  let b := ⌈e*n⌉₊
  let t := ⌊(1/4000:ℝ)*n⌋₊
  have npos : (100:ℝ) ≤ n := by exact_mod_cast large
  have half : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have num : Fintype.card Cell=21 := by simp [Cell,TwentyZones.Key,Fintype.card_option,Fintype.card_prod]
  have br : (b:ℝ) < e*n+1 := Nat.ceil_lt_add_one (mul_nonneg ep (Nat.cast_nonneg _))
  have tr : (t:ℝ) ≤ (1/4000:ℝ)*n := Nat.floor_le (by positivity)
  have smalln := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) n)
  apply InheritedZoneTuple.prepare F (graph X) sub P sep n (n/2) b t _ p e θ (density/2*p) (density/2) ep
    (mul_nonneg (ep.trans loss) pp) size (by linarith only [smalln,half,npos]) (Nat.le_ceil _)
  · rw [Fintype.card_prod,num]
    have up : 2*(n/2:ℕ) ≤ n := by omega
    have up' : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast up
    exact_mod_cast (show ((n/2:ℕ):ℝ)+1+21*b+(21*21)*t ≤ n by linarith only [br,tr,smalln,npos,up'])
  · exact reg
  · intro i j ne
    exact (show density/2*p+e*p ≤ density*p by linarith only [mul_le_mul_of_nonneg_right loss pp]).trans (den i j ne)
  · intro i j ne
    exact (show density/2*p+θ*p ≤ density*p by linarith only [mul_le_mul_of_nonneg_right theta pp]).trans (den i j ne)
  · intro i j ne
    have relax : RegularPair F p e₀ (P i) (P j) := by
      intro A ha B hb as bs
      exact (reg i j ne A ha B hb ((mul_le_mul_of_nonneg_right ee (Nat.cast_nonneg _)).trans as)
        ((mul_le_mul_of_nonneg_right ee (Nat.cast_nonneg _)).trans bs)).trans (mul_le_mul_of_nonneg_right ee pp)
    obtain ⟨D,cap,good⟩ := event (P i) (P j) (sep ne) (size i) (size j) F sub relax
    refine ⟨D,Nat.le_floor cap,?_⟩
    intro x hx y hy A ha B hb ac bc ax by'
    exact (good x hx A ha ac ax).2 y hy B hb bc by'
end InheritedCellsReady
