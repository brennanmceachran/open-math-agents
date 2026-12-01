import contributions.Erdos559.SteinerReservoir
namespace InheritanceUniformUnion
open Finset Real SteinerSampling
variable {I : Type*} [DecidableEq I]
theorem combine (N : ℕ) (S : Finset I) (p : ℝ) (pp : 0≤p) (p1 : p≤1)
    (indices : Finset ((Finset (Fin N) × Finset (Fin N)) × Bool))
    (bad : ((Finset (Fin N) × Finset (Fin N)) × Bool) → Finset (Finset I))
    (sub : ∀ i∈indices,bad i⊆S.powerset) (mass : ∀ i∈indices,(∑ X∈bad i,wt S X p)≤exp (-(3*(N:ℝ)))) :
    let E := indices.biUnion bad
    E⊆S.powerset ∧ (∑ X∈E,wt S X p)≤2*exp (-(N:ℝ)) ∧ ∀ X∈S.powerset\E,∀ i∈indices,X∉bad i := by
  classical
  have count : indices.card≤2*4^N := by
    apply (card_le_univ _).trans_eq
    simp [←mul_pow,Nat.mul_comm]
  have two : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have four : (4:ℝ)≤exp 2 := by rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith only [two,sq_nonneg (exp 1-2)]
  have cap : (indices.card:ℝ)≤2*exp ((N:ℝ)*2) := by
    apply (show (indices.card:ℝ)≤2*(4:ℝ)^N by exact_mod_cast count).trans
    rw [exp_nat_mul]; gcongr
  refine ⟨biUnion_subset.mpr sub,?_,fun X hx i hi h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,h⟩)⟩
  apply (family_union S p pp p1 indices bad _ mass).trans
  calc _ ≤ 2*exp ((N:ℝ)*2)*exp (-(3*(N:ℝ))) := mul_le_mul_of_nonneg_right cap (exp_pos _).le
       _ = _ := by rw [mul_assoc,←exp_add]; congr 2; ring
end InheritanceUniformUnion
