import contributions.Erdos559.InheritanceWeights

namespace InheritanceLevelTests
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable def levels (B : Finset V) (K : ℕ) (w : V → ℝ) (i : Fin K) :=
  B.filter (fun x => i.val<⌊K*w x⌋₊)

theorem count (B : Finset V) (K : ℕ) (w : V → ℝ) (x : V) (hx : x∈B) (hi : w x≤1) :
    ((univ:Finset (Fin K)).filter (fun i => x∈levels B K w i)).card=⌊K*w x⌋₊ := by
  have lim : ⌊K*w x⌋₊≤K := Nat.floor_le_of_le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (sub_nonneg.mpr hi)])
  let f (j : Fin ⌊K*w x⌋₊) : Fin K := ⟨j.val,j.isLt.trans_le lim⟩
  have eq : univ.filter (fun i => x∈levels B K w i)=univ.image f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,levels,hx,mem_image]
    exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,fun ⟨j,eq⟩ => eq ▸ j.isLt⟩
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun a : Fin K => a.val) e)
  rw [eq,card_image_of_injective _ inj]
  simp

theorem lower (B T : Finset V) (K : ℕ) (kp : 0<K) (w : V → ℝ) (ww : ∀ x∈B,0≤w x ∧ w x≤1)
    (d η : ℝ) (dp : 0≤d) (ep : 0≤η)
    (test : ∀ i,η*B.card≤(levels B K w i).card → d*(levels B K w i).card≤(T∩levels B K w i).card) :
    d*((∑ x∈B,w x)-(η+1/(K:ℝ))*B.card)≤∑ x∈T∩B,w x := by
  have Kp : 0<(K:ℝ) := Nat.cast_pos.mpr kp
  let v (x : V) := ((((univ:Finset (Fin K)).filter (fun i => x∈levels B K w i)).card:ℝ)/(K:ℝ))
  have approx (x) (hx : x∈B) : v x≤w x ∧ w x≤v x+1/K := by
    dsimp [v]; rw [count _ _ _ _ hx (ww x hx).2]
    constructor
    · exact (div_le_iff₀ Kp).mpr (by simpa only [mul_comm (w x) (K:ℝ)] using Nat.floor_le (mul_nonneg Kp.le (ww x hx).1))
    · rw [←add_div,le_div_iff₀ Kp]
      simpa only [mul_comm (w x) (K:ℝ)] using (Nat.lt_floor_add_one ((K:ℝ)*w x)).le
  have L := InheritanceWeights.weighted B T K kp (levels B K w) d η dp ep (fun _ => filter_subset ..) test
  have err := sum_le_sum (s:=B) (fun x hx => (approx x hx).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at err
  apply le_trans _ (L.trans (sum_le_sum (fun x hx => (approx x (mem_inter.mp hx).2).1)))
  apply mul_le_mul_of_nonneg_left _ dp
  change _≤(∑ x∈B,v x)-η*B.card
  linarith only [err]
end InheritanceLevelTests
