import contributions.Erdos559.SteinerLayerCuts

namespace SteinerLayerJoint
open Finset SteinerSampling SteinerLayerDegrees SteinerLayerCuts
variable {B : Type*} [DecidableEq B] {z : ℕ} (M : Fin z → Finset B)

/-- A uniform estimate over all layers and all choices of the two disjoint sets,
including sets chosen after the layer graphs have been inspected. -/
theorem joint (N k : ℕ) (sizes : ∀ i,(M i).card≤N) (r : ℝ) (r0 : 0≤r) (r1 : r≤1) :
    ∃ E⊆(ground M).powerset,
      (∑ X∈E,wt (ground M) X r) ≤ (z:ℝ)*4^N*(1-r)^(k*k) ∧
      ∀ X∈(ground M).powerset\E, ∀ i, ∀ A⊆M i, ∀ D⊆M i,
        Disjoint A D → k≤A.card → k≤D.card →
        ∃ a∈A, ∃ d∈D, (i,({a,d}:Finset B))∈X := by
  classical
  let pairs (i : Fin z) := ((M i).powerset ×ˢ (M i).powerset).filter
      (fun e => Disjoint e.1 e.2 ∧ k≤e.1.card ∧ k≤e.2.card)
  let keys := univ.biUnion (fun i => ({i}:Finset (Fin z)) ×ˢ pairs i)
  let ev (t : Fin z × (Finset B × Finset B)) :=
    (ground M).powerset.filter (fun X => Disjoint X (cut t.1 t.2.1 t.2.2))
  have inside (t : Fin z × (Finset B × Finset B)) (ht : t∈keys) : t.2∈pairs t.1 := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp ht
    obtain ⟨hi,hp⟩ := mem_product.mp h
    rwa [mem_singleton.mp hi]
  have one (t) (ht : t∈keys) : (∑ X∈ev t,wt (ground M) X r) ≤ (1-r)^(k*k) := by
    obtain ⟨hp,dis,ka,kd⟩ := mem_filter.mp (inside t ht)
    obtain ⟨ha,hd⟩ := mem_product.mp hp
    dsimp only [ev]
    rw [no_cross_mass M t.1 _ _ (mem_powerset.mp ha) (mem_powerset.mp hd) dis]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.mul_le_mul ka kd)
  have bound : keys.card ≤ z*4^N := by
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _i : Fin z, 4^N := by
           apply sum_le_sum
           intro i _
           have h := card_le_card (filter_subset (fun e : Finset B × Finset B =>
             Disjoint e.1 e.2 ∧ k≤e.1.card ∧ k≤e.2.card) ((M i).powerset ×ˢ (M i).powerset))
           simp only [card_product,card_powerset,←Nat.mul_pow] at h
           have hi : (pairs i).card≤4^N := h.trans (Nat.pow_le_pow_right (by decide) (sizes i))
           simpa using hi
         _ = _ := by simp
  refine ⟨keys.biUnion ev,biUnion_subset.mpr (fun _ _ => filter_subset ..),?_,?_⟩
  · apply (family_union (ground M) r r0 r1 keys ev _ one).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (pow_nonneg (by linarith) _)
  · intro X hx i A ha D hd dis ka kd
    by_contra! non
    apply (mem_sdiff.mp hx).2
    refine mem_biUnion.mpr ⟨(i,A,D),mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr
      ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ha,mem_powerset.mpr hd⟩,
        dis,ka,kd⟩⟩⟩,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,?_⟩⟩
    apply disjoint_left.mpr
    intro e he hc
    obtain ⟨⟨a,d⟩,hp,rfl⟩ := mem_image.mp hc
    exact non a (mem_product.mp hp).1 d (mem_product.mp hp).2 he

#print axioms joint
end SteinerLayerJoint
