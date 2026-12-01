import contributions.Erdos559.CubeRamseyHost
import contributions.Erdos559.CubeRamseyScale
import contributions.Erdos559.SteinerLayerTrees

/-! The high-probability monochromatic tree blow-up property, Lemma 6.4 of
Draganić–Petrova, for the actual matching layers of the sampled host. -/
namespace SteinerMonochromaticTrees
open Finset Filter Real JointExpander CubeColoredTrees CubeRamseyHost
open SteinerSampling SteinerLayerDegrees SteinerPowerHost SteinerRichBlocks

theorem whp (C d k : ℕ) (cp : 0<C) (dp : 0<d) (kp : 0<k) (γ η : ℝ) (gp : 0<γ)
    (width : (fiberSize d k:ℝ)≤γ*C/4) (loss : η≤γ/4) :
    ∃ β : ℝ,0<β ∧ ∀ᶠ N : ℕ in atTop,∀ (z : ℕ) (Y : Finset (Finset (Fin N)))
      (M : Fin z → Finset (Finset (Fin N))),
      (∀ i,M i⊆Y ∧ (M i:Set (Finset (Fin N))).PairwiseDisjoint id ∧ (∀ B∈M i,B.card=C) ∧
        (1-η)*N≤((SteinerAlmostMatchings.covers (M i)).card:ℝ)) →
      ∃ E⊆(ground M).powerset,(∑ X∈E,wt (ground M) X (log N/N))≤z*exp (-(N:ℝ)) ∧
      ∀ X∈(ground M).powerset\E,∀ (red blue : SimpleGraph (Fin N)), gamma M X Y≤red⊔blue →
        ∀ i,∀ S : Finset (Fin N),γ*N≤S.card →
          let R := rich (M i) S (fiberSize d k)
          let A := fun B : Finset (Fin N) => B∩S
          Universal blue R A k ⌊β*N⌋₊ d ∨ Universal red R A k ⌊β*N⌋₊ d := by
  classical
  obtain ⟨β,bp,large⟩ := CubeRamseyScale.parameters C k d cp dp γ gp
  refine ⟨β,bp,?_⟩
  filter_upwards [large,SteinerJointScale.uniform_joints β bp,eventually_ge_atTop 1] with N large cut pos
  intro z Y M mat
  have : NeZero N := ⟨by omega⟩
  have sizes (i) : (M i).card≤N := by
    have h := card_le_univ ((M i).biUnion id)
    rw [card_biUnion (mat i).2.1] at h
    simp only [id_eq,sum_const_nat (mat i).2.2.1,Fintype.card_fin] at h
    exact (Nat.le_mul_of_pos_right _ cp).trans h
  obtain ⟨E,sub,mass,hit⟩ := cut (Finset (Fin N)) z M sizes
  refine ⟨E,sub,mass,?_⟩
  intro X hx red blue color i S cardS
  let R := rich (M i) S (fiberSize d k)
  have incl : R⊆M i := filter_subset ..
  have rsize := many (M i) S C (fiberSize d k) γ η (mat i).2.1 (mat i).2.2.1 gp.le loss width
    (by simpa using (mat i).2.2.2) (by simpa using cardS)
  simp only [Fintype.card_fin] at rsize
  have joint := SteinerLayerTrees.layer_joint M X i R incl ⌈β*N⌉₊ (fun A hA B hB dis as bs =>
    hit X hx i A hA B hB dis ((Nat.le_ceil _).trans (Nat.cast_le.mpr as)) ((Nat.le_ceil _).trans (Nat.cast_le.mpr bs)))
  apply ramsey (layer M X i) red blue R (fun B => B∩S) k d ⌈β*N⌉₊ ⌊β*N⌋₊ kp dp large.2.1 large.1
    joint (large.2.2 _ rsize)
  · exact fun a ha b hb ne => ((mat i).2.1 (incl ha) (incl hb) ne).mono (inter_subset_left ..) (inter_subset_left ..)
  · exact fun a ha => (mem_filter.mp ha).2
  · intro B hb x hx y hy ne
    exact color (Or.inl ⟨ne,B,(mat i).1 (incl hb),(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩)
  · intro A ha B hb ne path x hx y hy
    have xy : x≠y := fun eq => disjoint_left.mp ((mat i).2.1 (incl ha) (incl hb) ne)
      (mem_inter.mp hx).1 (eq ▸ (mem_inter.mp hy).1)
    exact color (Or.inr ⟨xy,i,A,incl ha,B,incl hb,ne,(mem_inter.mp hx).1,(mem_inter.mp hy).1,path⟩)

#print axioms whp
end SteinerMonochromaticTrees
