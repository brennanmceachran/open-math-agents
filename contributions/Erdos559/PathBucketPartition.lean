import contributions.Erdos559.PathBucketSplit

namespace PathBucketPartition
open Finset Real
variable {V : Type*} [DecidableEq V]
theorem buckets (k : ℕ) (U : Finset V) (F : Finset (Finset V)) (h : ℝ) (h0 : 0≤h)
    (inside : ∀ A∈F,A⊆U) (large : ∀ A∈F,h≤A.card)
    (rare : F.card*(2*exp (-(h/4^k)/32))<1) :
    ∃ L : List (Finset V),L.length=k ∧ L.Pairwise Disjoint ∧
      ∀ B∈L,B⊆U ∧ ∀ A∈F,h/4^k≤((B∩A).card:ℝ) := by
  classical
  induction k generalizing U F h with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    have pow : (1:ℝ)≤4^k := one_le_pow₀ (by norm_num)
    have scale : h/4^(k+1)≤h/4 := by
      apply div_le_div_of_nonneg_left h0 (by norm_num)
      rw [pow_succ]; linarith
    have weak : F.card*(2*exp (-h/32))<1 := by
      apply lt_of_le_of_lt _ rare
      gcongr
      linarith only [scale,h0]
    obtain ⟨B,bu,big⟩ := PathBucketSplit.bisect U F h inside large weak
    let F' := F.image (fun A => A\B)
    have eq : h/4/4^k=h/4^(k+1) := by rw [div_div,pow_succ,mul_comm]
    obtain ⟨L,len,dis,good⟩ := ih (U\B) F' (h/4) (by positivity)
      (by rintro C hc; obtain ⟨A,ha,rfl⟩ := mem_image.mp hc; exact fun x hx => mem_sdiff.mpr ⟨inside A ha (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
      (by rintro C hc; obtain ⟨A,ha,rfl⟩ := mem_image.mp hc; exact (big A ha).2)
      (by rw [eq]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)) rare)
    refine ⟨B::L,by simp [len],List.pairwise_cons.mpr ⟨?_,dis⟩,?_⟩
    · intro C hc
      exact disjoint_left.mpr (fun x xb xc => (mem_sdiff.mp ((good C hc).1 xc)).2 xb)
    · intro C hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨bu,fun A ha => scale.trans (big A ha).1⟩
      · refine ⟨(good C hc).1.trans sdiff_subset,?_⟩
        intro A ha
        rw [←eq]
        exact ((good C hc).2 _ (mem_image_of_mem _ ha)).trans
          (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left sdiff_subset)))

#print axioms buckets
end PathBucketPartition
