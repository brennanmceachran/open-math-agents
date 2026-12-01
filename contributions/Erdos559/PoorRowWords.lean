import contributions.Erdos559.RowWordLaw
namespace PoorRowWords
open Finset AdaptiveRowWalk RowWordLaw InheritanceTypicalRows
open scoped Classical
variable {V U : Type*} [DecidableEq V] [DecidableEq U] (R : Rules V U)
noncomputable def poor (I : Type*) [Fintype I] (θ a : ℝ) : Finset (I → R.rows) :=
  univ.filter (fun f => ∃ E⊆R.cols,θ*R.cols.card≤E.card ∧
    (∑ i : I,((R.neighbors (f i).val∩E).card:ℝ))<a*E.card*Fintype.card I)

theorem forces (t k : ℕ) (tp : 0<t) (θ a : ℝ) (gap : a≤R.density)
    (ep : 0≤R.eta) (dp : 0≤R.density) (up : 0≤R.upper) (sp : 0<R.step) (kp : 0<R.mesh)
    (scale : 2*R.step*((k:ℝ)*R.density+t*R.density*(R.eta+1/R.mesh))+1+R.step^2*t*(R.upper+R.density^2)
      ≤2*R.step*t*(R.density-a)*θ) (f : Fin t → R.rows) (hf : f∈poor R (Fin t) θ a) :
    k ≤ skipped R t f := by
  classical
  by_contra! few
  obtain ⟨E,eb,large,fail⟩ := (mem_filter.mp hf).2
  simp only [Fintype.card_fin] at fail
  let seq (i : ℕ) := f ⟨i%t,Nat.mod_lt _ tp⟩
  have eq (i : Fin t) : seq i.val=f i := by simp [seq,Nat.mod_eq_of_lt i.isLt]
  have h := deficit R seq t ep dp up sp.le kp E eb
  dsimp only at h
  simp_rw [eq] at h
  rw [←Fin.sum_univ_eq_sum_range] at h
  simp_rw [eq] at h
  have small := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few.le : (skipped R t f:ℝ)≤k)
    (show 0≤2*R.step*R.density*R.cols.card by positivity)
  have sc := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α:=ℝ) R.cols.card)
  have l := mul_le_mul_of_nonneg_left large (show 0≤2*R.step*t*(R.density-a) by positivity)
  have f' := mul_lt_mul_of_pos_left fail (show 0<2*R.step by positivity)
  linarith only [h,small,sc,l,f']

theorem count (t k : ℕ) (tp : 0<t) (θ a z : ℝ) (gap : a≤R.density) (zp : 1≤z)
    (ep : 0≤R.eta) (dp : 0≤R.density) (up : 0≤R.upper) (sp : 0<R.step) (kp : 0<R.mesh)
    (lo : Lower R.rows R.cols R.neighbors R.eta R.density)
    (hi : Upper R.rows R.cols R.neighbors R.eta R.upper)
    (scale : 2*R.step*((k:ℝ)*R.density+t*R.density*(R.eta+1/R.mesh))+1+R.step^2*t*(R.upper+R.density^2)
      ≤2*R.step*t*(R.density-a)*θ) :
    ((poor R (Fin t) θ a).card:ℝ)*z^k≤((R.rows.card:ℝ)*(1+(R.mesh+1:ℝ)*R.eta*(z-1)))^t := by
  have sub : poor R (Fin t) θ a⊆univ.filter (fun f => k ≤ skipped R t f) :=
    fun f hf => mem_filter.mpr ⟨mem_univ _,forces R t k tp θ a gap ep dp up sp kp scale f hf⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (pow_nonneg (by linarith) _)).trans
    (mgf R z zp ep lo hi t k)

theorem reindex {I : Type*} [Fintype I] (θ a : ℝ) :
    (poor R I θ a).card=(poor R (Fin (Fintype.card I)) θ a).card := by
  classical
  let e := Fintype.equivFin I
  let g := Equiv.arrowCongr e (Equiv.refl R.rows)
  have eq : (poor R I θ a).map g.toEmbedding=poor R (Fin (Fintype.card I)) θ a := by
    ext f
    rw [mem_map_equiv,poor,poor,mem_filter,mem_filter]
    simp only [mem_univ,true_and,Fintype.card_fin]
    apply exists_congr
    intro E
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    have ident (i : I) : g.symm f i=f (e i) := rfl
    simp_rw [ident]
    rw [e.sum_comp (fun i => ((R.neighbors (f i).val∩E).card:ℝ))]
  rw [←eq,card_map]
end PoorRowWords
