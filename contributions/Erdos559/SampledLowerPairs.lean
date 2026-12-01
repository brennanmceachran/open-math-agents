import contributions.Erdos559.PoorRowWords
import contributions.Erdos559.SampledPositions
import contributions.Erdos559.SampleEnumeration
namespace SampledLowerPairs
open Finset AdaptiveRowWalk InheritanceTypicalRows PoorRowWords
open scoped Classical
variable {V U : Type*} [DecidableEq V] [DecidableEq U] (R : Rules V U)

noncomputable def badSets (q : ℕ) (θ a : ℝ) := (R.rows.powersetCard q).filter
  (fun Y => ¬Lower Y R.cols R.neighbors θ a)
noncomputable def badWords (q : ℕ) (θ a : ℝ) :=
  ((univ : Finset (Finset (Fin q))).filter (fun J => θ*q≤J.card)).biUnion (fun J =>
    univ.filter (fun f : Fin q → R.rows => (fun j : J => f j.val)∈poor R J θ a))

theorem detect (q : ℕ) (θ a : ℝ) (Q : Finset U) (hq : Q∈badSets R q θ a)
    (f : Fin q → R.rows) (onto : univ.image (fun i => (f i).val)=Q) : f∈badWords R q θ a := by
  classical
  obtain ⟨inside,fail⟩ := mem_filter.mp hq
  obtain ⟨_,sz⟩ := mem_powersetCard.mp inside
  unfold Lower at fail
  push Not at fail
  obtain ⟨X,xq,xl,E,eb,el,sparse⟩ := fail
  let v (i : Fin q) := (f i).val
  let J := univ.filter (fun i => v i∈X)
  have inj : Set.InjOn v (univ:Finset (Fin q)) :=
    card_image_iff.mp (by change (univ.image (fun i => (f i).val)).card=_; rw [onto,sz]; simp)
  have img : J.image v=X := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      have hq' := xq hx
      rw [←onto] at hq'
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq'
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have ji : Set.InjOn v (J:Set (Fin q)) := inj.mono (fun j _ => mem_univ j)
  have js : J.card=X.card := by rw [←img,card_image_of_injOn ji]
  refine mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,by simpa only [js,sz] using xl⟩,
    mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simp only [poor,mem_filter,mem_univ,true_and]
  refine ⟨E,eb,el,?_⟩
  have cnt : (∑ j : J,((R.neighbors (v j.val)∩E).card:ℝ))=∑ x∈X,((R.neighbors x∩E).card:ℝ) := by
    rw [←img,sum_image ji]
    simpa only [attach_eq_univ] using sum_attach J (fun j => ((R.neighbors (v j)∩E).card:ℝ))
  simp only [Fintype.card_coe,js]
  exact cnt.trans_lt sparse

theorem transfer (q : ℕ) (half : 2*q≤R.rows.card) (θ a β : ℝ) (bp : 0≤β)
    (rate : ∀ t≤q,θ*q≤t → ((poor R (Fin t) θ a).card:ℝ)≤β*(R.rows.card:ℝ)^t) :
    ((badSets R q θ a).card:ℝ)≤4^q*β*(R.rows.card.choose q:ℝ) := by
  classical
  let sets := (univ : Finset (Finset (Fin q))).filter (fun J => θ*q≤J.card)
  let lifted (J : Finset (Fin q)) := univ.filter (fun f : Fin q → R.rows => (fun j : J => f j.val)∈poor R J θ a)
  have each (J : Finset (Fin q)) (sj : J∈sets) : ((lifted J).card:ℝ)≤β*(R.rows.card:ℝ)^q := by
    have jlim : J.card≤q := by simpa using card_le_univ J
    have one := rate J.card jlim (mem_filter.mp sj).2
    dsimp only [lifted]
    rw [SampledPositions.lift, PoorRowWords.reindex, Fintype.card_coe,Fintype.card_coe,Fintype.card_fin]
    push_cast
    apply (mul_le_mul_of_nonneg_right one (by positivity)).trans_eq
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le jlim]
  have pop : sets.card≤2^q := (card_le_univ _).trans_eq (by simp)
  have sum := Finset.card_biUnion_le (s:=sets) (t:=lifted)
  have total : ((badWords R q θ a).card:ℝ)≤(2^q*β)*(R.rows.card:ℝ)^q := by
    apply (Nat.cast_le.mpr sum).trans
    push_cast
    apply (sum_le_sum each).trans
    simp only [sum_const,nsmul_eq_mul]
    calc _ ≤ (2:ℝ)^q*(β*(R.rows.card:ℝ)^q) := mul_le_mul_of_nonneg_right (by exact_mod_cast pop) (by positivity)
         _ = _ := by ring
  have h := SampleEnumeration.count R.rows q half (badSets R q θ a) (filter_subset ..) (badWords R q θ a)
    (detect R q θ a) _ (by positivity) total
  convert h using 1
  rw [←mul_assoc,←mul_pow]
  norm_num

end SampledLowerPairs
