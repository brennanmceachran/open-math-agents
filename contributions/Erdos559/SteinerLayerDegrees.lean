import contributions.Erdos559.SteinerReservoir

namespace SteinerLayerDegrees
open Finset SteinerSampling Real
variable {B : Type*} [DecidableEq B] {z : ℕ} (M : Fin z → Finset B)
abbrev Tag (z : ℕ) (B : Type*) := Fin z × Finset B

def ground := univ.biUnion (fun i => ({i}:Finset (Fin z)) ×ˢ (M i).powersetCard 2)
def neighbors (X : Finset (Tag z B)) (i : Fin z) (a : B) :=
  (M i).filter (fun b => b≠a ∧ (i,({a,b}:Finset B))∈X)
def incident (i : Fin z) (a : B) := ((M i).erase a).image (fun b => (i,({a,b}:Finset B)))

theorem inj_pair (a : B) : Function.Injective (fun b => ({a,b}:Finset B)) := by
  intro x y eq
  change ({a,x}:Finset B)={a,y} at eq
  have hx : x∈({a,y}:Finset B) := by rw [←eq]; simp
  have hy : y∈({a,x}:Finset B) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at hx hy
  grind

theorem count (X : Finset (Tag z B)) (i : Fin z) (a : B) :
    (neighbors M X i a).card=(X∩incident M i a).card := by
  let f (b : B) : Tag z B := (i,{a,b})
  have inj : Function.Injective f := fun _ _ eq => inj_pair a (congrArg Prod.snd eq)
  have eqv : (neighbors M X i a).image f = X∩incident M i a := by
    ext t
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨inc,ne,sel⟩ := mem_filter.mp hb
      exact mem_inter.mpr ⟨sel,mem_image.mpr ⟨b,mem_erase.mpr ⟨ne,inc⟩,rfl⟩⟩
    · intro h
      obtain ⟨sel,inc⟩ := mem_inter.mp h
      obtain ⟨b,he,rfl⟩ := mem_image.mp inc
      obtain ⟨ne,mem⟩ := mem_erase.mp he
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem,ne,sel⟩,rfl⟩
  rw [←eqv,card_image_of_injective _ inj]

theorem bounds (N : ℕ) (n2 : 2≤N) (zz : z≤2*N) (sizes : ∀ i,(M i).card≤N) :
    let r := log N/N
    ∃ E⊆(ground M).powerset, (∑ X∈E,wt (ground M) X r) ≤ 2/(N:ℝ)^4 ∧
      ∀ X∈(ground M).powerset\E, ∀ i, ∀ a∈M i, ((neighbors M X i a).card:ℝ)<8*log N := by
  classical
  let r := log N/N
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have lp := log_nonneg one
  have rp : 0≤r := div_nonneg lp np.le
  have r1 : r≤1 := (div_le_one np).mpr (log_le_self np.le)
  let K := univ.biUnion (fun i => ({i}:Finset (Fin z)) ×ˢ M i)
  let high (key : Fin z × B) := (ground M).powerset.filter (fun X => 8*log N ≤ ((neighbors M X key.1 key.2).card:ℝ))
  have single (t : Fin z × B) (ht : t∈K) : (∑ X∈high t,wt (ground M) X r)≤exp (-6*log N) := by
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp ht
    have it := mem_singleton.mp (mem_product.mp mem).1
    have atM : t.2∈M t.1 := it ▸ (mem_product.mp mem).2
    let F := incident M t.1 t.2
    have sub : F ⊆ ground M := by
      intro w hw
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
      obtain ⟨ne,bM⟩ := mem_erase.mp hb
      exact mem_biUnion.mpr ⟨t.1,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,mem_powersetCard.mpr
        ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro atM bM,by simp [ne.symm]⟩⟩⟩
    have lim : F.card ≤ N := (card_image_le.trans (card_le_card (erase_subset ..))).trans (sizes _)
    have mg := tail (ground M) F sub r 1 (8*log N) rp r1
    simp only [one_mul] at mg
    have eqv : high t = (ground M).powerset.filter (fun X => 8*log N ≤ ((X∩F).card:ℝ)) := by ext X; simp only [high,mem_filter,count,F]
    rw [eqv]
    apply mg.trans
    apply exp_le_exp.mpr
    have rn : r*N=log N := div_mul_cancel₀ _ np.ne'
    have fc : r*F.card≤log N := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lim) rp).trans_eq rn
    have e : exp 1-1≤2 := by linarith only [exp_one_lt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right e (mul_nonneg rp (Nat.cast_nonneg (α:=ℝ) F.card)),fc]
  refine ⟨K.biUnion high,biUnion_subset.mpr (fun _ _ => filter_subset ..),?_,?_⟩
  · apply (family_union (ground M) r rp r1 K high _ single).trans
    have cardK : K.card≤z*N := by
      apply card_biUnion_le.trans
      calc _ ≤ ∑ _i : Fin z, N := sum_le_sum (fun i _ => (show (({i}:Finset (Fin z)) ×ˢ M i).card≤N by simpa using sizes i))
           _ = z*N := by simp
    have mk : (K.card:ℝ)≤2*(N:ℝ)^2 := by
      exact_mod_cast (show K.card≤2*N^2 by simpa only [sq,Nat.mul_assoc] using cardK.trans (Nat.mul_le_mul_right N zz))
    have eqv : exp (-6*log N)=((N:ℝ)^6)⁻¹ := by
      rw [show -6*log (N:ℝ)=-(6*log N) by ring,exp_neg,show (6:ℝ)*log N=(6:ℕ)*log N by norm_num,
        exp_nat_mul,exp_log np]
    rw [eqv]; calc (K.card:ℝ)*((N:ℝ)^6)⁻¹ ≤ 2*(N:ℝ)^2*((N:ℝ)^6)⁻¹ := mul_le_mul_of_nonneg_right mk (by positivity)
                   _ = _ := by field_simp <;> ring
  · intro X hX i a ha
    apply lt_of_not_ge
    intro h
    exact (mem_sdiff.mp hX).2 (mem_biUnion.mpr ⟨(i,a),mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr
      ⟨mem_singleton_self _,ha⟩⟩,mem_filter.mpr ⟨(mem_sdiff.mp hX).1,h⟩⟩)
#print axioms bounds
end SteinerLayerDegrees
