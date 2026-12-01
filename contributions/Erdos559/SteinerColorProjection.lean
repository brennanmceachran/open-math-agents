import contributions.Erdos559.SteinerColorAux
import contributions.Erdos559.SteinerMatchingLaw

namespace SteinerColorAux
open Finset HadwigerLean SteinerAlmostMatchings SteinerMatchingLaw
variable {V : Type*} [Fintype V] [DecidableEq V] {Y : Finset (Finset V)} {k : ℕ}
variable (L : Finset (Y × Fin k))

def fiber (c : Fin k) : Finset (Finset V) := (L.filter (fun z => z.2=c)).image (fun z => z.1.val)

theorem fiber_mem (B : Finset V) (c : Fin k) : B∈fiber L c ↔ ∃ b : Y, b.val=B ∧ (b,c)∈L := by
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,z,eq⟩ := mem_image.mp h
    obtain ⟨inc,ic⟩ := mem_filter.mp z
    exact ⟨b,eq,ic ▸ inc⟩
  · rintro ⟨b,rfl,h⟩
    exact mem_image.mpr ⟨(b,c),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem project (hL : (aux Y k).IsMatching L) (D ξ η : ℝ)
    (np : 0<Fintype.card V) (ep : 0<η) (e1 : η≤1) (xp : 0≤ξ) (small : 2*ξ≤η^2)
    (kd : D≤k) (dk : (k:ℝ)≤(1+η)*D) (nY : Y.card≤k*Fintype.card V)
    (covered : (1-ξ)*((aux Y k).vertices.card:ℝ)≤((aux Y k).covered L).card) :
    HasMatchings Y D η := by
  classical
  let n := Fintype.card V
  let M := fiber L
  have sub (c) : M c ⊆ Y := by
    intro B h; obtain ⟨b,rfl,_⟩ := (fiber_mem L _ _).mp h; exact b.property
  have dl (c) : (M c:Set (Finset V)).PairwiseDisjoint id := by
    intro B hb A ha ne
    obtain ⟨b,rfl,hb'⟩ := (fiber_mem L _ _).mp hb
    obtain ⟨a,rfl,ha'⟩ := (fiber_mem L _ _).mp ha
    apply disjoint_left.mpr
    intro x xb xa
    have dis := hL.2 hb' ha' (fun eq => ne (congrArg (fun z : Y×Fin k => z.1.val) eq))
    have inc : Sum.inr (x,c) ∈ (aux Y k).edge (b,c) := by simpa [aux] using xb
    exact disjoint_left.mp dis inc (by simpa [aux] using xa)
  have di (i j : Fin k) (ne : i≠j) : Disjoint (M i) (M j) := by
    apply disjoint_left.mpr
    intro B hi hj
    obtain ⟨b,rfl,hi'⟩ := (fiber_mem L _ _).mp hi
    obtain ⟨a,eq,hj'⟩ := (fiber_mem L _ _).mp hj
    have ab : a=b := Subtype.ext eq
    subst a
    have dis := hL.2 hi' hj' (fun eq => ne (congrArg Prod.snd eq))
    have inc : Sum.inl b ∈ (aux Y k).edge (b,i) := by simp [aux]
    exact disjoint_left.mp dis inc (by simp [aux])
  let slots := univ.biUnion (fun c : Fin k => covers (M c) ×ˢ {c})
  have cover_sub : (aux Y k).covered L ⊆ (univ : Finset Y).disjSum slots := by
    intro u hu
    obtain ⟨⟨b,i⟩,hL',inc⟩ := mem_biUnion.mp hu
    cases u with
    | inl v => simp
    | inr xc =>
      obtain ⟨xb,ic⟩ : xc.1∈b.val ∧ xc.2=i := by simpa only [aux,inr_mem_disjSum,mem_product,mem_singleton] using inc
      have mb : b.val∈M i := (fiber_mem L _ _).mpr ⟨b,rfl,hL'⟩
      exact inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr
        ⟨mem_biUnion.mpr ⟨b.val,mb,xb⟩,mem_singleton.mpr ic⟩⟩)
  have sc : slots.card ≤ ∑ i, (covers (M i)).card := by
    simpa only [card_product,card_singleton,mul_one] using
      (card_biUnion_le (s:=(univ:Finset (Fin k))) (t:=fun c => covers (M c) ×ˢ {c}))
  have csize := card_le_card cover_sub
  simp only [card_disjSum,card_univ,Fintype.card_coe] at csize
  have auxN : (aux Y k).vertices.card=Y.card+n*k := by simp [aux,n,Fintype.card_sum,Fintype.card_prod]
  rw [auxN] at covered
  push_cast at covered
  have total : ((aux Y k).covered L).card ≤ Y.card+∑ i,(covers (M i)).card := csize.trans (Nat.add_le_add_left sc _)
  have totalR : (((aux Y k).covered L).card:ℝ) ≤ Y.card+∑ i,((covers (M i)).card:ℝ) := by exact_mod_cast total
  have YR : (Y.card:ℝ)≤(k:ℝ)*n := by exact_mod_cast nY
  let G := univ.filter (fun i => (1-η)*n ≤ ((covers (M i)).card:ℝ))
  have point (i : Fin k) : ((covers (M i)).card:ℝ) ≤ (1-η)*n + if i∈G then η*n else 0 := by
    by_cases hi : i∈G
    · rw [if_pos hi]
      have le : ((covers (M i)).card:ℝ)≤n := by exact_mod_cast card_le_univ (covers (M i))
      linarith only [le]
    · rw [if_neg hi,add_zero]; exact (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  have hi := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_mem,univ_inter] at hi
  have mid : (1-2*ξ)*(k:ℝ) ≤ k*(1-η)+G.card*η := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by exact_mod_cast np)
    nlinarith only [covered,totalR,hi,mul_le_mul_of_nonneg_left YR xp]
  have Glo : (1-η)*D ≤ G.card := by
    apply (mul_le_mul_of_nonneg_left kd (by linarith : 0≤1-η)).trans
    apply le_of_mul_le_mul_right _ ep
    nlinarith only [mid,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) k)]
  let f := G.orderEmbOfFin (rfl : G.card=G.card)
  have hiG : (G.card:ℝ) ≤ k := by exact_mod_cast (show G.card≤k by simpa using card_le_univ G)
  exact ⟨G.card,Glo,hiG.trans dk,fun i => M (f i),
    fun i => ⟨sub _, dl _,(mem_filter.mp (G.orderEmbOfFin_mem rfl i)).2⟩,
    fun i j ne => di _ _ (f.injective.ne ne)⟩
#print axioms project
end SteinerColorAux
