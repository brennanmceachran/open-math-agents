import Mathlib

/-! Regular cell tuples shared by many Steiner blocks (Lemma 5.9, Claim 1). -/
namespace SteinerRegularTuples
open Finset
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- An unordered exceptional pair spoils exactly choose(t-2,r-2)
r-sets. The sum over pairs is an upper bound even if failures overlap. -/
theorem spoiled_bound (U : Finset I) (F : Finset (Finset I)) (r : ℕ) (hr : 2≤r)
    (edges : ∀ e∈F, e ⊆ U ∧ e.card=2) :
    ((U.powersetCard r).filter (fun S => ∃ e∈F, e⊆S)).card ≤
      F.card * (U.card-2).choose (r-2) := by
  classical
  have eqv : (U.powersetCard r).filter (fun S => ∃ e∈F, e⊆S) =
      F.biUnion (fun e => (U.powersetCard r).filter (e ⊆ ·)) := by ext; simp; aesop
  rw [eqv]
  apply (card_biUnion_le ..).trans
  apply le_of_eq
  apply sum_const_nat
  intro e he
  obtain ⟨sub,sz⟩ := edges e he
  rw [card_filter_powersetCard_subset e U r sub (by simpa [sz] using hr),sz]

/-- Avoid every exceptional pair and find a tuple represented in many
blocks, by double-counting all (tuple, block) incidences. -/
theorem common_tuple (U : Finset I) (blocks : Finset J) (A : J → Finset I)
    (F : Finset (Finset I)) (r h D : ℕ) (hr : 2≤r)
    (edges : ∀ e∈F, e⊆U ∧ e.card=2) (good : ∀ b∈blocks, A b ⊆ U ∧ h≤(A b).card)
    (enough : (U.card.choose r)*D < blocks.card*(h.choose r - F.card*(U.card-2).choose (r-2))) :
    ∃ S∈U.powersetCard r, (∀ e∈F, ¬e⊆S) ∧ D < (blocks.filter (fun b => S⊆A b)).card := by
  classical
  let T := U.powersetCard r
  let spoiled := T.filter (fun S => ∃ e∈F, e⊆S)
  let ok := T\spoiled
  have bd := spoiled_bound U F r hr edges
  have row (b : J) (hb : b∈blocks) :
      h.choose r-F.card*(U.card-2).choose (r-2) ≤ (ok.filter (fun S => S⊆A b)).card := by
    have sub : (A b).powersetCard r \ spoiled ⊆ ok.filter (fun S => S⊆A b) := by
      intro S hS
      obtain ⟨ha,ns⟩ := mem_sdiff.mp hS
      obtain ⟨sa,sr⟩ := mem_powersetCard.mp ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sa.trans (good b hb).1,sr⟩,ns⟩,sa⟩
    apply le_trans _ (card_le_card sub)
    have split := card_le_card_sdiff_add_card (s := (A b).powersetCard r) (t := spoiled)
    rw [card_powersetCard] at split
    have rich := Nat.choose_le_choose r (good b hb).2
    change spoiled.card ≤ _ at bd
    omega
  by_contra! fail
  have col (S : Finset I) (hS : S∈ok) : (blocks.filter (fun b => S⊆A b)).card ≤ D := by
    obtain ⟨st,ns⟩ := mem_sdiff.mp hS
    exact fail S st (fun e he es => ns (mem_filter.mpr ⟨st,e,he,es⟩))
  have swap : ∑ S∈ok, (blocks.filter (fun b => S⊆A b)).card =
      ∑ b∈blocks, (ok.filter (fun S => S⊆A b)).card := by
    simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
  have low := sum_le_sum row
  have high := sum_le_sum col
  rw [← swap] at low
  simp only [sum_const,nsmul_eq_mul] at low high
  have size : ok.card ≤ U.card.choose r := by
    simpa only [T,card_powersetCard] using card_le_card (sdiff_subset : ok⊆T)
  exact (not_lt_of_ge (low.trans (high.trans (Nat.mul_le_mul_right D size)))) enough
#print axioms common_tuple
end SteinerRegularTuples

namespace SteinerRegularTuples
open Finset
theorem choose_fraction (t h r : ℕ) (room : t+r ≤ 2*h) (rh : r≤h) :
    t.choose r ≤ 2^r*h.choose r := by
  induction r generalizing t h with
  | zero => simp
  | succ r ih =>
    cases h with
    | zero => omega
    | succ h =>
      cases t with
      | zero => simp
      | succ t =>
        have sub := ih t h (by omega) (by omega)
        apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
        rw [← Nat.add_one_mul_choose_eq,Nat.mul_assoc,← Nat.add_one_mul_choose_eq]
        calc
          _ ≤ (2*(h+1))*(2^r*h.choose r) := Nat.mul_le_mul (by omega) sub
          _ = _ := by ring

theorem power_budget (a x y f : ℕ) (large : f≤a*x) (loss : (2*a)*y≤f) (ap : 0<a) :
    f ≤ (2*a)*(x-y) := by
  rw [Nat.mul_sub]
  rw [Nat.mul_assoc] at loss
  simp only [Nat.mul_assoc]
  omega

theorem common_fraction {I J : Type*} [DecidableEq I] [DecidableEq J]
    (U : Finset I) (blocks : Finset J) (A : J → Finset I) (F : Finset (Finset I)) (r h : ℕ)
    (hr : 2≤r) (rh : r≤h) (ht : h≤U.card) (room : U.card+r ≤ 2*h)
    (someBlock : blocks.Nonempty)
    (edges : ∀ e∈F, e⊆U ∧ e.card=2) (good : ∀ b∈blocks, A b⊆U ∧ h≤(A b).card)
    (sparse : 2^(r+1)*r.choose 2*F.card ≤ U.card.choose 2) :
    ∃ S∈U.powersetCard r, (∀ e∈F, ¬e⊆S) ∧
      blocks.card ≤ 2^(r+1)*(blocks.filter (fun b => S⊆A b)).card := by
  let a := 2^(r+1)
  let k := (U.card-2).choose (r-2)
  have idn := Nat.choose_mul (n := U.card) hr
  have loss : a*(F.card*k) ≤ U.card.choose r := by
    apply Nat.le_of_mul_le_mul_right (c := r.choose 2) _ (Nat.choose_pos hr)
    calc
      _ = (2^(r+1)*r.choose 2*F.card)*k := by dsimp [a]; ring
      _ ≤ (U.card.choose 2)*k := Nat.mul_le_mul_right _ sparse
      _ = _ := idn.symm
  have budget : U.card.choose r ≤ a*(h.choose r-F.card*k) := by
    have ha : a=2*(2^r) := by simp [a,pow_succ,Nat.mul_comm]
    rw [ha] at loss ⊢
    exact power_budget _ _ _ _ (choose_fraction _ _ _ room rh) loss (by positivity)
  let D := (blocks.card-1)/a
  have ap : 0<a := by dsimp [a]; positivity
  have bp := card_pos.mpr someBlock
  have short : a*D < blocks.card := by
    have hh := Nat.mul_div_le (blocks.card-1) a
    dsimp [D]; omega
  have Rpos := Nat.choose_pos (rh.trans ht)
  have enough : U.card.choose r * D < blocks.card*(h.choose r-F.card*k) := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    calc
      _ = U.card.choose r*(a*D) := by ring
      _ < U.card.choose r*blocks.card := Nat.mul_lt_mul_of_pos_left short Rpos
      _ ≤ (a*(h.choose r-F.card*k))*blocks.card := Nat.mul_le_mul_right _ budget
      _ = _ := by ring
  obtain ⟨S,hS,clean,many⟩ := common_tuple U blocks A F r h D hr edges good enough
  refine ⟨S,hS,clean,?_⟩
  have hh : blocks.card-1 < a*(D+1) := Nat.lt_mul_div_succ _ ap
  have h := Nat.mul_le_mul_left a (show D+1 ≤ (blocks.filter (fun b => S⊆A b)).card from many)
  exact (show blocks.card ≤ a*(D+1) by omega).trans h
#print axioms common_fraction
end SteinerRegularTuples

/-! Red edges forced between disjoint cell pieces of a blue-clique-free block. -/
namespace SteinerTransversal
open Finset

theorem two_coordinates {b m : ℕ} (i j : Fin b) (ne : i≠j) (x y : Fin m) :
    ((univ : Finset (Fin b → Fin m)).filter (fun f => (f i,f j)=(x,y))).card = m^(b-2) := by
  classical
  let D (k : Fin b) : Finset (Fin m) := if k=i then {x} else if k=j then {y} else univ
  have eqv : (univ : Finset (Fin b → Fin m)).filter (fun f => (f i,f j)=(x,y)) = Fintype.piFinset D := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,Prod.mk.injEq]
    constructor
    · rintro ⟨hi,hj⟩ k
      by_cases h : k=i
      · subst k; simp [D,hi]
      · by_cases h' : k=j
        · subst k; simp [D,h,hj]
        · simp [D,h,h']
    · intro h
      exact ⟨by simpa [D] using h i,by simpa [D,ne.symm] using h j⟩
  rw [eqv,Fintype.card_piFinset]
  let S : Finset (Fin b) := {i,j}
  have cardD (k : Fin b) : (D k).card = if k∈S then 1 else m := by
    by_cases ki : k=i <;> by_cases kj : k=j <;> simp [D,S,ki,kj,ne.symm]
  simp_rw [cardD]
  rw [prod_ite]
  simp only [prod_const_one,one_mul,prod_const]
  have eqS : univ.filter (fun k => k∉S) = univ\S := by ext; simp
  rw [eqS,card_sdiff_of_subset (subset_univ _)]
  simp [S,ne]

variable {b m : ℕ}
def picked (R : Fin b → Fin b → Finset (Fin m × Fin m)) (f : Fin b → Fin m) :=
  (univ : Finset (Fin b × Fin b)).filter (fun z => z.1<z.2 ∧ (f z.1,f z.2)∈R z.1 z.2)

theorem avoid (R : Fin b → Fin b → Finset (Fin m × Fin m)) (s : ℕ)
    (f : Fin b → Fin m)
    (hit : ∀ S : Finset (Fin b), s≤S.card → ∃ i∈S, ∃ j∈S, i<j ∧ (f i,f j)∈R i j) :
    b+1 ≤ s+(picked R f).card := by
  let cover := (picked R f).image Prod.fst
  let left := univ\cover
  have small : left.card < s := by
    by_contra! large
    obtain ⟨i,hi,j,_,ij,red⟩ := hit left large
    have e : (i,j)∈picked R f := mem_filter.mpr ⟨mem_univ _,ij,red⟩
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j),e,rfl⟩)
  have decomp := card_sdiff_add_card_eq_card (subset_univ cover)
  have cap : cover.card ≤ (picked R f).card := card_image_le
  change left.card+cover.card = (univ : Finset (Fin b)).card at decomp
  simp only [card_univ,Fintype.card_fin] at decomp
  omega

theorem crossing (R : Fin b → Fin b → Finset (Fin m × Fin m)) (s : ℕ) (mp : 0 < m) (bp : 2≤b)
    (noBlue : ∀ (f : Fin b → Fin m) (S : Finset (Fin b)), s≤S.card →
       ∃ i∈S, ∃ j∈S, i<j ∧ (f i,f j)∈R i j) :
    (b+1-s)*m^2 ≤ ∑ z∈((univ : Finset (Fin b × Fin b)).filter (fun z => z.1<z.2)), (R z.1 z.2).card := by
  classical
  let P := (univ : Finset (Fin b × Fin b)).filter (fun z => z.1<z.2)
  let Ω : Finset (Fin b → Fin m) := univ
  have runs (z : Fin b × Fin b) (hz : z∈P) :
      (Ω.filter (fun f => (f z.1,f z.2)∈R z.1 z.2)).card = (R z.1 z.2).card * m^(b-2) := by
    rw [← sum_card_fiberwise_eq_card_filter Ω (R z.1 z.2) (fun f => (f z.1,f z.2))]
    apply sum_const_nat
    intro q _
    exact two_coordinates _ _ (show z.1<z.2 from (mem_filter.mp hz).2).ne q.1 q.2
  have flip : ∑ f∈Ω, (picked R f).card =
      ∑ z∈P, (Ω.filter (fun f => (f z.1,f z.2)∈R z.1 z.2)).card := by
    have eqv (f) : picked R f = P.filter (fun z => (f z.1,f z.2)∈R z.1 z.2) := by ext; simp [P,picked]
    simp only [eqv,card_eq_sum_ones,sum_filter]; rw [sum_comm]
  have lower := sum_le_sum (s := Ω) (fun f _ => (show b+1-s ≤ (picked R f).card by have h := avoid R s f (noBlue f); omega))
  rw [flip] at lower
  have tot := sum_congr (s₁ := P) rfl runs
  rw [tot,← sum_mul] at lower
  simp only [Ω,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at lower
  apply Nat.le_of_mul_le_mul_right (c := m^(b-2)) _ (by positivity)
  have pw : m^2*m^(b-2)=m^b := by rw [← pow_add]; congr 1; omega
  calc
    _ = m^b*(b+1-s) := by rw [Nat.mul_assoc,pw,Nat.mul_comm]
    _ ≤ _ := lower
#print axioms crossing
end SteinerTransversal

namespace SteinerTransversal
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A blue-clique-free block forces red edges crossing distinct chosen cells.
The obstruction is given directly as absence of a red-independent s-set. -/
theorem block_edges {b m s : ℕ} (W : Fin b → Finset V)
    (mp : 0 < m) (bp : 2≤b) (size : ∀ i, m ≤ (W i).card)
    (dis : ∀ i j, i≠j → Disjoint (W i) (W j))
    (hit : ∀ T⊆univ.biUnion W, s≤T.card → ∃ x∈T, ∃ y∈T, G.Adj x y) :
    (b+1-s)*m^2 ≤ ∑ z∈((univ : Finset (Fin b×Fin b)).filter (fun z => z.1<z.2)),
      (G.interedges (W z.1) (W z.2)).card := by
  classical
  choose A sub sz using fun i => exists_subset_card_eq (size i)
  let f (i : Fin b) : Fin m ≃ A i := (Fintype.equivFinOfCardEq (by simpa using sz i)).symm
  let v (i : Fin b) (k : Fin m) := (f i k).val
  have vw (i k) : v i k∈W i := sub i (f i k).property
  let R (i j : Fin b) := (univ : Finset (Fin m×Fin m)).filter (fun z => G.Adj (v i z.1) (v j z.2))
  apply (crossing R s mp bp ?_).trans
  · apply sum_le_sum
    intro z _
    let g (q : Fin m×Fin m) := (v z.1 q.1,v z.2 q.2)
    have inj : Function.Injective g := by
      intro x y h
      exact Prod.ext ((f _).injective (Subtype.ext (congrArg Prod.fst h))) ((f _).injective (Subtype.ext (congrArg Prod.snd h)))
    rw [← card_image_of_injective (R z.1 z.2) inj]
    apply card_le_card
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact G.mem_interedges_iff.mpr ⟨vw ..,vw ..,(mem_filter.mp hq).2⟩
  · intro k S big
    let u (i : Fin b) := v i (k i)
    have inj : Function.Injective u := by
      intro i j eq
      by_contra ne
      exact disjoint_left.mp (dis i j ne) (vw i (k i)) (show u i∈W j by rw [eq]; exact vw ..)
    have incl : S.image u ⊆ univ.biUnion W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨i,mem_univ _,vw ..⟩
    obtain ⟨x,hx,y,hy,xy⟩ := hit _ incl (by simpa [card_image_of_injective _ inj] using big)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have ne : i≠j := fun eq => xy.ne (congrArg u eq)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,hi,j,hj,lt,mem_filter.mpr ⟨mem_univ _,xy⟩⟩
    · exact ⟨j,hj,i,hi,gt,mem_filter.mpr ⟨mem_univ _,xy.symm⟩⟩

/-- Aggregate crossing edges across selected Steiner blocks. The unique
block for each pair of distinct vertices prevents double-counting. -/
theorem pooled {b s m : ℕ} {L : Type*} [DecidableEq L] (D : Finset L)
    (P : L → Finset V) (C : Fin b → Finset V) (mp : 0 < m) (bp : 2≤b)
    (dis : ∀ i j, i≠j → Disjoint (C i) (C j))
    (unique : ∀ i∈D, ∀ j∈D, ∀ x∈P i, ∀ y∈P i, x≠y → x∈P j → y∈P j → i=j)
    (W : L → Fin b → Finset V) (inside : ∀ l∈D, ∀ i, W l i ⊆ C i ∩ P l)
    (size : ∀ l∈D, ∀ i, m ≤ (W l i).card)
    (hit : ∀ l∈D, ∀ T⊆univ.biUnion (W l), s≤T.card → ∃ x∈T, ∃ y∈T, G.Adj x y) :
    D.card*((b+1-s)*m^2) ≤ ∑ z∈((univ : Finset (Fin b×Fin b)).filter (fun z => z.1<z.2)),
      (G.interedges (C z.1) (C z.2)).card := by
  classical
  have cs (l) (hl : l∈D) (i) : W l i ⊆ C i := (inside l hl i).trans inter_subset_left
  have ps (l) (hl : l∈D) (i) : W l i ⊆ P l := (inside l hl i).trans inter_subset_right
  have one (l) (hl : l∈D) := block_edges G (W l) mp bp (size l hl)
    (fun i j ne => (dis i j ne).mono (cs l hl i) (cs l hl j)) (hit l hl)
  have sum := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,sum_comm] at sum
  apply sum.trans
  apply sum_le_sum
  intro z _
  let E (l : L) := G.interedges (W l z.1) (W l z.2)
  have sep : (D : Set L).PairwiseDisjoint E := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro q qi qj
    obtain ⟨xi,yi,edge⟩ := G.mem_interedges_iff.mp qi
    obtain ⟨xj,yj,_⟩ := G.mem_interedges_iff.mp qj
    exact ne (unique i hi j hj _ (ps i hi _ xi) _ (ps i hi _ yi) edge.ne (ps j hj _ xj) (ps j hj _ yj))
  change ∑ l∈D, (E l).card ≤ _
  rw [← card_biUnion sep]
  apply card_le_card
  intro q hq
  obtain ⟨l,hl,he⟩ := mem_biUnion.mp hq
  exact G.interedges_mono (cs l hl _) (cs l hl _) he
#print axioms pooled
end SteinerTransversal

namespace SteinerHeavyClique
open Finset
variable {I : Type*} [LinearOrder I]
def Mono (c : I → I → Bool) (d : Bool) (S : Finset I) :=
  ∀ i∈S, ∀ j∈S, i<j → c i j=d

theorem extend (U : Finset I) (x : I) (c : I → I → Bool) (d : Bool)
    (least : ∀ i∈U, x ≤ i) (S : Finset I) (sub : S⊆U.erase x) (aligned : ∀ i∈S, c x i=d)
    (mono : Mono c d S) : Mono c d (insert x S) := by
  intro i hi j hj lt
  by_cases ix : i=x
  · subst i
    exact aligned j ((mem_insert.mp hj).resolve_left lt.ne.symm)
  · have hS := (mem_insert.mp hi).resolve_left ix
    have jx : j≠x := fun eq => (not_lt_of_ge (least i (mem_erase.mp (sub hS)).2)) (eq ▸ lt)
    exact mono i hS j ((mem_insert.mp hj).resolve_left jx) lt

theorem binary (a b : ℕ) (U : Finset I) (c : I → I → Bool)
    (size : (a+b).choose a ≤ U.card) :
    (∃ S⊆U, S.card=a ∧ Mono c true S) ∨ (∃ S⊆U, S.card=b ∧ Mono c false S) := by
  classical
  cases a with
  | zero => exact Or.inl ⟨∅,empty_subset _,card_empty,by simp [Mono]⟩
  | succ a =>
    cases b with
    | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp [Mono]⟩
    | succ b =>
      have pos := Nat.choose_pos (show a+1 ≤ a+1+(b+1) by omega)
      have nU := card_pos.mp (pos.trans_le size)
      let x := U.min' nU
      have xu : x∈U := U.min'_mem _
      let L := (U.erase x).filter (fun i => c x i=true)
      let R := (U.erase x).filter (fun i => ¬c x i=true)
      have count : L.card+R.card+1=U.card := by
        dsimp [L,R]
        rw [card_filter_add_card_filter_not,card_erase_of_mem xu]
        omega
      have pascal : (a+1+(b+1)).choose (a+1) = (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
        rw [show a+1+(b+1)=(a+1+b)+1 by omega,Nat.choose_succ_succ]
        rw [show a+(b+1)=a+1+b by omega]
      rw [pascal] at size
      by_cases big : (a+(b+1)).choose a ≤ L.card
      · rcases binary a (b+1) L c big with ⟨S,sub,sc,mono⟩|⟨S,sub,sc,mono⟩
        · have sx := sub.trans (filter_subset .. : L⊆U.erase x)
          have xn : x∉S := fun h => notMem_erase x U (sx h)
          exact Or.inl ⟨insert x S,insert_subset xu (sx.trans (erase_subset ..)),by simp [xn,sc],
            extend U x c true (fun _ h => U.min'_le _ h) S sx (fun i h => (mem_filter.mp (sub h)).2) mono⟩
        · exact Or.inr ⟨S,sub.trans ((filter_subset .. : L⊆U.erase x).trans (erase_subset ..)),sc,mono⟩
      · have big' : (a+1+b).choose (a+1) ≤ R.card := by omega
        rcases binary (a+1) b R c big' with ⟨S,sub,sc,mono⟩|⟨S,sub,sc,mono⟩
        · exact Or.inl ⟨S,sub.trans ((filter_subset .. : R⊆U.erase x).trans (erase_subset ..)),sc,mono⟩
        · have sx := sub.trans (filter_subset .. : R⊆U.erase x)
          have xn : x∉S := fun h => notMem_erase x U (sx h)
          exact Or.inr ⟨insert x S,insert_subset xu (sx.trans (erase_subset ..)),by simp [xn,sc],
            extend U x c false (fun _ h => U.min'_le _ h) S sx (fun i h => Bool.eq_false_iff.mpr (mem_filter.mp (sub h)).2) mono⟩
termination_by a+b
#print axioms binary
end SteinerHeavyClique

namespace SteinerTransversal
open Finset SteinerHeavyClique
variable {I L V : Type*} [LinearOrder I] [DecidableEq L] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem dense_cells (U : Finset I) (C : I → Finset V) (D : Finset L)
    (P : L → Finset V) (W : L → I → Finset V) (a b s m : ℕ) (mp : 0 < m) (bp : 2≤b)
    (enough : (a+b).choose a ≤ U.card)
    (dis : ∀ i∈U, ∀ j∈U, i≠j → Disjoint (C i) (C j))
    (unique : ∀ i∈D, ∀ j∈D, ∀ x∈P i, ∀ y∈P i, x≠y → x∈P j → y∈P j → i=j)
    (sub : ∀ l∈D, ∀ i∈U, W l i ⊆ C i ∩ P l)
    (size : ∀ l∈D, ∀ i∈U, m ≤ (W l i).card)
    (hit : ∀ l∈D, ∀ T⊆U.biUnion (W l), s≤T.card → ∃ x∈T, ∃ y∈T, G.Adj x y)
    (w : ℝ) (w0 : 0≤w) (mass : (b:ℝ)^2*w < D.card*(((b+1-s)*m^2:ℕ):ℝ)) :
    ∃ S⊆U, S.card=a ∧ ∀ i∈S, ∀ j∈S, i<j → w ≤ (G.interedges (C i) (C j)).card := by
  classical
  let color (i j : I) := decide (w ≤ ((G.interedges (C i) (C j)).card:ℝ))
  rcases binary a b U color enough with ⟨S,ss,sz,mono⟩|⟨Q,qu,qb,light⟩
  · exact ⟨S,ss,sz,fun i hi j hj lt => of_decide_eq_true (mono i hi j hj lt)⟩
  · let f := Q.orderIsoOfFin qb
    let v (i : Fin b) : I := (f i).val
    have vu (i : Fin b) : v i∈U := qu (f i).property
    have ord (i j : Fin b) (lt : i<j) : v i<v j := f.strictMono lt
    have h := pooled G D P (fun i => C (v i)) mp bp
      (fun i j ne => dis _ (vu i) _ (vu j) (fun eq => ne (f.injective (Subtype.ext eq))))
      unique (fun l i => W l (v i)) (fun l hl i => sub l hl _ (vu i))
      (fun l hl i => size l hl _ (vu i)) (fun l hl T hT mT =>
        hit l hl T (fun x hx => by obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hT hx); exact mem_biUnion.mpr ⟨_,vu i,hi⟩) mT)
    let E := (univ : Finset (Fin b×Fin b)).filter (fun z => z.1<z.2)
    have hs : ∑ z∈E, ((G.interedges (C (v z.1)) (C (v z.2))).card:ℝ) ≤ E.card*w := by
      calc
        _ ≤ ∑ _z∈E, w := by
          apply sum_le_sum
          intro z hz
          have h0 := light _ (f z.1).property _ (f z.2).property (ord _ _ (mem_filter.mp hz).2)
          have h1 : ¬w ≤ ((G.interedges (C (v z.1)) (C (v z.2))).card:ℝ) := by simpa [color,v] using h0
          linarith
        _ = _ := by simp
    have ec : (E.card:ℝ) ≤ (b:ℝ)^2 := by
      have hn : E.card ≤ b*b := by simpa using card_le_card (filter_subset (fun z : Fin b×Fin b => z.1<z.2) univ)
      rw [sq]; exact_mod_cast hn
    have hr : (D.card:ℝ)*(((b+1-s)*m^2:ℕ):ℝ) ≤
        ∑ z∈E, ((G.interedges (C (v z.1)) (C (v z.2))).card:ℝ) := by exact_mod_cast h
    exact (not_lt_of_ge (hr.trans (hs.trans (mul_le_mul_of_nonneg_right ec w0))) mass).elim
#print axioms dense_cells
end SteinerTransversal

namespace SteinerRegularCore
open Finset SteinerRegularTuples SteinerTransversal
variable {I L V : Type*} [LinearOrder I] [DecidableEq L] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The deterministic extraction in both claims of Lemma 5.9. A common
regular tuple is chosen first, so the same blocks certify all of its subtuples. -/
theorem extract (U : Finset I) (C : I → Finset V) (D : Finset L)
    (F : Finset (Finset I)) (A : L → Finset I) (P : L → Finset V) (W : L → I → Finset V)
    (a b s m r h : ℕ) (mp : 0 < m) (bp : 2≤b) (hr : 2≤r) (rh : r≤h)
    (ht : h≤U.card) (room : U.card+r ≤ 2*h) (need : (a+b).choose a ≤ r) (dpos : D.Nonempty)
    (edges : ∀ e∈F, e⊆U ∧ e.card=2) (rich : ∀ l∈D, A l⊆U ∧ h≤(A l).card)
    (sparse : 2^(r+1)*r.choose 2*F.card ≤ U.card.choose 2)
    (dis : ∀ i∈U, ∀ j∈U, i≠j → Disjoint (C i) (C j))
    (unique : ∀ i∈D, ∀ j∈D, ∀ x∈P i, ∀ y∈P i, x≠y → x∈P j → y∈P j → i=j)
    (sub : ∀ l∈D, ∀ i∈A l, W l i ⊆ C i ∩ P l)
    (size : ∀ l∈D, ∀ i∈A l, m ≤ (W l i).card)
    (hit : ∀ l∈D, ∀ T⊆(A l).biUnion (W l), s≤T.card → ∃ x∈T, ∃ y∈T, G.Adj x y)
    (w : ℝ) (w0 : 0≤w) (weight : (b:ℝ)^2*w <
        (D.card:ℝ)/(2:ℝ)^(r+1)*(((b+1-s)*m^2:ℕ):ℝ)) :
    ∃ S⊆U, S.card=a ∧ (∀ e∈F, ¬e⊆S) ∧
      ∀ i∈S, ∀ j∈S, i<j → w ≤ (G.interedges (C i) (C j)).card := by
  classical
  obtain ⟨Q,qmem,clean,freq⟩ := common_fraction U D A F r h hr rh ht room dpos edges rich sparse
  obtain ⟨qU,qr⟩ := mem_powersetCard.mp qmem
  let B := D.filter (fun l => Q⊆A l)
  have bin (l) (hl : l∈B) := (mem_filter.mp hl).1
  have core (l) (hl : l∈B) : Q⊆A l := (mem_filter.mp hl).2
  have frac : (D.card:ℝ)/(2:ℝ)^(r+1) ≤ B.card := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]; exact_mod_cast freq
  obtain ⟨S,sq,sz,dense⟩ := dense_cells G Q C B P W a b s m mp bp (qr ▸ need)
    (fun i hi j hj => dis i (qU hi) j (qU hj))
    (fun i hi j hj => unique i (bin i hi) j (bin j hj))
    (fun l hl i hi => sub l (bin l hl) i (core l hl hi))
    (fun l hl i hi => size l (bin l hl) i (core l hl hi))
    (fun l hl T hT st => hit l (bin l hl) T (fun x hx => by obtain ⟨i,hi,xi⟩ := mem_biUnion.mp (hT hx); exact mem_biUnion.mpr ⟨i,core l hl hi,xi⟩) st)
    w w0 (weight.trans_le (mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg _)))
  exact ⟨S,sq.trans qU,sz,fun e he hs => clean e he (hs.trans sq),dense⟩
#print axioms extract
end SteinerRegularCore
