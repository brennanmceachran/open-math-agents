import contributions.Erdos559.SparseRegularity

/-!
# Equal regular cells for the red graph in Lemma 5.22

The sparse regularity lemma gives equitable parts. Densifier estimates
use parts of exactly equal size. This file constructs the equal parts,
bounds the uncovered remainder, and retains the two-sided regularity
test in Mathlib edge density. It supplies both directions of the
incidence count used as input to the alignment argument.
-/

namespace SparseRamseyRegular
open Finset SparseRamseyLocal
variable {V : Type*} [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem density_as_mathlib (p : ℝ) (A B : Finset V) :
    den G p A B = (G.edgeDensity A B:ℝ)/p := by
  rw [G.edgeDensity_def]
  push_cast
  unfold den ar
  ring

/-- To apply sparse regularity to a red subgraph on R inside U, upper
uniformity is required on the host at the adjusted ambient-size threshold. -/
theorem inherit_upper (subgraph : H≤G) (R U : Finset V) (sub : R⊆U)
    (g h p : ℝ) (threshold : g*U.card ≤ h*R.card) (host : Uniform G U g p) :
    Uniform H R h p := by
  intro A aR B bR dis aLarge bLarge
  have inc : H.interedges A B ⊆ G.interedges A B := by
    intro z hz
    obtain ⟨hx,hy,adj⟩ := H.mem_interedges_iff.mp hz
    exact G.mem_interedges_iff.mpr ⟨hx,hy,subgraph adj⟩
  have hh : ((H.interedges A B).card:ℝ) ≤ (G.interedges A B).card := by exact_mod_cast card_le_card inc
  exact hh.trans (host A (aR.trans sub) B (bR.trans sub) dis (threshold.trans aLarge) (threshold.trans bLarge))
#print axioms inherit_upper
end SparseRamseyRegular

namespace SparseRamseySlicing
open Finset SparseRamseyLocal SparseRamseyRegular SparseRamseyRefine SparseRamseyFaces
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The usual two-sided sparse regularity test in ordinary edge density. -/
def RegularPair (p e : ℝ) (A B : Finset V) := ∀ X ⊆ A, ∀ Y ⊆ B,
  e*A.card ≤ X.card → e*B.card ≤ Y.card →
    |(G.edgeDensity X Y:ℝ)-(G.edgeDensity A B:ℝ)| ≤ e*p

theorem regular_iff (p e : ℝ) (hp : 0<p) (A B : Finset V) :
    RegularPair G p e A B ↔ ¬ Irregular G p e A B := by
  have gap (X Y : Finset V) :
      |den G p X Y-den G p A B| = |(G.edgeDensity X Y:ℝ)-(G.edgeDensity A B:ℝ)|/p := by
    rw [density_as_mathlib,density_as_mathlib,← sub_div,abs_div,abs_of_pos hp]
  constructor
  · intro reg h
    obtain ⟨X,sx,Y,sy,bx,by',fail⟩ := h
    rw [gap,lt_div_iff₀ hp] at fail
    exact (not_lt_of_ge (reg X sx Y sy bx by')) fail
  · intro ok X sx Y sy bx by'
    by_contra! fail
    apply ok
    refine ⟨X,sx,Y,sy,bx,by',?_⟩
    rwa [gap,lt_div_iff₀ hp]

theorem slice_half (A B A' B' : Finset V) (aa : A'⊆A) (bb : B'⊆B)
    (largeA : (A.card:ℝ) ≤ 2*A'.card) (largeB : (B.card:ℝ) ≤ 2*B'.card)
    (p e : ℝ) (ep : 0≤e) (es : e≤1) (reg : RegularPair G p (e/2) A B) :
    RegularPair G p e A' B' := by
  intro X Xs Y Ys bx by'
  have a : e/2*A.card ≤ A'.card := by nlinarith [mul_le_mul_of_nonneg_right es (Nat.cast_nonneg (α := ℝ) A.card)]
  have b : e/2*B.card ≤ B'.card := by nlinarith [mul_le_mul_of_nonneg_right es (Nat.cast_nonneg (α := ℝ) B.card)]
  have p1 := reg A' aa B' bb a b
  have p2 := reg X (Xs.trans aa) Y (Ys.trans bb)
    (by nlinarith [mul_le_mul_of_nonneg_left largeA ep]) (by nlinarith [mul_le_mul_of_nonneg_left largeB ep])
  have h := abs_sub_le ((G.edgeDensity X Y):ℝ) (G.edgeDensity A B:ℝ) (G.edgeDensity A' B':ℝ)
  rw [abs_sub_comm (G.edgeDensity A B:ℝ) (G.edgeDensity A' B':ℝ)] at h
  linarith only [h,p1,p2]

/-- Cutting each class down to the floor of the mean gives equally sized
disjoint cells. Fewer than t vertices are discarded. -/
theorem equal_cells {t : ℕ} (R : Finset V) (π : V → Fin t) (tp : 0<t)
    (bal : Equitable (fun i => select R π {i})) :
    ∃ C : Fin t → Finset V, (∀ i, C i ⊆ select R π {i}) ∧
      (∀ i, (C i).card=R.card/t) ∧ (∀ i j, i≠j → Disjoint (C i) (C j)) ∧
      (R \ univ.biUnion C).card = R.card%t ∧
      ∀ i, (select R π {i}).card ≤ R.card/t+1 := by
  classical
  let P (i : Fin t) := select R π {i}
  have cover := part_cover R π
  change ∑ j, (P j).card = R.card at cover
  have lower (i : Fin t) : R.card/t ≤ (P i).card := by
    by_contra! fail
    have h : ∑ j, (P j).card < ∑ _j : Fin t, ((P i).card+1) := by
      apply sum_lt_sum (fun j _ => bal j i)
      exact ⟨i,mem_univ _,Nat.lt_succ_self _⟩
    simp only [cover,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact (not_lt_of_ge ((Nat.le_div_iff_mul_le tp).mp fail)) (by simpa [Nat.mul_comm] using h)
  have upper (i : Fin t) : (P i).card ≤ R.card/t+1 := by
    by_contra! fail
    have h (j : Fin t) : R.card/t+1 ≤ (P j).card := by have H := bal i j; change (P i).card ≤ (P j).card+1 at H; omega
    have s := sum_le_sum (s := (univ : Finset (Fin t))) (fun j _ => h j)
    simp only [cover,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    exact (not_lt_of_ge s) (Nat.lt_mul_div_succ _ tp)
  choose C sub card using fun i => exists_subset_card_eq (lower i)
  have dis (i j : Fin t) (hne : i≠j) : Disjoint (C i) (C j) := by
    apply disjoint_left.mpr
    intro v hi hj
    have h1 : π v = i := mem_singleton.mp (mem_filter.mp (sub i hi)).2
    have h2 : π v = j := mem_singleton.mp (mem_filter.mp (sub j hj)).2
    exact hne (h1.symm.trans h2)
  refine ⟨C,sub,card,dis,?_,upper⟩
  have unionSub : univ.biUnion C ⊆ R := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (sub i hi)).1
  rw [card_sdiff_of_subset unionSub,card_biUnion (fun i _ j _ h => dis i j h)]
  simp only [card,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change R.card - t*(R.card/t) = R.card%t
  exact Nat.sub_eq_of_eq_add (by simpa [Nat.add_comm] using (Nat.div_add_mod R.card t).symm)
#print axioms equal_cells
#print axioms slice_half
end SparseRamseySlicing

namespace SparseRamseySlicing
open Finset SparseRamseyLocal SparseRamseyFaces SparseRamseyRegular SparseRamseyScales
variable {V : Type*} [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

noncomputable def cellBase (e : ℝ) (t₀ : ℕ) :=
  let d := min (e/2) 1
  size d (max 2 t₀) (⌈1536/d^5⌉₊+1)

/-- Equal-order regular cells for the red graph on a large vertex subset.
The host threshold is alpha times the regularity threshold. All constants
are independent of the choice of red subgraph and vertex subset. -/
theorem red_cells (e α : ℝ) (ep : 0<e) (es : e≤1) (ap : 0<α) (asmall : α≤1)
    (t₀ : ℕ) (tp : 0<t₀) :
    ∃ T : ℕ, ∃ g : ℝ, T=4*cellBase e t₀ ∧ g=(1/(2*(cellBase e t₀:ℝ)))*α ∧ 0<g ∧ ∀ (U R : Finset V) (p : ℝ), 0<p → H≤G → R⊆U →
      α*U.card ≤ R.card → (2*(T:ℝ) ≤ α*U.card) →
      (∀ A ⊆ U, ∀ B ⊆ U, Disjoint A B → g*U.card ≤ A.card → g*U.card ≤ B.card →
       ((G.interedges A B).card:ℝ) ≤ (1+g)*p*A.card*B.card) →
      ∃ t : ℕ, t₀≤t ∧ t≤T ∧ ∃ C : Fin t → Finset V, ∃ B : Finset (Fin t×Fin t),
        (∀ i, C i ⊆ R) ∧ (∀ i j, i≠j → Disjoint (C i) (C j)) ∧
        (∀ i, (C i).card=R.card/t) ∧ (α*U.card ≤ 2*T*(R.card/t:ℕ)) ∧
        (R \ univ.biUnion C).card = R.card%t ∧
        (B.card:ℝ) ≤ (e/2)*t*((t:ℝ)-1)/2 ∧
        ∀ i j, i<j → (i,j)∉B → RegularPair H p e (C i) (C j) := by
  classical
  let d := min (e/2) 1
  let s := max 2 t₀
  let M := size d s (⌈1536/d^5⌉₊+1)
  let T := 4*M
  let gam : ℝ := 1/(2*M)
  obtain ⟨gp,main⟩ := sparse_regularity H (e/2) (by positivity) t₀ tp
  have tm : t₀≤M := (le_max_right 2 t₀).trans (size_mono d s (Nat.zero_le _))
  have top : t₀≤T := by dsimp [T]; omega
  have gpos : 0<gam := gp
  refine ⟨T,gam*α,rfl,rfl,mul_pos gpos ap,?_⟩
  intro U R p hp HG RU dense room host
  have nr : 2*T ≤ R.card := by exact_mod_cast room.trans dense
  have adm (A B : Finset V) (hA : A⊆R) (hB : B⊆R) (dis : Disjoint A B)
      (ma : gam*R.card ≤ A.card) (mb : gam*R.card ≤ B.card) :
      ((H.interedges A B).card:ℝ) ≤ (1+gam)*p*A.card*B.card := by
    have thr : gam*α*U.card ≤ gam*R.card := by rw [mul_assoc]; gcongr
    have h := host A (hA.trans RU) B (hB.trans RU) dis (thr.trans ma) (thr.trans mb)
    have leE : H.interedges A B ⊆ G.interedges A B := fun z hz => by
      obtain ⟨hx,hy,adj⟩ := H.mem_interedges_iff.mp hz
      exact G.mem_interedges_iff.mpr ⟨hx,hy,HG adj⟩
    have inc : ((H.interedges A B).card:ℝ) ≤ (G.interedges A B).card := by exact_mod_cast card_le_card leE
    apply (inc.trans h).trans
    gcongr
    exact mul_le_of_le_one_right gpos.le asmall
  obtain ⟨t,low,high,π,bal,few⟩ := main R p hp (by omega) (fun A hA B hB => adm A B hA hB)
  change t ≤ T at high
  have tpos := tp.trans_le low
  have mr : t ≤ R.card := by omega
  have mpos : 0 < R.card/t := Nat.div_pos mr tpos
  obtain ⟨C,sub,card,dis,remn,up⟩ := equal_cells R π tpos bal
  let B := bad H p (e/2) (fun i => select R π {i})
  have lower : R.card ≤ 2*T*(R.card/t) := by
    have h := Nat.lt_mul_div_succ R.card tpos
    have h1 : t*(R.card/t+1) ≤ T*(2*(R.card/t)) := Nat.mul_le_mul high (by omega)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc] using h.le.trans h1
  refine ⟨t,low,high,C,B,fun i => (sub i).trans (filter_subset ..),dis,card,
    dense.trans (by exact_mod_cast lower),remn,few,?_⟩
  intro i j lt hgood
  have rg : RegularPair H p (e/2) (select R π {i}) (select R π {j}) := by
    apply (regular_iff H p (e/2) hp _ _).mpr
    intro h
    exact hgood (mem_filter.mpr ⟨mem_univ _,lt,h⟩)
  have half (i : Fin t) : ((select R π {i}).card:ℝ) ≤ 2*(C i).card := by
    rw [card]
    exact_mod_cast (show (select R π {i}).card ≤ 2*(R.card/t) by have u := up i; omega)
  exact slice_half H _ _ _ _ (sub i) (sub j) (half i) (half j) p e ep.le es rg
#print axioms red_cells
end SparseRamseySlicing

/-! Densifier incidence counts for equal cells after an exceptional set is removed. -/
namespace SparseRamseyIncidence
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable def heavy {I : Type*} [Fintype I] (C : I → Finset V) (W : Finset V) (b : ℝ) (m : ℕ) :=
  univ.filter fun i => b*m ≤ ((C i ∩ W).card:ℝ)

/-- The exceptional vertices may all belong to W. Budgeting their actual
number still forces beta*t large intersections. -/
theorem rows {t : ℕ} (R W : Finset V) (C : Fin t → Finset V)
    (WR : W⊆R) (m : ℕ) (mp : 0 < m) (sizes : ∀ i, (C i).card=m)
    (b : ℝ) (bp : 0≤b)
    (mass : 2*b*t*m+((R\univ.biUnion C).card:ℝ) ≤ W.card) :
    b*t ≤ (heavy C W b m).card := by
  classical
  let E := R\univ.biUnion C
  let B := heavy C W b m
  have cover : W ⊆ E ∪ univ.biUnion (fun i => C i ∩ W) := by
    intro v hv
    by_cases h : v∈univ.biUnion C
    · obtain ⟨i,_,hc⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hc,hv⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨WR hv,h⟩)
  have count := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))
  have count' : (W.card:ℝ) ≤ E.card+∑ i, ((C i ∩ W).card:ℝ) := by exact_mod_cast count
  have bounds (i : Fin t) : ((C i ∩ W).card:ℝ) ≤ b*m + (if i∈B then (m:ℝ) else 0) := by
    by_cases h : i∈B
    · have hi := card_le_card (inter_subset_left (s₁:=C i) (s₂:=W))
      rw [sizes] at hi
      rw [if_pos h]
      linarith only [show ((C i ∩ W).card:ℝ) ≤ m by exact_mod_cast hi,mul_nonneg bp (Nat.cast_nonneg (α := ℝ) m)]
    · have hi : ((C i ∩ W).card:ℝ) < b*m := by
        by_contra! hh
        exact h (mem_filter.mpr ⟨mem_univ _,hh⟩)
      simp [h,hi.le]
  have total := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ => bounds i)
  rw [sum_add_distrib,← sum_filter] at total
  have filt : univ.filter (fun i => i∈B) = B := by ext; simp
  simp only [filt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by exact_mod_cast mp)
  change 2*b*t*m+(E.card:ℝ) ≤ W.card at mass
  linarith only [mass,count',total]

/-- No one cell can be heavy in more than 1/b mutually disjoint classes. -/
theorem columns {J : Type*} [Fintype J] (C : Finset V) (W : J → Finset V)
    (dis : ∀ i j, i≠j → Disjoint (W i) (W j)) (b : ℝ) (cp : 0<C.card) :
    b*((univ.filter (fun j => b*C.card ≤ ((C ∩ W j).card:ℝ))).card:ℝ) ≤ 1 := by
  classical
  let B := univ.filter (fun j => b*C.card ≤ ((C ∩ W j).card:ℝ))
  have sub : B.biUnion (fun j => C ∩ W j) ⊆ C := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hj).1
  have h := card_le_card sub
  rw [card_biUnion (fun i _ j _ dij => (dis i j dij).mono inter_subset_right inter_subset_right)] at h
  have hr : ∑ j∈B, ((C ∩ W j).card:ℝ) ≤ C.card := by exact_mod_cast h
  have bound := sum_le_sum (s := B) (fun j hj => (show b*C.card ≤ ((C ∩ W j).card:ℝ) from (mem_filter.mp hj).2))
  simp only [sum_const,nsmul_eq_mul] at bound
  apply le_of_mul_le_mul_right _ (show 0 < (C.card:ℝ) by exact_mod_cast cp)
  change b*(B.card:ℝ)*C.card ≤ 1*C.card
  linarith only [hr,bound]
#print axioms rows
#print axioms columns
end SparseRamseyIncidence

namespace SparseRamseyInterface
open Finset SparseRamseySlicing SparseRamseyIncidence
variable {V L J : Type*} [DecidableEq V] [Fintype J]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A single equal-cell system works for all layers and all densifier
classes, even if the coloring and the classes are chosen after the host.
The first count is the minimum row size needed for alignment. The second
is the maximum number of classes a cell can represent in a fixed layer. -/
theorem cells_and_incidence (e α : ℝ) (ep : 0<e) (es : e≤1) (ap : 0<α) (a1 : α≤1)
    (t₀ : ℕ) (tp : 0<t₀) :
    ∃ T : ℕ, ∃ g : ℝ, T=4*cellBase e t₀ ∧ g=(1/(2*(cellBase e t₀:ℝ)))*α ∧ 0<g ∧ ∀ (U R : Finset V) (p β : ℝ) (W : L → J → Finset V),
      0<p → H≤G → R⊆U → α*U.card ≤ R.card → 2*(T:ℝ) ≤ α*U.card →
      0<β → (T:ℝ) ≤ β*R.card →
      (∀ A ⊆ U, ∀ B ⊆ U, Disjoint A B → g*U.card ≤ A.card → g*U.card ≤ B.card →
        ((G.interedges A B).card:ℝ) ≤ (1+g)*p*A.card*B.card) →
      (∀ l j, W l j ⊆ R) → (∀ l j, 3*β*R.card ≤ (W l j).card) →
      (∀ l i j, i≠j → Disjoint (W l i) (W l j)) →
      ∃ t : ℕ, t₀≤t ∧ t≤T ∧ ∃ C : Fin t → Finset V, ∃ B : Finset (Fin t×Fin t),
        (∀ i, C i ⊆ R) ∧ (∀ i j, i≠j → Disjoint (C i) (C j)) ∧
        (∀ i, (C i).card=R.card/t) ∧ (α*U.card ≤ 2*T*(R.card/t:ℕ)) ∧
        (B.card:ℝ) ≤ (e/2)*t*((t:ℝ)-1)/2 ∧
        (∀ i j, i<j → (i,j)∉B → RegularPair H p e (C i) (C j)) ∧
        (∀ l j, β*t ≤ (heavy C (W l j) β (R.card/t)).card) ∧
        (∀ l i, β*((univ.filter (fun j => β*(R.card/t:ℕ) ≤ ((C i ∩ W l j).card:ℝ))).card:ℝ) ≤ 1) := by
  classical
  obtain ⟨T,g,Tval,gval,gp,rc⟩ := red_cells G H e α ep es ap a1 t₀ tp
  refine ⟨T,g,Tval,gval,gp,?_⟩
  intro U R p β W hp HG RU dense room bp loss host inside mass separate
  obtain ⟨t,low,high,C,B,sub,dis,sz,area,remn,few,reg⟩ := rc U R p hp HG RU dense room host
  have tpos := tp.trans_le low
  have countN : 2*T ≤ R.card := by exact_mod_cast room.trans dense
  have mp : 0 < R.card/t := Nat.div_pos (by omega) tpos
  have count : (t:ℝ)*(R.card/t:ℕ) ≤ R.card := by exact_mod_cast Nat.mul_div_le R.card t
  have remBound : ((R\univ.biUnion C).card:ℝ) ≤ β*R.card := by
    rw [remn]
    apply le_trans _ loss
    exact_mod_cast (Nat.mod_lt R.card tpos).le.trans high
  refine ⟨t,low,high,C,B,sub,dis,sz,area,few,reg,?_,?_⟩
  · intro l j
    apply rows R (W l j) C (inside l j) (R.card/t) mp sz β bp.le
    linarith only [mass l j,remBound,mul_le_mul_of_nonneg_left count bp.le]
  · intro l i
    simpa [sz] using columns (C i) (W l) (separate l) β (by rw [sz]; exact mp)
#print axioms cells_and_incidence
end SparseRamseyInterface
