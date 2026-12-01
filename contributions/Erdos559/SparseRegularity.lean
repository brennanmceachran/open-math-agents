import Mathlib
/-!
# Sparse regularity for upper-uniform graphs

This file formalizes the sparse regularity input used in Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*, Theorem 3.7
(https://arxiv.org/abs/2207.05048). The proof uses a capped quadratic energy
and equitable contiguous refinement of the simultaneous witness signatures.
The final statement is `SparseRamseyRegular.sparse_regularity`.
-/


/-! Stability of sparse irregularity witnesses when rounding a refinement. -/
namespace SparseRamseyRounding
open Finset

/-- Areas and edge masses are normalized by the parent area and by p times the
parent area respectively. The hypotheses on dropped area and edge weight are
absolute; both signs of the irregularity witness are preserved. -/
theorem trim {e x a b E F d : ℝ} (ep : 0<e) (small : e ≤ 1) (x0 : 0 ≤ x) (x2 : x ≤ 2)
    (area : e^2  ≤  a) (ab : b ≤ a) (lost : a-b ≤ d) (edges : F ≤ E) (lostE : E-F ≤ 2*d)
    (dsmall : 4*d ≤ e^3) (gap : e*a  ≤  |E-x*a|) :
    e^2/2  ≤  b ∧ (e/2)*b  ≤  |F-x*b| := by
  have e3 : e^3  ≤  e^2 := by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr small)]
  have eA : e^3  ≤  e*a := by nlinarith [mul_le_mul_of_nonneg_left area ep.le]
  have dpos : 0 ≤ d := by linarith
  have defect : x*(a-b)  ≤  2*d :=
    (mul_le_mul_of_nonneg_left lost x0).trans (mul_le_mul_of_nonneg_right x2 dpos)
  constructor
  · linarith
  · rcases le_total 0 (E-x*a) with h | h
    · rw [abs_of_nonneg h] at gap
      apply le_trans _ (le_abs_self _)
      nlinarith [mul_nonneg x0 (sub_nonneg.mpr ab),mul_le_mul_of_nonneg_left ab ep.le]
    · rw [abs_of_nonpos h] at gap
      apply le_trans _ (neg_le_abs _)
      nlinarith [mul_le_mul_of_nonneg_left ab ep.le]

variable {V A B : Type*} [DecidableEq A] [DecidableEq B]
/-- Count vertices in fine cells that cannot be retained whole. Each such cell
is charged to one distinct seam between coarse atoms. -/
theorem spill_bound [DecidableEq V] (S : Finset V) (cell : V → A)
    (mixed : Finset A) (seams : Finset B) (charge : A → B)
    (hinj : Set.InjOn charge (mixed : Set A))
    (hs : ∀ i∈mixed, charge i∈seams) (w : ℕ)
    (cap : ∀ i∈mixed, (S.filter fun v => cell v=i).card  ≤  w) :
    (S.filter (fun v => cell v∈mixed)).card  ≤  seams.card*w := by
  have eqv : S.filter (fun v => cell v∈mixed) =
      mixed.biUnion (fun i => S.filter (fun v => cell v=i)) := by ext v; simp; aesop
  rw [eqv]
  have num : mixed.card ≤ seams.card := by
    calc
      mixed.card = (mixed.image charge).card := (Finset.card_image_of_injOn hinj).symm
      _  ≤  _ := Finset.card_le_card (Finset.image_subset_iff.mpr hs)
  calc
    _  ≤  ∑ i∈mixed, (S.filter fun v => cell v=i).card := Finset.card_biUnion_le
    _  ≤  ∑ _i∈mixed, w := Finset.sum_le_sum cap
    _  ≤  _ := by simpa using Nat.mul_le_mul_right w num
#print axioms trim
#print axioms spill_bound
end SparseRamseyRounding

namespace SparseRamseyRounding
/-- If the removed fringe costs little absolute area and normalized edge mass,
then the surviving rectangle has the density gap needed by graph_gain. -/
theorem trim_means {e x a b y z d : ℝ} (ep : 0<e) (small : e≤1) (x0 : 0≤x) (x2 : x≤2)
    (area : e^2 ≤ a) (ab : b≤a) (lost : a-b≤d)
    (edges : b*z≤a*y) (lostE : a*y-b*z≤2*d) (dsmall : 4*d≤e^3)
    (gap : e≤|y-x|) : (e/2)^2 ≤ b ∧ e/2 ≤ |z-x| := by
  have a0 := (sq_nonneg e).trans area
  have g := mul_le_mul_of_nonneg_right gap a0
  have eqv (q v : ℝ) (q0 : 0≤q) : |q*v-x*q| = |v-x| * q := by
    rw [show q*v-x*q=(v-x)*q by ring,abs_mul,abs_of_nonneg q0]
  rw [← eqv a y a0] at g
  obtain ⟨big,sep⟩ := trim ep small x0 x2 area ab lost edges lostE dsmall g
  have bp : 0<b := by nlinarith [sq_pos_of_pos ep]
  rw [eqv b z bp.le] at sep
  exact ⟨by nlinarith [sq_nonneg e],le_of_mul_le_mul_right sep bp⟩

/-- Dropping at most k and l units of relative side length costs at most k+l
in relative rectangle area. This also bounds the upper-uniform fringe term. -/
theorem trim_area {u v s t k l : ℝ} (su : s ≤ u) (tv : t ≤ v) (s0 : 0 ≤ s)
    (v0 : 0 ≤ v) (u1 : u ≤ 1) (v1 : v ≤ 1) (sk : u-s ≤ k) (tl : v-t ≤ l) :
    u*v-s*t ≤ k+l := by
  have h1 := mul_le_mul_of_nonneg_left v1 (sub_nonneg.mpr su)
  have h2 := mul_le_mul_of_nonneg_right (su.trans u1) (sub_nonneg.mpr tv)
  nlinarith
#print axioms trim_means
#print axioms trim_area
end SparseRamseyRounding


/-! Upper uniformity controls the edge mass lost in small boundary cells. -/
namespace SparseRamseyCuts
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fringe (A B X Y X' Y' : Finset V) (xA : X ⊆ A) (yB : Y ⊆ B)
    (xx : X' ⊆ X) (yy : Y' ⊆ Y) (k l : ℕ)
    (left : (X\X').card ≤ k) (right : (Y\Y').card ≤ l)
    (kA : k ≤ A.card) (lB : l ≤ B.card) (p : ℝ)
    (row : ∀ U ⊆ A, U.card=k → ((G.interedges U B).card:ℝ) ≤ 2*p*k*B.card)
    (col : ∀ W ⊆ B, W.card=l → ((G.interedges A W).card:ℝ) ≤ 2*p*A.card*l) :
    ((G.interedges X Y).card:ℝ)-((G.interedges X' Y').card:ℝ) ≤
      2*p*(k*B.card+(A.card:ℝ)*l) := by
  obtain ⟨U,xU,UA,Uk⟩ := exists_subsuperset_card_eq
    ((Finset.sdiff_subset : X\X' ⊆ X).trans xA) left kA
  obtain ⟨W,yW,WB,Wl⟩ := exists_subsuperset_card_eq
    ((Finset.sdiff_subset : Y\Y' ⊆ Y).trans yB) right lB
  have cover : G.interedges X Y ⊆ G.interedges X' Y' ∪ G.interedges U B ∪ G.interedges A W := by
    intro e he
    obtain ⟨ex,ey,adj⟩ := G.mem_interedges_iff.mp he
    by_cases hx : e.1∈X'
    · by_cases hy : e.2∈Y'
      · exact mem_union_left _ (mem_union_left _ (G.mem_interedges_iff.mpr ⟨hx,hy,adj⟩))
      · exact mem_union_right _ (G.mem_interedges_iff.mpr ⟨xA ex,yW (mem_sdiff.mpr ⟨ey,hy⟩),adj⟩)
    · exact mem_union_left _ (mem_union_right _ (G.mem_interedges_iff.mpr ⟨xU (mem_sdiff.mpr ⟨ex,hx⟩),yB ey,adj⟩))
  have H : (G.interedges X Y).card ≤ (G.interedges X' Y').card+(G.interedges U B).card+(G.interedges A W).card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have HR : ((G.interedges X Y).card:ℝ) ≤ (G.interedges X' Y').card+(G.interedges U B).card+(G.interedges A W).card := by exact_mod_cast H
  push_cast
  linarith only [HR,row U UA Uk,col W WB Wl]
#print axioms fringe
end SparseRamseyCuts

namespace SparseRamseyLocal
open Finset SparseRamseyRounding
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def ar (A B : Finset V) : ℝ := (A.card:ℝ)*B.card
noncomputable def den (p : ℝ) (A B : Finset V) :=
  ((G.interedges A B).card:ℝ)/(p*ar A B)

theorem edge_identity (p : ℝ) (hp : 0<p) (X Y : Finset V) :
    ar X Y * den G p X Y = ((G.interedges X Y).card:ℝ)/p := by
  by_cases z : ar X Y = 0
  · have hc : (X ×ˢ Y).card = 0 := by
      rw [card_product]
      unfold ar at z
      exact_mod_cast z
    have hE : (G.interedges X Y).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [← hc]
      apply card_le_card
      intro e he
      obtain ⟨hx,hy,_⟩ := G.mem_interedges_iff.mp he
      exact mem_product.mpr ⟨hx,hy⟩
    simp [z,hE]
  · unfold den
    field_simp

/-- Start from the original irregularity witness X,Y. Retain the unions of
full cells X',Y'. The two large-cut bounds and two integral spill budgets
suffice to retain a half-strength irregularity witness. -/
theorem rounded_gap (A B X Y X' Y' : Finset V) (xA : X⊆A) (yB : Y⊆B)
    (xx : X'⊆X) (yy : Y'⊆Y) (k l : ℕ)
    (left : (X\X').card ≤ k) (right : (Y\Y').card ≤ l) (kA : k≤A.card) (lB : l≤B.card)
    (p e : ℝ) (hp : 0<p) (ep : 0<e) (es : e≤1) (Ppos : 0<ar A B)
    (bigX : e*A.card ≤ X.card) (bigY : e*B.card ≤ Y.card)
    (parent : den G p A B ≤ 2) (gap : e ≤ |den G p X Y - den G p A B|)
    (budget : 4*((k:ℝ)*B.card + A.card*(l:ℝ)) ≤ e^3*ar A B)
    (row : ∀ U ⊆ A, U.card=k → ((G.interedges U B).card:ℝ) ≤ 2*p*k*B.card)
    (col : ∀ W ⊆ B, W.card=l → ((G.interedges A W).card:ℝ) ≤ 2*p*A.card*l) :
    ar A B*(e/2)^2 ≤ ar X' Y' ∧ e/2 ≤ |den G p X' Y' - den G p A B| := by
  let R := ar A B
  let D : ℝ := k*B.card+(A.card:ℝ)*l
  have Rpos : 0 < R := Ppos
  have ab : ar X' Y' ≤ ar X Y := by unfold ar; gcongr <;> apply card_le_card <;> assumption
  have large := mul_le_mul bigX bigY (by positivity) (by positivity)
  have big : e^2 ≤ ar X Y / R := by
    apply (le_div_iff₀ Rpos).mpr
    dsimp [R,ar] at *
    linarith only [large]
  have xdrop := Finset.card_sdiff_add_card_eq_card xx
  have ydrop := Finset.card_sdiff_add_card_eq_card yy
  have dxN : X.card ≤ X'.card+k := by omega
  have dyN : Y.card ≤ Y'.card+l := by omega
  have dx : (X.card:ℝ)-X'.card ≤ k := by
    have h : (X.card:ℝ) ≤ X'.card+k := by exact_mod_cast dxN
    linarith
  have dy : (Y.card:ℝ)-Y'.card ≤ l := by
    have h : (Y.card:ℝ) ≤ Y'.card+l := by exact_mod_cast dyN
    linarith
  have ay : (Y.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card yB
  have ax : (X'.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card (xx.trans xA)
  have lost : ar X Y - ar X' Y' ≤ D := by
    have h1 := mul_le_mul dx ay (by positivity) (Nat.cast_nonneg k)
    have h2 := mul_le_mul_of_nonneg_left dy (Nat.cast_nonneg (α := ℝ) X'.card)
    have h3 := mul_le_mul_of_nonneg_right ax (Nat.cast_nonneg (α := ℝ) l)
    unfold ar D
    linarith only [h1,h2,h3]
  have ed := card_le_card (G.interedges_mono xx yy)
  have edges : ((G.interedges X' Y').card:ℝ) ≤ (G.interedges X Y).card := by exact_mod_cast ed
  have lostE := SparseRamseyCuts.fringe G A B X Y X' Y' xA yB xx yy k l left right kA lB p row col
  have idn (U W : Finset V) : ar U W/R*den G p U W = (((G.interedges U W).card:ℝ)/p)/R := by
    rw [← edge_identity G p hp U W]
    ring
  have sub := trim_means ep es (show 0≤den G p A B by unfold den ar; positivity) parent big
    (div_le_div_of_nonneg_right ab Rpos.le)
    (show ar X Y/R-ar X' Y'/R ≤ D/R by rw [← sub_div]; gcongr)
    (show ar X' Y'/R*den G p X' Y' ≤ ar X Y/R*den G p X Y by rw [idn,idn]; gcongr)
    (show ar X Y/R*den G p X Y-ar X' Y'/R*den G p X' Y' ≤ 2*(D/R) by
      rw [idn,idn,← sub_div,← sub_div,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ Rpos.le
      apply (div_le_iff₀ hp).mpr
      dsimp [D]; linarith only [lostE])
    (show 4*(D/R) ≤ e^3 by rw [← mul_div_assoc,div_le_iff₀ Rpos]; exact budget) gap
  exact ⟨by simpa only [mul_comm] using (le_div_iff₀ Rpos).mp sub.1,sub.2⟩

#print axioms rounded_gap
end SparseRamseyLocal



/-! A capped quadratic energy for sparse regularity refinements with tiny atoms. -/
namespace SparseRamseyEnergy
open Finset
noncomputable def phi (x : ℝ) := if x ≤ 3 then x^2 else 6*x-9
def slope (x : ℝ) := 2*min x 3

theorem tangent (x y : ℝ) : phi x+slope x*(y-x)  ≤  phi y := by
  by_cases hx : x  ≤  3
  · rw [slope,min_eq_left hx]
    by_cases hy : y  ≤  3
    · simp [phi,hx,hy]; nlinarith [sq_nonneg (y-x)]
    · simp [phi,hx,hy]
      nlinarith [sq_nonneg (3-x),mul_nonneg (sub_nonneg.mpr hx) (show 0  ≤  y-3 by linarith)]
  · have hx' : 3  ≤  x := by linarith
    rw [slope,min_eq_right hx']
    by_cases hy : y  ≤  3
    · simp [phi,hx,hy]; nlinarith [sq_nonneg (y-3)]
    · simp [phi,hx,hy]; linarith

theorem defect {x y e : ℝ} (hx : x ≤ 2) (he : 0 ≤ e) (small : e ≤ 1)
    (gap : e  ≤  |y-x|) : phi x+slope x*(y-x)+e^2  ≤  phi y := by
  have x3 : x ≤ 3 := by linarith
  simp only [phi,slope,if_pos x3,min_eq_left x3]
  split_ifs with h
  · have sq := pow_le_pow_left₀ he gap 2
    rw [sq_abs] at sq
    nlinarith
  · have h1 : e^2 ≤ 1 := by simpa using pow_le_pow_left₀ he small 2
    nlinarith [sq_nonneg (2-x),mul_nonneg (show 0 ≤ 3-x by linarith) (show 0 ≤ y-3 by linarith)]

theorem bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x ∧ phi x ≤ 6*x := by
  simp only [phi]
  split_ifs with h
  · constructor <;> nlinarith [sq_nonneg x,mul_nonneg hx (show 0 ≤ 6-x by linarith)]
  · constructor <;> linarith

variable {ι : Type*}
def mass (S : Finset ι) (w : ι → ℝ) := ∑ i∈S, w i
def moment (S : Finset ι) (w f : ι → ℝ) := ∑ i∈S, w i*f i
noncomputable def energy (S : Finset ι) (w f : ι → ℝ) := ∑ i∈S, w i*phi (f i)

theorem linear_lower (S : Finset ι) (w f : ι → ℝ) (pos : ∀ i∈S, 0 ≤ w i) (x : ℝ) :
    mass S w*phi x+slope x*(moment S w f-mass S w*x)  ≤  energy S w f := by
  calc
    _ = ∑ i∈S, w i*(phi x+slope x*(f i-x)) := by
      simp only [mass,moment,Finset.sum_mul,mul_sub,Finset.mul_sum,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _  ≤  _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (tangent x _) (pos i hi)

theorem jensen (S : Finset ι) (w f : ι → ℝ) (pos : ∀ i∈S, 0 ≤ w i) (x : ℝ)
    (mean : moment S w f=mass S w*x) : mass S w*phi x  ≤  energy S w f := by
  simpa [mean] using linear_lower S w f pos x

/-- A witness subrectangle of relative area at least e² and normalized density
differing by e from its parent raises energy by at least area(parent)*e⁴. -/
theorem refinement_gain [DecidableEq ι] (S J : Finset ι) (sub : J ⊆ S) (w f : ι → ℝ)
    (pos : ∀ i∈S, 0 ≤ w i) (x y e : ℝ) (hx : x ≤ 2) (he : 0 ≤ e) (small : e ≤ 1)
    (mean : moment S w f=mass S w*x) (wmean : moment J w f=mass J w*y)
    (area : mass S w*e^2  ≤  mass J w) (gap : e  ≤  |y-x|) :
    mass S w*(phi x+e^4)  ≤  energy S w f := by
  have hind := jensen J w f (fun i hi => pos i (sub hi)) y wmean
  have comp := linear_lower (S\J) w f (fun i hi => pos i (Finset.mem_sdiff.mp hi).1) x
  have wm : mass (S\J) w+mass J w=mass S w := Finset.sum_sdiff sub
  have mom : moment (S\J) w f+moment J w f=moment S w f := Finset.sum_sdiff sub
  have eng : energy (S\J) w f+energy J w f=energy S w f := Finset.sum_sdiff sub
  have pJ : 0 ≤ mass J w := Finset.sum_nonneg (fun i hi => pos i (sub hi))
  have det := mul_le_mul_of_nonneg_left (defect hx he small gap) pJ
  have ar := mul_le_mul_of_nonneg_right area (sq_nonneg e)
  rw [mean,wmean] at mom
  have m' : mass (S\J) w=mass S w-mass J w := by linarith
  have m'' : moment (S\J) w f=mass S w*x-mass J w*y := by linarith
  rw [m',m''] at comp
  linarith only [comp,hind,eng,det,ar]
#print axioms tangent
#print axioms refinement_gain
end SparseRamseyEnergy

namespace SparseRamseyFaces
open Finset SparseRamseyEnergy
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def rect (A B : Finset V) (a : V → I) (b : V → K) (D : Finset (I × K)) :=
  (A ×ˢ B).filter fun z => (a z.1,b z.2) ∈ D
def edges (A B : Finset V) (a : V → I) (b : V → K) (D : Finset (I × K)) :=
  (G.interedges A B).filter fun z => (a z.1,b z.2) ∈ D

variable (A B : Finset V) (a : V → I) (b : V → K)
theorem sum_area (D : Finset (I × K)) :
    ∑ c ∈ D, (rect A B a b {c}).card = (rect A B a b D).card := by
  simpa [rect] using sum_card_fiberwise_eq_card_filter (A ×ˢ B) D (fun z => (a z.1,b z.2))
theorem sum_edges (D : Finset (I × K)) :
    ∑ c ∈ D, (edges G A B a b {c}).card = (edges G A B a b D).card := by
  simpa [edges] using sum_card_fiberwise_eq_card_filter (G.interedges A B) D (fun z => (a z.1,b z.2))

def area (D : Finset (I × K)) : ℝ := (rect A B a b D).card
noncomputable def density (p : ℝ) (D : Finset (I × K)) : ℝ :=
  (edges G A B a b D).card / (p * area A B a b D)

theorem count_density (p : ℝ) (hp : 0 < p) (D : Finset (I × K)) :
    area A B a b D * density G A B a b p D = (edges G A B a b D).card / p := by
  have sub : edges G A B a b D ⊆ rect A B a b D := by
    intro z hz
    obtain ⟨hm,hd⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,_⟩ := G.mem_interedges_iff.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hd⟩
  by_cases h : (rect A B a b D).card = 0
  · have hh : (edges G A B a b D).card = 0 := Nat.eq_zero_of_le_zero (h ▸ card_le_card sub)
    simp [density,area,h,hh]
  · have nz : area A B a b D ≠ 0 := by unfold area; exact_mod_cast h
    unfold density
    field_simp

theorem mass_area (D : Finset (I × K)) :
    mass D (fun c => area A B a b {c}) = area A B a b D := by
  unfold mass area
  simp only
  exact_mod_cast sum_area A B a b D

theorem face_mean (D : Finset (I × K)) (p : ℝ) (hp : 0<p) :
    moment D (fun c => area A B a b {c}) (fun c => density G A B a b p {c}) =
      mass D (fun c => area A B a b {c}) * density G A B a b p D := by
  rw [mass_area,count_density G A B a b p hp]
  unfold moment
  simp_rw [count_density G A B a b p hp]
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast sum_edges G A B a b D

/-- A rounded irregular graph face forces an actual increase in capped energy
on its child pairs, measured in unnormalized vertex-pair area. -/
theorem graph_gain (S J : Finset (I × K)) (sub : J ⊆ S) (p e : ℝ) (hp : 0<p)
    (he : 0≤e) (es : e≤1) (upper : density G A B a b p S ≤ 2)
    (big : area A B a b S * e^2 ≤ area A B a b J)
    (gap : e ≤ |density G A B a b p J - density G A B a b p S|) :
    area A B a b S * (phi (density G A B a b p S) + e^4) ≤
      energy S (fun c => area A B a b {c}) (fun c => density G A B a b p {c}) := by
  have h := refinement_gain S J sub (fun c => area A B a b {c})
    (fun c => density G A B a b p {c}) (fun _ _ => Nat.cast_nonneg _)
    _ _ e upper he es (face_mean G A B a b S p hp) (face_mean G A B a b J p hp)
    (by simpa only [mass_area] using big) gap
  simpa only [mass_area] using h

#print axioms graph_gain
end SparseRamseyFaces

namespace SparseRamseyFaces
open Finset
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (A B : Finset V) (a : V → I) (b : V → K)
def select {T : Type*} [DecidableEq T] (U : Finset V) (label : V → T) (keep : Finset T) :=
  U.filter fun v => label v ∈ keep

theorem rect_product (P : Finset I) (Q : Finset K) :
    rect A B a b (P ×ˢ Q) = select A a P ×ˢ select B b Q := by
  ext z
  simp [rect,select,and_assoc,and_left_comm,and_comm]

theorem edges_product (P : Finset I) (Q : Finset K) :
    edges G A B a b (P ×ˢ Q) = G.interedges (select A a P) (select B b Q) := by
  ext z
  simp [edges,select,G.mem_interedges_iff,and_assoc,and_left_comm,and_comm]

theorem area_product (P : Finset I) (Q : Finset K) :
    area A B a b (P ×ˢ Q) = ((select A a P).card:ℝ) * (select B b Q).card := by
  simp [area,rect_product]

theorem density_product (p : ℝ) (P : Finset I) (Q : Finset K) :
    density G A B a b p (P ×ˢ Q) =
      (G.interedges (select A a P) (select B b Q)).card /
        (p * (select A a P).card * (select B b Q).card) := by
  simp only [density,edges_product,area_product,mul_assoc]

#print axioms density_product
end SparseRamseyFaces


namespace SparseRamseyStep
open Finset SparseRamseyFaces SparseRamseyEnergy SparseRamseyLocal
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq K] [Fintype I] [Fintype K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Upper (N : ℕ) (gam p : ℝ) (A B : Finset V) : Prop :=
  ∀ U ⊆ A, ∀ W ⊆ B, gam*N ≤ U.card → gam*N ≤ W.card →
    ((G.interedges U W).card:ℝ) ≤ 2*p*U.card*W.card

/-- A whole original irregular graph face gains energy when its witnesses
are simultaneously rounded in balanced child partitions. The ambient sparse
upper bound is only queried on cuts above its legal size threshold. -/
theorem irregular_face (A B X Y : Finset V) (a : V → I) (b : V → K)
    (P : Finset I) (Q : Finset K) (xA : X⊆A) (yB : Y⊆B)
    (xx : select A a P ⊆ X) (yy : select B b Q ⊆ Y)
    (k l N : ℕ) (gam p e : ℝ) (hp : 0<p) (ep : 0<e) (es : e≤1)
    (apos : 0 < ar A B) (bigX : e*A.card ≤ X.card) (bigY : e*B.card ≤ Y.card)
    (gap : e ≤ |den G p X Y-den G p A B|) (upper : Upper G N gam p A B)
    (left : (X\select A a P).card ≤ k) (right : (Y\select B b Q).card ≤ l)
    (kA : k≤A.card) (lB : l≤B.card) (kmin : gam*N ≤ k) (lmin : gam*N ≤ l)
    (ks : (k:ℝ) ≤ (e^3/16)*A.card) (ls : (l:ℝ) ≤ (e^3/16)*B.card) :
    ar A B*(phi (den G p A B)+(e/2)^4) ≤
       energy ((univ : Finset I) ×ˢ (univ : Finset K))
         (fun c => area A B a b {c}) (fun c => density G A B a b p {c}) := by
  have ka : (k:ℝ) ≤ A.card := by exact_mod_cast kA
  have lb : (l:ℝ) ≤ B.card := by exact_mod_cast lB
  have par : den G p A B ≤ 2 := by
    unfold den
    apply (div_le_iff₀ (mul_pos hp apos)).mpr
    have h := upper A (by rfl) B (by rfl) (kmin.trans ka) (lmin.trans lb)
    unfold ar
    linarith only [h]
  have budget : 4*((k:ℝ)*B.card + A.card*(l:ℝ)) ≤ e^3*ar A B := by
    have h1 := mul_le_mul_of_nonneg_right ks (Nat.cast_nonneg (α := ℝ) B.card)
    have h2 := mul_le_mul_of_nonneg_left ls (Nat.cast_nonneg (α := ℝ) A.card)
    have h3 : 0 ≤ e^3*(A.card:ℝ)*B.card := by positivity
    unfold ar
    linarith only [h1,h2,h3]
  obtain ⟨big,sep⟩ := rounded_gap G A B X Y _ _ xA yB xx yy k l left right kA lB
    p e hp ep es apos bigX bigY par gap budget
    (fun U hU eq => by simpa [eq] using upper U hU B (by rfl) (eq ▸ kmin) (lmin.trans lb))
    (fun W hW eq => by simpa [eq] using upper A (by rfl) W hW (kmin.trans ka) (eq ▸ lmin))
  let T := (univ : Finset I) ×ˢ (univ : Finset K)
  have allA : select A a univ = A := by simp [select]
  have allB : select B b univ = B := by simp [select]
  have aw (P : Finset I) (Q : Finset K) : area A B a b (P ×ˢ Q) = ar (select A a P) (select B b Q) := area_product ..
  have dw (P : Finset I) (Q : Finset K) : density G A B a b p (P ×ˢ Q) = den G p (select A a P) (select B b Q) := by
    rw [density_product]; simp only [den,ar,mul_assoc]
  have atot : area A B a b T = ar A B := by rw [show T = _ from rfl,aw,allA,allB]
  have dtot : density G A B a b p T = den G p A B := by rw [show T = _ from rfl,dw,allA,allB]
  have sub : P ×ˢ Q ⊆ T := by simp [T]
  have h := graph_gain G A B a b T (P ×ˢ Q) sub p (e/2) hp (by positivity) (by linarith)
    (dtot ▸ par)
    (by simpa only [atot,aw] using big)
    (by simpa only [dtot,dw] using sep)
  simpa only [atot,dtot] using h
#print axioms irregular_face
end SparseRamseyStep

namespace SparseRamseyPartition
open Finset SparseRamseyLocal SparseRamseyEnergy SparseRamseyFaces
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq K] [Fintype I] [Fintype K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def term (p : ℝ) (A B : Finset V) := ar A B * phi (den G p A B)
noncomputable def total {T : Type*} [Fintype T] (p : ℝ) (P : T → Finset V) :=
  ∑ i, ∑ j, term G p (P i) (P j)
def child (P : I → Finset V) (a : I → V → K) (u : I×K) := select (P u.1) (a u.1) {u.2}

theorem rectangle_energy (p : ℝ) (A B : Finset V) (a b : V → K) :
    energy ((univ : Finset K) ×ˢ (univ : Finset K)) (fun c => area A B a b {c})
      (fun c => density G A B a b p {c}) =
      ∑ i, ∑ j, term G p (select A a {i}) (select B b {j}) := by
  unfold energy
  rw [sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have eqv : ({(i,j)} : Finset (K×K)) = ({i} : Finset K) ×ˢ {j} := by simp
  simp only
  rw [eqv,area_product,density_product]
  simp only [term,ar,den,mul_assoc]

theorem refine_monotone (p : ℝ) (hp : 0<p) (A B : Finset V) (a b : V → K) :
    term G p A B ≤ ∑ i, ∑ j, term G p (select A a {i}) (select B b {j}) := by
  let D := (univ : Finset K) ×ˢ (univ : Finset K)
  rw [← rectangle_energy]
  have h := jensen D (fun c => area A B a b {c}) (fun c => density G A B a b p {c})
    (fun _ _ => Nat.cast_nonneg _) _ (face_mean G A B a b D p hp)
  rw [mass_area] at h
  simpa only [D,area_product,density_product,select,Finset.mem_univ,Finset.filter_true,
    term,ar,den,mul_assoc] using h

theorem total_refined (p : ℝ) (P : I → Finset V) (a : I → V → K) :
    total G p (child P a) = ∑ i, ∑ j, ∑ c, ∑ d, term G p (child P a (i,c)) (child P a (j,d)) := by
  simp only [total,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem total_gain (p g : ℝ) (hp : 0<p) (P : I → Finset V) (a : I → V → K)
    (bad : Finset (I×I))
    (step : ∀ z ∈ bad, term G p (P z.1) (P z.2) + ar (P z.1) (P z.2)*g ≤
      ∑ c, ∑ d, term G p (child P a (z.1,c)) (child P a (z.2,d))) :
    total G p P + (∑ z ∈ bad, ar (P z.1) (P z.2))*g ≤ total G p (child P a) := by
  let old (z : I×I) := term G p (P z.1) (P z.2)
  let new (z : I×I) := ∑ c, ∑ d, term G p (child P a (z.1,c)) (child P a (z.2,d))
  let area' (z : I×I) := ar (P z.1) (P z.2)
  have base (z : I×I) : old z ≤ new z := refine_monotone G p hp (P z.1) (P z.2) (a z.1) (a z.2)
  have point (z : I×I) : old z+(if z∈bad then area' z*g else 0) ≤ new z := by
    by_cases hz : z∈bad
    · simpa only [if_pos hz] using step z hz
    · simpa [hz] using base z
  have h := sum_le_sum (s := (univ : Finset (I×I))) (fun z _ => point z)
  rw [sum_add_distrib,← sum_filter] at h
  have filt : (univ : Finset (I×I)).filter (fun z => z∈bad) = bad := by ext; simp
  rw [filt,← sum_mul] at h
  rw [total_refined]
  simpa only [Fintype.sum_prod_type,old,new,area',total] using h

#print axioms total_gain
end SparseRamseyPartition


namespace SparseRamseyGlobal
open Finset
variable {V : Type*} [DecidableEq V]

/-- Each ordered pair of distinct vertices is separated, in the specified
direction, by exactly the same number of cuts of a fixed size. -/
theorem multiplicity (U : Finset V) (x y : V) (hx : x∈U) (hy : y∈U)
    (dist : x≠y) (m : ℕ) (hm : 0 < m) :
    ((U.powersetCard m).filter (fun A => x ∈ A ∧ y ∉ A)).card =
      (U.card-2).choose (m-1) := by
  have eqv : (U.powersetCard m).filter (fun A => x∈A ∧ y∉A) =
      ((U.erase y).powersetCard m).filter ({x} ⊆ ·) := by
    ext A
    simp only [mem_filter,mem_powersetCard,singleton_subset_iff]
    constructor
    · rintro ⟨⟨AU,Am⟩,xA,yA⟩
      exact ⟨⟨fun v hv => mem_erase.mpr ⟨fun eq => yA (eq ▸ hv),AU hv⟩,Am⟩,xA⟩
    · rintro ⟨⟨AU,Am⟩,xA⟩
      exact ⟨⟨AU.trans (erase_subset ..),Am⟩,xA,fun hyA => (notMem_erase y U) (AU hyA)⟩
  rw [eqv,card_filter_powersetCard_subset]
  · simp [card_erase_of_mem hy,Nat.sub_sub]
  · exact singleton_subset_iff.mpr (mem_erase.mpr ⟨dist,hx⟩)
  · rw [card_singleton]; omega

theorem count_cuts (U : Finset V) (D : Finset (V×V)) (m : ℕ) (hm : 0 < m)
    (inside : ∀ z∈D, z.1∈U ∧ z.2∈U ∧ z.1≠z.2) :
    ∑ A ∈ U.powersetCard m, (D.filter (fun z => z.1∈A ∧ z.2∉A)).card =
      D.card * (U.card-2).choose (m-1) := by
  classical
  have swap : ∑ A ∈ U.powersetCard m, (D.filter (fun z => z.1∈A ∧ z.2∉A)).card =
      ∑ z ∈ D, ((U.powersetCard m).filter (fun A => z.1∈A ∧ z.2∉A)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [swap]
  apply sum_const_nat
  intro z hz
  obtain ⟨hx,hy,dist⟩ := inside z hz
  exact multiplicity U z.1 z.2 hx hy dist m hm

/-- A uniform upper bound across all cuts of one size implies the same
global density bound for every loop-free set of ordered edges. -/
theorem global_upper (U : Finset V) (E : Finset (V×V)) (m : ℕ) (hm : 0 < m)
    (mU : m < U.card) (inside : ∀ z∈E, z.1∈U ∧ z.2∈U ∧ z.1≠z.2) (p : ℝ)
    (upper : ∀ A ∈ U.powersetCard m,
      ((E.filter (fun z => z.1∈A ∧ z.2∉A)).card:ℝ) ≤ p*A.card*(U\A).card) :
    (E.card:ℝ) ≤ p*((U.offDiag).card:ℝ) := by
  classical
  have fo (A : Finset V) (hA : A⊆U) :
      U.offDiag.filter (fun z => z.1∈A ∧ z.2∉A) = A ×ˢ (U\A) := by
    ext z
    simp only [mem_filter,mem_offDiag,mem_product,mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hx,hy,hn⟩
      exact ⟨⟨hA hx,hy,fun eq => hn (eq ▸ hx)⟩,hx,hn⟩
  let d := (U.card-2).choose (m-1)
  have pos : (0:ℝ) < d := by exact_mod_cast Nat.choose_pos (show m-1 ≤ U.card-2 by omega)
  apply (le_of_mul_le_mul_right · pos)
  rw [mul_assoc]
  have ce := count_cuts U E m hm inside
  have co := count_cuts U U.offDiag m hm (fun _ hz => mem_offDiag.mp hz)
  have ce' : ∑ A ∈ U.powersetCard m, ((E.filter (fun z => z.1∈A ∧ z.2∉A)).card:ℝ) = E.card*d := by exact_mod_cast ce
  have co' : ∑ A ∈ U.powersetCard m, ((U.offDiag.filter (fun z => z.1∈A ∧ z.2∉A)).card:ℝ) = U.offDiag.card*d := by exact_mod_cast co
  rw [← ce',← co',mul_sum]
  apply sum_le_sum
  intro A hA
  rw [fo A (mem_powersetCard.mp hA).1,card_product,Nat.cast_mul,← mul_assoc]
  exact upper A hA
#print axioms global_upper
end SparseRamseyGlobal

namespace SparseRamseyPartition
open Finset SparseRamseyLocal SparseRamseyEnergy SparseRamseyFaces
variable {V I K : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq K] [Fintype I] [Fintype K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem labels_refine (U : Finset V) (lab : V → I) (a : I → V → K) (z : I×K) :
    child (fun i => select U lab {i}) a z =
      select U (fun v => (lab v,a (lab v) v)) {z} := by
  ext v
  simp only [child,select,mem_filter,mem_singleton,Prod.ext_iff]
  constructor
  · rintro ⟨⟨hv,h1⟩,h2⟩
    exact ⟨hv,h1,h1 ▸ h2⟩
  · rintro ⟨hv,h1,h2⟩
    exact ⟨⟨hv,h1⟩,h1 ▸ h2⟩

theorem energy_edge_bound (U : Finset V) (lab : V → I) (p : ℝ) (hp : 0<p) :
    total G p (fun i => select U lab {i}) ≤ 6*((G.interedges U U).card:ℝ)/p := by
  let D := (univ : Finset I) ×ˢ (univ : Finset I)
  change (∑ i, ∑ j, term G p (select U lab {i}) (select U lab {j})) ≤ _
  rw [← rectangle_energy]
  have one (c : I×I) : area U U lab lab {c} * phi (density G U U lab lab p {c}) ≤
      6*(area U U lab lab {c} * density G U U lab lab p {c}) := by
    have dpos : 0 ≤ density G U U lab lab p {c} := by unfold density area; positivity
    have h := mul_le_mul_of_nonneg_left (bounds dpos).2 (show 0≤area U U lab lab {c} from Nat.cast_nonneg _)
    linarith only [h]
  have h := sum_le_sum (s := D) (fun c _ => one c)
  rw [← mul_sum] at h
  change energy D _ _ ≤ 6*moment D _ _ at h
  rw [face_mean G U U lab lab D p hp,mass_area,count_density G U U lab lab p hp] at h
  simpa [D,edges,mul_div_assoc] using h

/-- The absolute cap holds for every partition, however tiny its parts.
It uses only the upper-density test on balanced complementary cuts. -/
theorem cap (U : Finset V) (lab : V → I) (p : ℝ) (hp : 0<p) (m : ℕ) (hm : 0 < m)
    (mU : m < U.card) (upper : ∀ A ∈ U.powersetCard m,
      ((G.interedges A (U\A)).card:ℝ) ≤ 2*p*A.card*(U\A).card) :
    total G p (fun i => select U lab {i}) ≤ 12*(U.card:ℝ)^2 := by
  have eqv (A : Finset V) (hA : A⊆U) :
      (G.interedges U U).filter (fun z => z.1∈A ∧ z.2∉A) = G.interedges A (U\A) := by
    ext z
    simp only [mem_filter,G.mem_interedges_iff,mem_sdiff]
    aesop
  have ed := SparseRamseyGlobal.global_upper U (G.interedges U U) m hm mU
    (fun z hz => by obtain ⟨hx,hy,adj⟩ := G.mem_interedges_iff.mp hz; exact ⟨hx,hy,adj.ne⟩)
    (2*p) (fun A hA => by rw [eqv A (mem_powersetCard.mp hA).1]; exact upper A hA)
  have countN : U.offDiag.card ≤ U.card * U.card := by rw [offDiag_card]; omega
  have count : (U.offDiag.card:ℝ) ≤ (U.card:ℝ)^2 := by rw [sq]; exact_mod_cast countN
  apply (energy_edge_bound G U lab p hp).trans
  apply (div_le_iff₀ hp).mpr
  linarith only [ed,mul_le_mul_of_nonneg_left count (show 0≤2*p by positivity)]
#print axioms cap
end SparseRamseyPartition

namespace SparseRamseyRounding
open Finset
/-- A nonconstant Boolean membership value must switch at an adjacent index. -/
theorem has_seam (f : ℕ → Bool) {a b : ℕ} (ab : a ≤ b) (diff : f a≠f b) :
    ∃ j, a ≤ j ∧ j<b ∧ f j≠f (j+1) := by
  induction b with
  | zero =>
    have ha : a=0 := by omega
    exact False.elim (diff (congrArg f ha))
  | succ b ih =>
    by_cases eqv : a=b+1
    · exact False.elim (diff (by rw [eqv]))
    by_cases h : f b=f (b+1)
    · obtain ⟨j,lo,hi,e⟩ := ih (by omega) (by simpa [h] using diff)
      exact ⟨j,lo,by omega,e⟩
    · exact ⟨b,by omega,by omega,h⟩

/-- In an atom-ordered row, every fine cell mixing the two sides of any
coarse-atom union contains an internal atom seam, and distinct such fine
cells can be charged to distinct lower atom labels. -/
theorem rounded_row (N : ℕ) (cell atom : ℕ → ℕ) (cmono : Monotone cell)
    (amono : Monotone atom) (choose : ℕ → Bool) (mixed : Finset ℕ)
    (hmix : ∀ i∈mixed, ∃ a b, a<N ∧ b<N ∧ cell a=i ∧ cell b=i ∧ choose (atom a)≠choose (atom b))
    (w : ℕ) (cap : ∀ i∈mixed, ((range N).filter fun v => cell v=i).card ≤ w) :
    ((range N).filter (fun v => cell v∈mixed)).card ≤ ((range N).image atom).card*w := by
  classical
  have step (i : ℕ) (hi : i∈mixed) : ∃ j<N, cell j=i ∧ cell (j+1)=i ∧ atom j<atom (j+1) := by
    obtain ⟨a,b,an,bn,ca,cb,neq⟩ := hmix i hi
    have ordered (a b : ℕ) (h : a ≤ b) (bn : b<N) (ca : cell a=i) (cb : cell b=i)
        (neq : choose (atom a)≠choose (atom b)) :
        ∃ j<N, cell j=i ∧ cell (j+1)=i ∧ atom j<atom (j+1) := by
      obtain ⟨j,lo,up,no⟩ := has_seam (fun x => choose (atom x)) h neq
      have nc : atom j ≠ atom (j+1) := fun e => no (congrArg choose e)
      exact ⟨j,by omega,by have := cmono lo; have := cmono up.le; omega,
        by have := cmono (show a ≤ j+1 by omega); have := cmono (show j+1 ≤ b from up); omega,
        lt_of_le_of_ne (amono (Nat.le_succ j)) nc⟩
    rcases le_total a b with h|h
    · exact ordered a b h bn ca cb neq
    · exact ordered b a h an cb ca neq.symm
  let seam := fun i => if hi : i∈mixed then Classical.choose (step i hi) else 0
  have hs (i) (hi : i∈mixed) : seam i<N ∧ cell (seam i)=i ∧ cell (seam i+1)=i ∧ atom (seam i)<atom (seam i+1) := by
    simpa only [seam,dif_pos hi] using Classical.choose_spec (step i hi)
  apply spill_bound _ _ _ _ (fun i => atom (seam i)) _ _ w cap
  · intro i hi j hj eqv
    change atom (seam i)=atom (seam j) at eqv
    obtain ⟨_,ci,_,ai⟩ := hs i hi
    obtain ⟨_,cj,_,aj⟩ := hs j hj
    rcases lt_trichotomy (seam i) (seam j) with h|h|h
    · have := amono (show seam i+1 ≤ seam j from h); omega
    · rw [← ci,← cj,h]
    · have := amono (show seam j+1 ≤ seam i from h); omega
  · intro i hi
    exact mem_image.mpr ⟨seam i,mem_range.mpr (hs i hi).1,rfl⟩
#print axioms rounded_row
end SparseRamseyRounding
namespace SparseRamseyBalanced
open Finset
def cut (n k i : ℕ) := i*(n/k)+min i (n%k)
def cell (n k a : ℕ) := ((range k).filter (fun i => cut n k (i+1) ≤ a)).card

theorem cut_mono (n k : ℕ) : Monotone (cut n k) := fun _ _ h =>
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (min_le_min_right _ h)

theorem endpoint (n k : ℕ) (hk : 0<k) : cut n k k=n := by
  simp only [cut,min_eq_right (Nat.mod_lt n hk).le]
  exact Nat.div_add_mod n k

theorem width (n k i : ℕ) : cut n k (i+1)-cut n k i =
    n/k + if i<n%k then 1 else 0 := by
  unfold cut
  rw [Nat.succ_mul]
  by_cases hi : i < n%k
  · rw [if_pos hi,min_eq_left (show i+1 ≤ n%k from hi),min_eq_left hi.le]
    apply Nat.sub_eq_of_eq_add
    omega
  · rw [if_neg hi,min_eq_right (by omega),min_eq_right (by omega)]
    apply Nat.sub_eq_of_eq_add
    omega

theorem cell_mono (n k : ℕ) : Monotone (cell n k) := by
  intro a b ab
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, ((mem_filter.mp hi).2 : cut n k (i+1) ≤ a).trans ab⟩

theorem in_segment (n k i a : ℕ) (hi : i<k) (lo : cut n k i ≤ a)
    (up : a<cut n k (i+1)) : cell n k a=i := by
  have e : (range k).filter (fun j => cut n k (j+1) ≤ a) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,h⟩
      by_contra! fail
      exact (not_lt_of_ge ((cut_mono n k (show i+1 ≤ j+1 by omega)).trans h)) up
    · intro h
      exact ⟨lt_trans h hi,(cut_mono n k (show j+1 ≤ i from h)).trans lo⟩
  simp [cell,e]

theorem cover (n k i a : ℕ) (h : a<cut n k i) :
    ∃ j < i, cut n k j ≤ a ∧ a<cut n k (j+1) := by
  induction i with
  | zero => simp [cut] at h
  | succ i ih =>
    by_cases sub : a<cut n k i
    · obtain ⟨j,hj,lo,up⟩ := ih sub
      exact ⟨j,by omega,lo,up⟩
    · exact ⟨i,by omega,by omega,h⟩

theorem fiber (n k i : ℕ) (hk : 0<k) (hi : i<k) :
    (range n).filter (fun a => cell n k a=i) = Ico (cut n k i) (cut n k (i+1)) := by
  ext a
  simp only [mem_filter,mem_range,mem_Ico]
  constructor
  · rintro ⟨hn,eqv⟩
    obtain ⟨j,hj,lo,up⟩ := cover n k k a (by rwa [endpoint n k hk])
    obtain rfl : j=i := (in_segment n k j a hj lo up).symm.trans eqv
    exact ⟨lo,up⟩
  · rintro ⟨lo,up⟩
    have m := cut_mono n k (show i+1 ≤ k from hi)
    rw [endpoint n k hk] at m
    exact ⟨up.trans_le m,in_segment n k i a hi lo up⟩

theorem fiber_card (n k i : ℕ) (hk : 0<k) (hi : i<k) :
    ((range n).filter fun a => cell n k a=i).card = n/k+(if i<n%k then 1 else 0) := by
  rw [fiber n k i hk hi,Nat.card_Ico,width]

theorem cell_lt {n k a : ℕ} (hk : 0<k) (ha : a<n) : cell n k a<k := by
  obtain ⟨j,hj,lo,up⟩ := cover n k k a (by rwa [endpoint n k hk])
  rwa [in_segment n k j a hj lo up]

/-- Select all full cells inside a witness; every lost index lies in a mixed
cell. Sorting by atoms makes the estimate simultaneous for every atom union. -/
theorem round_witness {n k : ℕ} (hk : 0<k) (atom : ℕ → ℕ) (amono : Monotone atom)
    (choose : ℕ → Bool) :
    ∃ J ⊆ range k,
      (∀ a<n, cell n k a∈J → choose (atom a)=true) ∧
      ((range n).filter (fun a => choose (atom a)=true ∧ cell n k a∉J)).card
        ≤ ((range n).image atom).card*(n/k+1) := by
  classical
  let good := (range k).filter fun i => ∀ a<n, cell n k a=i → choose (atom a)=true
  let mixed := (range k).filter fun i => ∃ a b, a<n ∧ b<n ∧ cell n k a=i ∧ cell n k b=i ∧ choose (atom a)≠choose (atom b)
  refine ⟨good,filter_subset ..,fun a ha hi => (mem_filter.mp hi).2 a ha rfl,?_⟩
  have sub : (range n).filter (fun a => choose (atom a)=true ∧ cell n k a∉good) ⊆
      (range n).filter (fun a => cell n k a∈mixed) := by
    intro a ha
    obtain ⟨ha,yes,no⟩ := mem_filter.mp ha
    have hk' := mem_range.mpr (cell_lt hk (mem_range.mp ha))
    have neg : ¬ ∀ b<n, cell n k b=cell n k a → choose (atom b)=true := fun h => no (mem_filter.mpr ⟨hk',h⟩)
    push Not at neg
    obtain ⟨b,bn,cb,notyes⟩ := neg
    refine mem_filter.mpr ⟨ha,mem_filter.mpr ⟨hk',a,b,mem_range.mp ha,bn,rfl,cb,?_⟩⟩
    rw [yes]
    exact Ne.symm notyes
  apply (card_le_card sub).trans
  apply SparseRamseyRounding.rounded_row n _ _ (cell_mono ..) amono choose mixed
  · exact fun i hi => (mem_filter.mp hi).2
  · intro i hi
    rw [fiber_card n k i hk (mem_range.mp (mem_filter.mp hi).1)]
    split <;> omega
#print axioms fiber_card
#print axioms round_witness
end SparseRamseyBalanced

namespace SparseRamseyBalanced
open Finset
/-- A single ordering of a finite parent serves every coordinate of a witness
signature. All coordinates use exactly the same equitable child partition. -/
theorem simultaneous {V : Type*} [Fintype V] {t k : ℕ}
    (nonempty : 0 < Fintype.card V) (hk : 0<k) (W : V → Fin t → Bool) :
    ∃ order : Fin (Fintype.card V) ≃ V, ∀ j : Fin t, ∃ J ⊆ range k,
      (∀ i : Fin (Fintype.card V), cell (Fintype.card V) k i.val ∈ J → W (order i) j = true) ∧
      ((univ : Finset (Fin (Fintype.card V))).filter (fun i =>
        W (order i) j = true ∧ cell (Fintype.card V) k i.val ∉ J)).card
          ≤ 2^t*(Fintype.card V/k+1) := by
  classical
  let n := Fintype.card V
  let base := (Fintype.equivFin V).symm
  let code := Fintype.equivFin (Fin t → Bool)
  let key : Fin n → ℕ := fun i => (code (W (base i))).val
  let order := (Tuple.sort key).trans base
  let clip (u : ℕ) : Fin n := ⟨min u (n-1),lt_of_le_of_lt (min_le_right ..) (by dsimp [n]; omega)⟩
  have clip_id (i : Fin n) : clip i.val = i := by
    apply Fin.ext
    exact min_eq_left (Nat.le_sub_one_of_lt i.isLt)
  let atom (u : ℕ) := key (Tuple.sort key (clip u))
  have sorted : Monotone atom := by
    intro u v huv
    exact (Tuple.monotone_sort key) (show clip u ≤ clip v from min_le_min_right _ huv)
  have codebound : ((range n).image atom).card ≤ 2^t := by
    have sub : (range n).image atom ⊆ range (Fintype.card (Fin t → Bool)) := by
      intro q hq
      obtain ⟨u,_,rfl⟩ := mem_image.mp hq
      exact mem_range.mpr (code (W (order (clip u)))).isLt
    simpa using card_le_card sub
  refine ⟨order,fun j => ?_⟩
  let choose (q : ℕ) := if h : q < Fintype.card (Fin t → Bool) then code.symm ⟨q,h⟩ j else false
  have val_eq (i : Fin n) : choose (atom i.val) = W (order i) j := by
    simp only [atom,clip_id,key,choose]
    rw [dif_pos (code (W (base (Tuple.sort key i)))).isLt]
    exact congrFun (code.symm_apply_apply _) j
  obtain ⟨J,sub,full,loss⟩ := round_witness hk atom sorted choose (n := n)
  refine ⟨J,sub,fun i hi => (val_eq i).symm.trans (full i i.isLt hi),?_⟩
  let good : Fin n → Prop := fun i => W (order i) j = true ∧ cell n k i.val ∉ J
  have incl : ((univ : Finset (Fin n)).filter good).image Fin.val ⊆
      (range n).filter (fun u => choose (atom u)=true ∧ cell n k u∉J) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨yes,absent⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(val_eq i).trans yes,absent⟩
  have L := card_le_card incl
  rw [Finset.card_image_of_injective _ Fin.val_injective] at L
  exact L.trans (loss.trans (Nat.mul_le_mul_right _ codebound))
#print axioms simultaneous
end SparseRamseyBalanced

namespace SparseRamseyBalanced
open Finset
variable {V : Type*} [DecidableEq V]

/-- Realize all rounded witnesses as actual subsets of a finite graph parent.
The outside-parent values of the child label are irrelevant. -/
theorem split_row (A : Finset V) (apos : 0<A.card) {k t : ℕ} (hk : 0<k)
    (W : Fin t → Finset V) (inside : ∀ j, W j ⊆ A) :
    ∃ lab : V → Fin k,
      (∀ c : Fin k, (A.filter (fun v => lab v=c)).card =
        A.card/k+(if c.val < A.card%k then 1 else 0)) ∧
      (∀ j, ∃ J : Finset (Fin k), A.filter (fun v => lab v∈J) ⊆ W j ∧
        (W j \ (A.filter (fun v => lab v∈J))).card ≤ 2^t*(A.card/k+1)) := by
  classical
  let n := Fintype.card A
  have npos : 0 < n := by simpa [n] using apos
  let sig (v : A) (j : Fin t) := decide (v.val∈W j)
  obtain ⟨order,h⟩ := simultaneous npos hk sig
  let lab (v : V) : Fin k := if hv : v∈A then
    ⟨cell n k (order.symm ⟨v,hv⟩).val,cell_lt hk (order.symm ⟨v,hv⟩).isLt⟩ else ⟨0,hk⟩
  have lab_eq (i : Fin n) : (lab (order i).val).val = cell n k i.val := by
    simp [lab,(order i).property]
  have transport (T : Finset V) (sub : T⊆A) :
      T.card = ((univ : Finset (Fin n)).filter (fun i => (order i).val ∈ T)).card := by
    apply card_bij (fun v hv => order.symm ⟨v,sub hv⟩)
    · intro v hv; simpa using hv
    · intro v hv w hw eq
      exact congrArg Subtype.val (order.symm.injective eq)
    · intro i hi
      have hi' : (order i).val∈T := (mem_filter.mp hi).2
      exact ⟨(order i).val,hi',order.symm_apply_apply _⟩
  refine ⟨lab,?_,?_⟩
  · intro c
    rw [transport _ (filter_subset ..)]
    have eqv : ((univ : Finset (Fin n)).filter (fun i => (order i).val ∈ A.filter (fun v => lab v=c))).card =
        ((range n).filter (fun i => cell n k i=c.val)).card := by
      apply card_bij (fun i _ => i.val)
      · intro i hi
        have hc := (mem_filter.mp (mem_filter.mp hi).2).2
        exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(lab_eq i).symm.trans (congrArg Fin.val hc)⟩
      · exact fun i _ j _ eq => Fin.ext eq
      · intro j hj
        let i : Fin n := ⟨j,mem_range.mp (mem_filter.mp hj).1⟩
        have hc : lab (order i).val=c := Fin.ext ((lab_eq i).trans (mem_filter.mp hj).2)
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨(order i).property,hc⟩⟩,rfl⟩
    rw [eqv,fiber_card n k c.val hk c.isLt]
    simp [n]
  · intro j
    obtain ⟨J,_sub,full,loss⟩ := h j
    let L := (univ : Finset (Fin k)).filter (fun c => c.val ∈ J)
    have mem (i : Fin n) : lab (order i).val ∈ L ↔ cell n k i.val∈J := by simp [L,lab_eq]
    refine ⟨L,?_,?_⟩
    · intro v hv
      obtain ⟨vA,vl⟩ := mem_filter.mp hv
      let i := order.symm ⟨v,vA⟩
      have iv : (order i).val=v := congrArg Subtype.val (order.apply_symm_apply _)
      have keep := full i ((mem i).mp (iv ▸ vl))
      simpa [sig,iv] using keep
    · let T := W j \ A.filter (fun v => lab v∈L)
      have sub : T⊆A := sdiff_subset.trans (inside j)
      change T.card ≤ _
      rw [transport _ sub]
      have eqv : ((univ : Finset (Fin n)).filter (fun i => (order i).val∈T)) =
          univ.filter (fun i : Fin n => sig (order i) j=true ∧ cell n k i.val∉J) := by
        ext i
        simp [T,sig,(order i).property,mem]
      rw [eqv]
      simpa [n] using loss
#print axioms split_row
end SparseRamseyBalanced

namespace SparseRamseyBalanced
open Finset
variable {V I : Type*} [DecidableEq V] [Fintype I]
/-- Index the entire witness array by parent classes. Each row is partitioned
once, irrespective of which neighbors are irregular. -/
theorem mesh (P : I → Finset V) (W : I → I → Finset V) {k : ℕ} (hk : 0<k)
    (pos : ∀ i, 0 < (P i).card) (inside : ∀ i j, W i j ⊆ P i) :
    ∃ lab : I → V → Fin k, ∃ retain : I → I → Finset (Fin k),
      (∀ i (c : Fin k), ((P i).filter (fun v => lab i v=c)).card =
        (P i).card/k+(if c.val < (P i).card%k then 1 else 0)) ∧
      (∀ i j, (P i).filter (fun v => lab i v∈retain i j) ⊆ W i j ∧
        (W i j \ ((P i).filter (fun v => lab i v∈retain i j))).card ≤
          2^(Fintype.card I)*((P i).card/k+1)) := by
  classical
  let idx := Fintype.equivFin I
  have row (i : I) := split_row (P i) (pos i) hk
    (fun c => W i (idx.symm c)) (fun c => inside i (idx.symm c))
  choose lab hw hJ using row
  choose J hkeep using hJ
  exact ⟨lab,fun i j => J i (idx j),hw,fun i j => by simpa using hkeep i (idx j)⟩
#print axioms mesh
end SparseRamseyBalanced

namespace SparseRamseyScales
open Finset
noncomputable def children (e : ℝ) (t : ℕ) := max 1 ⌈32*(2:ℝ)^t/e^3⌉₊
noncomputable def size (e : ℝ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | j+1 => size e t j * children e (size e t j)

theorem children_pos (e : ℝ) (t : ℕ) : 0 < children e t := by unfold children; omega

theorem children_large (e : ℝ) (ep : 0<e) (t : ℕ) :
    32*(2:ℝ)^t ≤ e^3 * children e t := by
  have h := Nat.le_ceil (32*(2:ℝ)^t/e^3)
  have g : ⌈32*(2:ℝ)^t/e^3⌉₊ ≤ children e t := le_max_right ..
  have gr : (⌈32*(2:ℝ)^t/e^3⌉₊ : ℝ) ≤ children e t := by exact_mod_cast g
  simpa only [mul_comm] using (div_le_iff₀ (by positivity)).mp (h.trans gr)

theorem size_mono (e : ℝ) (t : ℕ) : Monotone (size e t) := by
  apply monotone_nat_of_le_succ
  intro j
  exact Nat.le_mul_of_pos_right _ (children_pos ..)

/-- All rounds use the same ambient upper-uniformity threshold. Choosing
the final number of parts T in advance ensures 2 gamma t k ≤ 1 everywhere. -/
theorem thresholds (e : ℝ) (t L j : ℕ) (tpos : 0<t) (step : j<L) :
    let T := size e t L
    let s := size e t j
    let k := children e s
    0 < (1:ℝ)/(2*T) ∧ (1/(2*(T:ℝ)))*(2*s*k) ≤ 1 ∧ s*k ≤ T := by
  dsimp only
  have more := size_mono e t (show j+1≤L from step)
  have pos := size_mono e t (Nat.zero_le L)
  change t ≤ size e t L at pos
  have TP : (0:ℝ)<size e t L := by exact_mod_cast (tpos.trans_le pos)
  change size e t j * children e (size e t j) ≤ size e t L at more
  have more' : (size e t j:ℝ)*children e (size e t j) ≤ size e t L := by exact_mod_cast more
  refine ⟨by positivity,?_,more⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [more']

/-- The smallest equitable parent is at least three quarters of average
once N is at least four times the number of parent classes. -/
theorem parent_size {I : Type*} [Fintype I] (w : I → ℕ) (N : ℕ)
    (cover : ∑ j, w j = N) (equitable : ∀ i j, w i ≤ w j+1)
    (room : 4*Fintype.card I ≤ N) (i : I) :
    3*N ≤ 4*Fintype.card I*w i := by
  have h := sum_le_sum (s := (univ : Finset I)) (fun j _ => equitable j i)
  simp only [sum_const,card_univ,nsmul_eq_mul,cover,Nat.mul_add,Nat.mul_one] at h
  change N ≤ Fintype.card I*w i+Fintype.card I at h
  rw [Nat.mul_assoc]
  omega
#print axioms thresholds
#print axioms parent_size
end SparseRamseyScales


namespace SparseRamseyPadding

/-- A single padding size handles both the rounded witness loss and the
minimum cut size in upper uniformity. Here n is the parent size, N the
ambient size, k the children per parent and H the number of signatures. -/
theorem scale (H n N k t : ℕ) (Hpos : 0 < H) (kp : 0 < k) (kn : k≤n)
    (eps gam : ℝ) (ep : 0<eps) (small : eps≤1) (tp : 0 < t)
    (large : 32*(H:ℝ) ≤ eps^3*k) (parent : (N:ℝ) ≤ 2*t*n)
    (tiny : gam*(2*t*k) ≤ 1) (g0 : 0 ≤ gam) :
    let pad := H*(n/k+1)
    gam*N ≤ pad ∧ (pad:ℝ) ≤ (eps^3/16)*n ∧ pad ≤ n := by
  dsimp only
  have divlo : n < (n/k+1)*k := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n kp
  have divhi := Nat.div_mul_le_self n k
  have posk : (0:ℝ) < k := by exact_mod_cast kp
  have posH : (1:ℝ) ≤ H := by exact_mod_cast Hpos
  have lo : (n:ℝ) ≤ ((n/k:ℕ)+1:ℝ)*k := by exact_mod_cast divlo.le
  have hi : ((n/k:ℕ)+1:ℝ)*k ≤ 2*n := by
    have : ((n/k:ℕ):ℝ)*k ≤ n := by exact_mod_cast divhi
    have : (k:ℝ) ≤ n := by exact_mod_cast kn
    linarith
  push_cast
  have cap : (H:ℝ)*((n/k:ℕ)+1:ℝ) ≤ eps^3/16*n := by
    apply le_of_mul_le_mul_right _ posk
    nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤(H:ℝ) by positivity),
      mul_le_mul_of_nonneg_right large (show 0≤(n:ℝ) by positivity)]
  have g := calc
    gam*N ≤ gam*(2*t*n) := mul_le_mul_of_nonneg_left parent g0
    _ ≤ gam*(2*t*(((n/k:ℕ)+1:ℝ)*k)) := by gcongr
    _ = (gam*(2*t*k))*((n/k:ℕ)+1:ℝ) := by ring
    _ ≤ 1*((n/k:ℕ)+1:ℝ) := by gcongr
    _ ≤ H*((n/k:ℕ)+1:ℝ) := by gcongr
  refine ⟨g,cap,?_⟩
  have ele : eps^3 ≤ 1 := by simpa using pow_le_pow_left₀ ep.le small 3
  have h := cap.trans (show eps^3/16*n ≤ 1*(n:ℝ) by gcongr; linarith)
  exact_mod_cast (by simpa using h : (H:ℝ)*((n/k:ℕ)+1:ℝ) ≤ n)
#print axioms scale
end SparseRamseyPadding


namespace SparseRamseyTotals
open Finset

/-- The number of bad ordered pairs controls their vertex-pair mass when
parts have at least three quarters of the average order. -/
theorem bad_mass {I : Type*} (B : Finset (I×I)) (w : I → ℝ) (e t N : ℝ)
    (ep : 0≤e) (two : 2≤t) (np : 0≤N) (minsize : ∀ i, 3*N ≤ 4*t*w i)
    (count : e*t*(t-1) ≤ B.card) :
    e*N^2/4 ≤ ∑ z∈B, w z.1*w z.2 := by
  have tp : 0<t := by linarith
  have lo : ∀ i, 3*N/(4*t) ≤ w i := fun i => (div_le_iff₀ (by positivity)).mpr (by linarith only [minsize i])
  have av : 0 ≤ 3*N/(4*t) := by positivity
  have each : (B.card:ℝ)*(3*N/(4*t))^2 ≤ ∑ z∈B, w z.1*w z.2 := by
    calc
      _ = ∑ _z∈B, (3*N/(4*t))^2 := by simp
      _ ≤ _ := sum_le_sum fun z _ => by rw [sq]; exact mul_le_mul (lo _) (lo _) av (av.trans (lo _))
  apply le_trans _ each
  apply le_trans _ (mul_le_mul_of_nonneg_right count (sq_nonneg _))
  field_simp
  have h := mul_nonneg (show 0 ≤ e*N^2*t by positivity) (show 0 ≤ t-2 by linarith)
  nlinarith [show 0 ≤ e*N^2*t^2 by positivity]

/-- Nested equitable refinements remain equitable even when parent sizes
straddle a multiple of k. -/
def width (n k c : ℕ) := n/k + if c < n%k then 1 else 0

theorem width_comp (n m k c j : ℕ) (near : n ≤ m+1) (kp : 0<k) :
    width n k c ≤ width m k j+1 := by
  have divhi := Nat.div_mul_le_self n k
  have divlo := Nat.lt_mul_div_succ m kp
  have hmod := Nat.mod_add_div n k
  by_contra! fail
  have h : (m/k+1)*k ≤ (n/k)*k := by
    apply Nat.mul_le_mul_right
    unfold width at fail
    split_ifs at fail <;> omega
  have hn : n/k*k < n ∨ m/k+1 < n/k := by
    unfold width at fail
    by_cases pos : c < n%k
    · left; rw [Nat.mul_comm] at hmod; omega
    · right; rw [if_neg pos] at fail; split_ifs at fail <;> omega
  rw [Nat.mul_comm k] at divlo
  rcases hn with small | more
  · omega
  · have hh := Nat.mul_lt_mul_of_pos_right more kp
    omega
#print axioms bad_mass
#print axioms width_comp
end SparseRamseyTotals

namespace SparseRamseyRefine
open Finset SparseRamseyLocal SparseRamseyFaces SparseRamseyStep SparseRamseyPartition
open SparseRamseyScales
variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Equitable (P : I → Finset V) := ∀ i j, (P i).card ≤ (P j).card+1

/-- One refinement for a whole graph. Bad pairs are counted once, so the
denominator in the count hypothesis is two. -/
theorem refine (P : I → Finset V) (W : I → I → Finset V) (bad : Finset (I×I))
    (N k : ℕ) (p e gam : ℝ) (hp : 0<p) (ep : 0<e) (es : e≤1) (g0 : 0≤gam)
    (two : 2 ≤ Fintype.card I) (cover : ∑ i, (P i).card=N) (equitable : Equitable P)
    (room : 4*(Fintype.card I*k) ≤ N) (kp : 0 < k)
    (large : 32*(2:ℝ)^(Fintype.card I) ≤ e^3*k) (tiny : gam*(2*(Fintype.card I:ℝ)*k) ≤ 1)
    (inside : ∀ i j, W i j ⊆ P i)
    (witness : ∀ z ∈ bad, e*(P z.1).card ≤ (W z.1 z.2).card ∧
        e*(P z.2).card ≤ (W z.2 z.1).card ∧
        e ≤ |den G p (W z.1 z.2) (W z.2 z.1)-den G p (P z.1) (P z.2)|)
    (upper : ∀ z∈bad, Upper G N gam p (P z.1) (P z.2))
    (count : e*Fintype.card I*((Fintype.card I:ℝ)-1)/2 ≤ bad.card) :
    ∃ a : I → V → Fin k, Equitable (child P a) ∧
      total G p P + e^5*(N:ℝ)^2/128 ≤ total G p (child P a) := by
  classical
  let t := Fintype.card I
  let pad (i : I) := 2^t*((P i).card/k+1)
  have tp : 0<t := by dsimp [t]; omega
  have r0 : 4*t ≤ N := (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right t kp)).trans room
  have mn (i : I) := parent_size (fun j => (P j).card) N cover equitable r0 i
  have mr (i : I) : 3*(N:ℝ) ≤ 4*(t:ℝ)*(P i).card := by exact_mod_cast mn i
  have rr : 4*((t:ℝ)*k) ≤ N := by exact_mod_cast room
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have pads (i : I) := SparseRamseyPadding.scale (2^t) (P i).card N k t (by positivity) kp
    (show k ≤ (P i).card by
      have h : (k:ℝ) ≤ (P i).card := by
        apply le_of_mul_le_mul_left _ tr
        linarith only [rr,mr i,show 0 ≤ (t:ℝ)*k by positivity]
      exact_mod_cast h) e gam ep es tp (by simpa [t] using large)
    (by linarith only [mr i,show 0 ≤ (t:ℝ)*(P i).card by positivity]) tiny g0
  have pos (i : I) : 0 < (P i).card := by
    by_contra! h
    have h' : (P i).card=0 := by omega
    have b := mn i
    rw [h',Nat.mul_zero] at b
    omega
  obtain ⟨a,J,width,ret⟩ := SparseRamseyBalanced.mesh P W kp pos inside
  refine ⟨a,?_,?_⟩
  · intro z w
    have wd (u : I×Fin k) : (child P a u).card = SparseRamseyTotals.width (P u.1).card k u.2.val := by
      simpa only [child,select,mem_singleton,SparseRamseyTotals.width] using width u.1 u.2
    rw [wd,wd]; exact SparseRamseyTotals.width_comp _ _ _ _ _ (equitable _ _) kp
  · have gain := total_gain G p ((e/2)^4) hp P a bad (by
      intro z hz
      obtain ⟨bx,by',gap⟩ := witness z hz
      obtain ⟨ka,ks,ku⟩ := pads z.1
      obtain ⟨la,ls,lu⟩ := pads z.2
      have ap : 0 < ar (P z.1) (P z.2) := by
        unfold ar; exact mul_pos (Nat.cast_pos.mpr (pos _)) (Nat.cast_pos.mpr (pos _))
      have h := irregular_face G (P z.1) (P z.2) (W z.1 z.2) (W z.2 z.1)
        (a z.1) (a z.2) (J z.1 z.2) (J z.2 z.1) (inside ..) (inside ..)
        (ret z.1 z.2).1 (ret z.2 z.1).1 (pad z.1) (pad z.2) N gam p e hp ep es ap
        bx by' gap (upper z hz) (ret z.1 z.2).2 (ret z.2 z.1).2 ku lu ka la ks ls
      rw [rectangle_energy,mul_add] at h
      exact h)
    have M := SparseRamseyTotals.bad_mass bad (fun i => ((P i).card:ℝ)) (e/2) t N
      (by positivity) (by exact_mod_cast two) (Nat.cast_nonneg _) mr (by linarith only [count])
    change e/2*(N:ℝ)^2/4 ≤ ∑ z∈bad, ar (P z.1) (P z.2) at M
    linarith only [gain,mul_le_mul_of_nonneg_right M (show 0 ≤ (e/2)^4 by positivity)]
#print axioms refine
end SparseRamseyRefine

namespace SparseRamseyRegular
open Finset SparseRamseyLocal SparseRamseyFaces SparseRamseyPartition SparseRamseyStep SparseRamseyRefine
open SparseRamseyScales
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Irregular (p e : ℝ) (A B : Finset V) :=
  ∃ X ⊆ A, ∃ Y ⊆ B, e*A.card ≤ X.card ∧ e*B.card ≤ Y.card ∧
    e < |den G p X Y-den G p A B|

noncomputable def bad {t : ℕ} (p e : ℝ) (P : Fin t → Finset V) : Finset (Fin t×Fin t) := by
  classical exact univ.filter fun z => z.1 < z.2 ∧ Irregular G p e (P z.1) (P z.2)

def Uniform (U : Finset V) (gam p : ℝ) :=
  ∀ A ⊆ U, ∀ B ⊆ U, Disjoint A B → gam*U.card ≤ A.card → gam*U.card ≤ B.card →
    ((G.interedges A B).card:ℝ) ≤ 2*p*A.card*B.card

theorem part_cover {I : Type*} [Fintype I] [DecidableEq I] (U : Finset V) (π : V → I) :
    ∑ i, (select U π {i}).card = U.card := by
  simpa [select] using sum_card_fiberwise_eq_card_filter U univ π

theorem reindex {I J : Type*} [Fintype I] [Fintype J] (f : I ≃ J) (p : ℝ) (P : I → Finset V) :
    total G p (fun j => P (f.symm j)) = total G p P := by
  unfold total
  apply Fintype.sum_equiv f.symm
  intro j
  apply Fintype.sum_equiv f.symm
  intro i
  rfl

/-- Either a partition meets the sparse regularity condition, or one
equitable refinement increases its energy by the prescribed amount. -/
theorem advance {t k : ℕ} (U : Finset V) (π : V → Fin t) (p e gam : ℝ)
    (hp : 0<p) (ep : 0<e) (es : e≤1) (g0 : 0≤gam) (two : 2≤t)
    (uniform : Uniform G U gam p) (equitable : Equitable (fun i => select U π {i}))
    (room : 4*(t*k) ≤ U.card) (kp : 0<k) (large : 32*(2:ℝ)^t ≤ e^3*k)
    (tiny : gam*(2*t*k) ≤ 1)
    (tooMany : e*t*((t:ℝ)-1)/2 ≤ (bad G p e (fun i => select U π {i})).card) :
    ∃ π' : V → Fin (t*k), Equitable (fun i => select U π' {i}) ∧
      total G p (fun i => select U π {i}) + e^5*(U.card:ℝ)^2/128 ≤
        total G p (fun i => select U π' {i}) := by
  classical
  let P (i : Fin t) := select U π {i}
  let B := bad G p e P
  have bp (z) : z∈B ↔ z.1<z.2 ∧ Irregular G p e (P z.1) (P z.2) := by simp [B,bad]
  have chooseCut (z : Fin t×Fin t) : ∃ X ⊆ P z.1, ∃ Y ⊆ P z.2, z∈B →
      e*(P z.1).card ≤ X.card ∧ e*(P z.2).card ≤ Y.card ∧
      e ≤ |den G p X Y-den G p (P z.1) (P z.2)| := by
    by_cases hz : z∈B
    · obtain ⟨X,hX,Y,hY,h1,h2,h3⟩ := ((bp z).mp hz).2
      exact ⟨X,hX,Y,hY,fun _ => ⟨h1,h2,h3.le⟩⟩
    · exact ⟨∅,empty_subset _,∅,empty_subset _,fun h => (hz h).elim⟩
  choose X xsub Y ysub wit using chooseCut
  let W (i j : Fin t) := if i<j then X (i,j) else Y (j,i)
  have inside (i j) : W i j ⊆ P i := by
    unfold W; split <;> first | apply xsub | apply ysub
  have upp (z : Fin t×Fin t) (hz : z∈B) : Upper G U.card gam p (P z.1) (P z.2) := by
    intro A hA C hC ma mc
    have dis : Disjoint (P z.1) (P z.2) := by
      apply disjoint_left.mpr
      intro v h1 h2
      have h1' : π v=z.1 := by simpa [P,select] using (mem_filter.mp h1).2
      have h2' : π v=z.2 := by simpa [P,select] using (mem_filter.mp h2).2
      exact ((bp z).mp hz).1.ne (h1'.symm.trans h2')
    exact uniform A (hA.trans (filter_subset ..)) C (hC.trans (filter_subset ..)) (dis.mono hA hC) ma mc
  obtain ⟨a,bal,gain⟩ := refine G P W B U.card k p e gam hp ep es g0 (by simpa using two)
    (part_cover U π) equitable (by simpa using room) kp (by simpa using large)
    (by simpa using tiny) inside (by
      intro z hz
      have lt := ((bp z).mp hz).1
      simpa [W,lt,not_lt.mpr lt.le] using wit z hz) upp (by simpa [B,P] using tooMany)
  let f : (Fin t × Fin k) ≃ Fin (t*k) := finProdFinEquiv
  let π' (v : V) := f (π v,a (π v) v)
  have ids (i : Fin (t*k)) : select U π' {i} = child P a (f.symm i) := by
    rw [labels_refine]
    ext v
    simp only [select,mem_filter,mem_singleton,π']
    rw [Equiv.apply_eq_iff_eq_symm_apply]
  refine ⟨π',fun i j => by simp only; rw [ids,ids]; exact bal _ _,?_⟩
  simp_rw [ids]
  rwa [reindex]
#print axioms advance
end SparseRamseyRegular

namespace SparseRamseyRegular
open Finset SparseRamseyLocal SparseRamseyFaces SparseRamseyPartition SparseRamseyRefine
open SparseRamseyScales
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem initial (U : Finset V) (t : ℕ) (tp : 0<t) (up : 0 < U.card) :
    ∃ π : V → Fin t, Equitable (fun i => select U π {i}) := by
  obtain ⟨π,width,_⟩ := SparseRamseyBalanced.split_row U up tp (fun _ : Fin 0 => ∅)
    (fun _ => empty_subset _)
  refine ⟨π,fun i j => ?_⟩
  simp only [select,mem_singleton]
  rw [width,width]
  split_ifs <;> omega

theorem uniform_cap {t : ℕ} (U : Finset V) (π : V → Fin t) (p gam : ℝ)
    (hp : 0<p) (small : gam ≤ 1/4) (room : 4 ≤ U.card) (uniform : Uniform G U gam p) :
    total G p (fun i => select U π {i}) ≤ 12*(U.card:ℝ)^2 := by
  let m := U.card/2
  have half : U.card ≤ 4*m := by dsimp [m]; omega
  have rest : U.card ≤ 4*(U.card-m) := by dsimp [m]; omega
  have bound (a : ℕ) (h : U.card ≤ 4*a) : gam*U.card ≤ a := by
    have hr : (U.card:ℝ) ≤ 4*a := by exact_mod_cast h
    linarith only [hr,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) U.card)]
  apply cap G U π p hp m (by dsimp [m]; omega) (by dsimp [m]; omega)
  intro A hA
  obtain ⟨sub,cm⟩ := mem_powersetCard.mp hA
  apply uniform A sub (U\A) sdiff_subset (disjoint_left.mpr (fun v hv h => (mem_sdiff.mp h).2 hv))
  · rw [cm]; exact bound _ half
  · rw [card_sdiff_of_subset sub,cm]; exact bound _ rest

/-- Sparse regularity for finite graphs. Every failed unordered pair is
counted once. Each surviving pair obeys the two-sided normalized density
test for every pair of sufficiently large subsets. -/
theorem regularity (e : ℝ) (ep : 0<e) (es : e≤1) (t₀ : ℕ) (two : 2≤t₀) :
    ∃ T : ℕ, ∃ gam : ℝ, T = size e t₀ (⌈1536/e^5⌉₊+1) ∧ gam = 1/(2*T) ∧ t₀≤T ∧ 0<gam ∧ ∀ (U : Finset V) (p : ℝ), 0<p →
      4*T ≤ U.card → Uniform G U gam p →
      ∃ t : ℕ, t₀≤t ∧ t≤T ∧ ∃ π : V → Fin t,
        Equitable (fun i => select U π {i}) ∧
        ((bad G p e (fun i => select U π {i})).card:ℝ) ≤ e*t*((t:ℝ)-1)/2 := by
  classical
  let L := ⌈1536/e^5⌉₊+1
  let T := size e t₀ L
  let gam : ℝ := 1/(2*T)
  have tT : t₀≤T := size_mono e t₀ (Nat.zero_le L)
  have Tp : (0:ℝ) < T := by exact_mod_cast (show 0<T by omega)
  have gamma : 0<gam := by dsimp [gam]; positivity
  refine ⟨T,gam,rfl,rfl,tT,gamma,?_⟩
  intro U p hp room uni
  have up : 0<U.card := by omega
  let gain := e^5*(U.card:ℝ)^2/128
  by_contra none
  have run (j : ℕ) (hj : j≤L) :
      ∃ π : V → Fin (size e t₀ j), Equitable (fun i => select U π {i}) ∧
        (j:ℝ)*gain ≤ total G p (fun i => select U π {i}) := by
    induction j with
    | zero =>
      obtain ⟨π,hπ⟩ := initial U t₀ (by omega) up
      refine ⟨π,hπ,?_⟩
      simp only [Nat.cast_zero,zero_mul]
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      unfold term
      apply mul_nonneg
      · unfold ar; positivity
      · apply (SparseRamseyEnergy.bounds _).1
        unfold den ar; positivity
    | succ j ih =>
      obtain ⟨π,bal,hE⟩ := ih (by omega)
      let s := size e t₀ j
      let k := children e s
      have low : t₀ ≤ s := size_mono e t₀ (Nat.zero_le j)
      have hi : s≤T := size_mono e t₀ (by omega)
      have no : e*s*((s:ℝ)-1)/2 ≤ (bad G p e (fun i => select U π {i})).card := by
        by_contra! ok
        exact none ⟨s,low,hi,π,bal,ok.le⟩
      obtain ⟨_,tiny,sk⟩ := thresholds e t₀ L j (by omega) (by omega)
      obtain ⟨π',bal',more⟩ := advance G U π p e gam hp ep es gamma.le (by omega) uni bal
        ((Nat.mul_le_mul_left 4 sk).trans room) (children_pos ..) (children_large e ep s) tiny no
      refine ⟨π',bal',?_⟩
      push_cast
      change _ ≤ total G p (fun i => select U π' {i})
      dsimp [gain] at hE ⊢
      linarith only [hE,more]
  obtain ⟨π,_,hE⟩ := run L le_rfl
  have small : gam≤1/4 := by
    dsimp [gam]; apply (div_le_iff₀ (by positivity)).mpr
    have hh : (2:ℝ) ≤ T := by exact_mod_cast two.trans tT
    linarith
  have cap' := uniform_cap G U π p gam hp small (by omega) uni
  have high : 1536/e^5 < (L:ℝ) := by
    dsimp [L]; push_cast; linarith only [Nat.le_ceil (1536/e^5)]
  have strict := (div_lt_iff₀ (by positivity)).mp high
  have u2 : (0:ℝ) < (U.card:ℝ)^2 := by positivity
  have contradiction := mul_lt_mul_of_pos_right strict u2
  dsimp [gain] at hE
  linarith only [contradiction,cap',hE]
#print axioms regularity
end SparseRamseyRegular

namespace SparseRamseyRegular
open Finset SparseRamseyLocal SparseRamseyFaces SparseRamseyRefine SparseRamseyScales
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem singleton_partition (U : Finset V) (hU : 0<U.card) (p e : ℝ) (ep : 0<e) :
    ∃ π : V → Fin U.card, Equitable (fun i => select U π {i}) ∧
      bad G p e (fun i => select U π {i}) = ∅ := by
  classical
  let f : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let π (v : V) := if h : v∈U then f ⟨v,h⟩ else ⟨0,hU⟩
  have ids (i : Fin U.card) : select U π {i} = {(f.symm i).val} := by
    ext v
    simp only [select,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hv,eq⟩
      have hh : f ⟨v,hv⟩ = i := by simpa [π,hv] using eq
      exact congrArg Subtype.val ((Equiv.apply_eq_iff_eq_symm_apply f).mp hh)
    · rintro rfl
      exact ⟨(f.symm i).property,by simp [π,(f.symm i).property]⟩
  have full (i : Fin U.card) (X : Finset V) (sub : X⊆select U π {i})
      (big : e*(select U π {i}).card ≤ X.card) : X=select U π {i} := by
    apply eq_of_subset_of_card_le sub
    rw [ids,card_singleton]
    rw [ids,card_singleton,Nat.cast_one,mul_one] at big
    exact Nat.cast_pos.mp (ep.trans_le big)
  refine ⟨π,fun i j => by simp only; rw [ids,ids]; simp,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨_,hir⟩ := (mem_filter.mp hz).2
  obtain ⟨X,hX,Y,hY,bx,by',gap⟩ := hir
  rw [full _ X hX bx,full _ Y hY by',sub_self,abs_zero] at gap
  linarith

theorem bad_mono {t : ℕ} (p e d : ℝ) (de : d≤e) (P : Fin t → Finset V) :
    bad G p e P ⊆ bad G p d P := by
  classical
  intro z hz
  obtain ⟨ord,X,hX,Y,hY,bx,by',gap⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,ord,X,hX,Y,hY,
    (mul_le_mul_of_nonneg_right de (Nat.cast_nonneg _)).trans bx,
    (mul_le_mul_of_nonneg_right de (Nat.cast_nonneg _)).trans by',de.trans_lt gap⟩

/-- The number of classes and uniformity threshold depend only on the two
input parameters. Small graphs use singleton classes. -/
theorem sparse_regularity (e : ℝ) (ep : 0<e) (t₀ : ℕ) (tp : 0<t₀) :
    let d := min e 1
    let s := max 2 t₀
    let M := size d s (⌈1536/d^5⌉₊+1)
    let T := 4*M
    let gam : ℝ := 1/(2*M)
    0 < gam ∧ ∀ (U : Finset V) (p : ℝ), 0<p → t₀ ≤ U.card →
      (∀ A ⊆ U, ∀ B ⊆ U, Disjoint A B → gam*U.card ≤ A.card → gam*U.card ≤ B.card →
        ((G.interedges A B).card:ℝ) ≤ (1+gam)*p*A.card*B.card) →
      ∃ t : ℕ, t₀ ≤ t ∧ t ≤ T ∧ ∃ π : V → Fin t,
        Equitable (fun i => select U π {i}) ∧
        ((bad G p e (fun i => select U π {i})).card:ℝ) ≤ e*t*((t:ℝ)-1)/2 := by
  classical
  dsimp only
  let d := min e 1
  let s := max 2 t₀
  obtain ⟨M,gam,hM,hg,sm,gp,main⟩ := regularity G d (lt_min ep (by norm_num)) (min_le_right ..) s (le_max_left ..)
  subst gam
  subst M
  refine ⟨gp,?_⟩
  intro U p hp n0 hu
  let M := size d s (⌈1536/d^5⌉₊+1)
  have small : 1/(2*(M:ℝ)) ≤ 1 := by
    have h : 2≤M := (le_max_left 2 t₀).trans sm
    have hr : (2:ℝ)≤M := by exact_mod_cast h
    apply (div_le_iff₀ (by linarith : 0 < 2*(M:ℝ))).mpr
    linarith
  have uniform : Uniform G U (1/(2*M)) p := by
    intro A aU B bU dis ma mb
    apply le_trans (hu A aU B bU dis ma mb)
    gcongr
    linarith only [small]
  by_cases room : 4*M ≤ U.card
  · obtain ⟨t,st,tm,π,bal,ok⟩ := main U p hp room uniform
    refine ⟨t,(le_max_right ..).trans st,by change t≤4*M; omega,π,bal,?_⟩
    have hcount : ((bad G p e (fun i => select U π {i})).card:ℝ) ≤
        (bad G p d (fun i => select U π {i})).card := by exact_mod_cast card_le_card (bad_mono G p e d (min_le_left ..) _)
    apply (hcount.trans ok).trans
    have tpos : (1:ℝ) ≤ t := by exact_mod_cast (tp.trans_le ((le_max_right ..).trans st))
    gcongr <;> first | exact min_le_left .. | linarith 
  · obtain ⟨π,bal,ok⟩ := singleton_partition G U (tp.trans_le n0) p e ep
    refine ⟨U.card,n0,by change U.card ≤ 4*M; omega,π,bal,?_⟩
    rw [ok,card_empty,Nat.cast_zero]
    have h : (1:ℝ) ≤ U.card := by exact_mod_cast (tp.trans_le n0)
    positivity
#print axioms sparse_regularity
end SparseRamseyRegular
