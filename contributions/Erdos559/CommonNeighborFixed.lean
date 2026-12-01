import contributions.Erdos559.CommonNeighborTails
import contributions.Erdos559.CommonNeighborScale

namespace CommonNeighborFixed
open Finset Real CommonNeighborLaw SteinerBinomialCoupling SteinerSampling

def Good {N : ℕ} (P : Finset (Finset (Fin N))) (X : Finset (Finset (Fin N))) (r η : ℝ) :=
  let total := (P.card:ℝ)*r*N
  (1-8*η)*total≤((hits (graph X) P univ).card:ℝ) ∧
    ((hits (graph X) P univ).card:ℝ)≤(1+8*η)*total

theorem fixed {N : ℕ} (P : Finset (Finset (Fin N))) (m : ℕ)
    (dis : (P:Set (Finset (Fin N))).PairwiseDisjoint id) (size : ∀ A∈P,A.card=m)
    (p η : ℝ) (p0 : 0≤p) (p1 : p≤1) (ep : 0<η) (e4 : η≤1/8)
    (dense : m≤η*N*p^m) (rare : P.card*p^m≤8*η) :
    ∃ E⊆(allEdges (Fin N)).powerset,
      (∑ X∈E,wt (allEdges (Fin N)) X p)≤2*exp (-(P.card*(η^2*N*p^m/16))) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,Good P X (p^m) η := by
  classical
  let U := P.biUnion id
  let B := (univ:Finset (Fin N))\U
  let r := p^m
  let t := (P.card:ℝ)*r*N
  have rp : 0≤r := pow_nonneg p0 _
  have nr : 0≤(N:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) rp
  have t0 : 0≤t := by dsimp [t]; positivity
  have uc : U.card=P.card*m := by dsimp only [U]; rw [card_biUnion dis]; exact sum_const_nat size
  have bc : B.card+U.card=N := by
    dsimp [B]
    rw [card_sdiff_of_subset (subset_univ _),Nat.sub_add_cancel (card_le_card (subset_univ U))]
    simp
  have uc' : (U.card:ℝ)=P.card*(m:ℝ) := by exact_mod_cast uc
  have bc' : (B.card:ℝ)+U.card=N := by exact_mod_cast bc
  have rare1 : (P.card:ℝ)*r≤1 := by linarith only [rare,e4]
  have paid : (U.card:ℝ)≤η*t := by
    rw [uc']; dsimp [t,r]; nlinarith only [mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg (α:=ℝ) P.card)]
  have few : (U.card:ℝ)≤η*N := by
    dsimp [t] at paid
    nlinarith only [paid,mul_le_mul_of_nonneg_right rare1 (mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) N))]
  have outside (A) (ha : A∈P) : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hb
    exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨A,ha,hx⟩)
  obtain ⟨E,inc,mass,ok⟩ := CommonNeighborTails.concentration P B m dis outside size p η p0 p1 ep (by linarith)
  let μ := (1-(1-r)^P.card)*B.card
  obtain ⟨u0,up,lower⟩ := CommonNeighborScale.activation P.card r rp (pow_le_one₀ p0 p1)
  have jr : 0≤(P.card:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) rp
  have hit : (1-4*η)*(P.card*r)≤1-(1-r)^P.card := by
    nlinarith only [lower,mul_le_mul_of_nonneg_right rare jr]
  have lo : (1-5*η)*t≤μ := by
    have hm := mul_le_mul hit (show (1-η)*N≤(B.card:ℝ) by linarith only [bc',few])
      (mul_nonneg (show 0≤1-η by linarith) (Nat.cast_nonneg _)) u0
    dsimp [t,μ]
    nlinarith only [hm,mul_nonneg (sq_nonneg η) t0,mul_nonneg ep.le t0]
  have hi : μ≤t := mul_le_mul up (Nat.cast_le.mpr (show B.card≤N by omega)) (Nat.cast_nonneg _) jr
  have half : t/4≤μ := by nlinarith only [lo,mul_le_mul_of_nonneg_right e4 t0,t0]
  refine ⟨E,inc,mass.trans ?_,?_⟩
  · gcongr 2*exp ?_
    change -(η^2*μ)/4≤_
    dsimp [t,r] at half
    nlinarith only [mul_le_mul_of_nonneg_left half (sq_nonneg η)]
  · intro X hx
    obtain ⟨low,high⟩ := ok X hx
    let H := hits (graph X) P univ
    have ident : hits (graph X) P B=H\U := by ext x; simp [B,H,hits,and_comm]
    rw [ident] at low high
    change (1-η)*μ<((H\U).card:ℝ) at low
    change ((H\U).card:ℝ)<(1+η)*μ at high
    have cnt : (H.card:ℝ)≤((H\U).card:ℝ)+U.card := by
      exact_mod_cast ((card_sdiff_add_card_inter H U).symm.le.trans (Nat.add_le_add_left (card_le_card (inter_subset_right ..)) _))
    change (1-8*η)*t≤(H.card:ℝ) ∧ (H.card:ℝ)≤(1+8*η)*t
    constructor
    · have mono : ((H\U).card:ℝ)≤H.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
      nlinarith only [low,mono,mul_le_mul_of_nonneg_left lo (show 0≤1-η by linarith),
        mul_nonneg (sq_nonneg η) t0,mul_nonneg ep.le t0]
    · nlinarith only [cnt,paid,high,mul_le_mul_of_nonneg_left hi (show 0≤1+η by linarith),mul_nonneg ep.le t0]

#print axioms fixed
end CommonNeighborFixed
