import contributions.Erdos559.SteinerReservoir
import contributions.Erdos559.SparseRegularCells

namespace SteinerRegularConstants
open Finset SparseRamseySlicing SteinerBlockMoments
variable {V : Type*} [DecidableEq V]

theorem design_mass (U : Finset V) (S : Finset (Finset V)) (C : ℕ)
    (c2 : 2≤C) (cn : C≤U.card) (size : ∀ B∈S, B.card=C) (inside : ∀ B∈S, B⊆U)
    (steiner : ∀ x∈U, ∀ y∈U, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    : (U.card:ℝ)^2 ≤ S.card*(C:ℝ)^2 := by
  classical
  let n := U.card
  let d := (n-1)/(C-1)
  have dpos : 0<d := Nat.div_pos (by dsimp [n]; omega) (by omega)
  have deg (x : V) (xu : x∈U) : (S.filter (fun B => x∈B)).card=d := by
    have h := degree U S C size inside steiner x xu
    dsimp [d,n]
    rw [← h,Nat.mul_div_cancel _ (by omega : 0<C-1)]
  have Bsum : S.card*C=n*d := by
    have h := first S U d deg
    have all (B : Finset V) (hB : B∈S) : (B∩U).card=C := by rw [inter_eq_left.mpr (inside B hB),size _ hB]
    rwa [sum_const_nat all] at h
  obtain ⟨x,xu⟩ := card_pos.mp (show 0<U.card by omega)
  have dx := degree U S C size inside steiner x xu
  rw [deg x xu] at dx
  change d*(C-1)=n-1 at dx
  have np : 0 < n := by dsimp [n]; omega
  have cp : 0 < C := by omega
  have dm : n ≤ d*C := by rw [Nat.mul_sub,Nat.mul_one] at dx; omega
  have npos : (0:ℝ)<n := by exact_mod_cast np
  have prod : (S.card:ℝ)*C=n*(d:ℝ) := by exact_mod_cast Bsum
  have dom : (n:ℝ) ≤ d*(C:ℝ) := by exact_mod_cast dm
  change (n:ℝ)^2 ≤ S.card*(C:ℝ)^2
  nlinarith only [mul_le_mul_of_nonneg_left dom npos.le,
    congrArg (fun z : ℝ => z*C) prod]

theorem thin_bad {t r : ℕ} (tp : 1≤t) (e : ℝ) (bad : Finset (Fin t × Fin t))
    (hc : (bad.card:ℝ) ≤ (e/2)*t*((t:ℝ)-1)/2)
    (he : e*((2:ℝ)^(r+1)*(r.choose 2:ℝ)) ≤ 1) :
    2^(r+1)*r.choose 2*(bad.filter (fun z => z.1<z.2)).card ≤ t.choose 2 := by
  have pairs := Nat.choose_mul (n:=t) (k:=2) (s:=1) (by decide)
  norm_num [Nat.choose_one_right] at pairs
  change t.choose 2*2=t*(t-1) at pairs
  have pr : (t.choose 2:ℝ)*2=(t:ℝ)*(t-1) := by
    have q : (t.choose 2:ℝ)*2=(t:ℝ)*((t-1:ℕ):ℝ) := by exact_mod_cast pairs
    simpa only [Nat.cast_sub tp,Nat.cast_one] using q
  have shrink := card_le_card (filter_subset (fun z : Fin t×Fin t => z.1<z.2) bad)
  let K := (2:ℝ)^(r+1)*(r.choose 2:ℝ)
  have nonneg : 0 ≤ K := by dsimp [K]; positivity
  have comp := mul_le_mul_of_nonneg_left hc nonneg
  have other := mul_le_mul_of_nonneg_right he (show 0 ≤ (t:ℝ)*(t-1) by
    apply mul_nonneg (Nat.cast_nonneg _)
    have : (1:ℝ)≤t := by exact_mod_cast tp
    linarith)
  apply (Nat.mul_le_mul_left (2^(r+1)*r.choose 2) shrink).trans
  change e*K ≤ 1 at he
  dsimp [K] at comp
  exact_mod_cast (show (2:ℝ)^(r+1)*(r.choose 2:ℝ)*bad.card ≤ t.choose 2 by
    nlinarith only [comp,other,pr,Nat.cast_nonneg (α:=ℝ) (t.choose 2)])

theorem transport (H : SimpleGraph V) [DecidableRel H.Adj] (p e ε : ℝ)
    (p0 : 0≤p) (e0 : 0≤e) (small : 2*e≤ε) (A B : Finset V)
    (h : RegularPair H (2*p) e A B) : RegularPair H p ε A B := by
  intro X xA Y yB x y
  have ee : e≤ε := by linarith
  have eqv := h X xA Y yB ((mul_le_mul_of_nonneg_right ee (Nat.cast_nonneg _)).trans x)
    ((mul_le_mul_of_nonneg_right ee (Nat.cast_nonneg _)).trans y)
  exact eqv.trans (by linarith only [mul_le_mul_of_nonneg_right small p0])

theorem floor_mass (n t : ℕ) (bounds : t≤n) (tp : 0<t) :
    n ≤ 2*t*(n/t) := by
  have hp : 0<n/t := Nat.div_pos bounds tp
  have remn := Nat.mod_lt n tp
  have eqv := Nat.mod_add_div n t
  have h := Nat.mul_le_mul_left t (show 1≤n/t by omega)
  simp only [Nat.mul_one] at h
  linarith only [remn,eqv,h]
#print axioms design_mass
#print axioms thin_bad
#print axioms floor_mass
end SteinerRegularConstants
