import OMAReductions.R_OeisA108866_conjecture_R1
import Mathlib

/-! Split the large-prime case by a cubic cofactor obstruction. The scalar inputs are the Glaisher and Skula–Granville weighted harmonic congruences. -/
namespace OMA.R_OeisA108866_conjecture_R1_H2_R1
open Finset OeisA108866

section
variable {R : Type*} [CommRing R]
theorem pow_first {x : R} (hx : x^3 = 0) (u : ℕ) :
    x*(1+x)^u = x + u*x^2 ∧ x^2*(1+x)^u = x^2 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ]
    push_cast
    constructor
    · rw [← mul_assoc, ih.1]
      linear_combination (u:R) * hx
    · rw [← mul_assoc, ih.2]
      linear_combination hx

theorem twice_increment {x : R} (hx : x^3 = 0) (u : ℕ) :
    2*((1+x)^(u+1)-1) = (u+1:R)*(2*x+u*x^2) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ (1+x) (u+1)]
    push_cast
    have step := (pow_first hx (u+1)).1
    push_cast at step
    linear_combination ih + 2*step

/-- Computation of the sum of the terms with unit denominators in a shifted block.
The hypotheses s_j*v_j=1 and (s_j+P*u)*w_j=1 name the two inverses. -/
theorem shift_block {ι : Type*} (I : Finset ι) (s v w c : ι → R)
    (P u : R) (hP : P^3=0) (hv : ∀ j ∈ I, s j*v j=1)
    (hw : ∀ j ∈ I, (s j+P*u)*w j=1) :
    P*(∑ j ∈ I, c j*w j) =
      P*(∑ j ∈ I, c j*v j) - u*P^2*(∑ j ∈ I, c j*v j^2) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have rel : w j - v j + P*u*v j*w j = 0 := by
    linear_combination v j * hw j hj - w j * hv j hj
  linear_combination P*c j*(1-P*u*v j)*rel + c j*u^2*v j^2*w j*hP

/-- After multiplication by 2(u+1), the block difference vanishes. -/
theorem block_cancel (P Q H J : R) (u : ℕ) (hnil : P^3=0)
    (hH : P*H = -2*(P*Q)) (hJ : P^2*J = -(P*Q)^2) :
    2*(u+1:R)*(2*(1+P*Q))^u*(P*H-u*P^2*J) +
      2*((2*(1+P*Q))^(u+1)-(2:R)^(u+1)) = 0 := by
  let x := P*Q
  have hx : x^3=0 := by simp [x,mul_pow,hnil]
  have hu := pow_first hx u
  have hd := twice_increment hx u
  rw [show (u:R)*P^2*J = u*(P^2*J) by ring, hH, hJ]
  change 2*(u+1:R)*(2*(1+x))^u*(-2*x-u*(-x^2)) +
    2*((2*(1+x))^(u+1)-(2:R)^(u+1)) = 0
  simp only [mul_pow]
  rw [pow_succ (2:R)]
  linear_combination (2:R)^u * (2*hd - 4*((u:R)+1)*hu.1 + 2*((u:R)+1)*u*hu.2)

end

def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → ∀ q : ℤ,
  (2:ℤ)^(p-1)-1=p*q →
  (p:ZMod (p^3))^2*(∑ i ∈ range (p-1), 2^(i+1)*((i+1:ZMod (p^3))⁻¹)^2) =
    -((p:ZMod (p^3))*(q:ZMod (p^3)))^2

def H2 : Prop :=
  let leadingSum (p a : ℕ) [Fact p.Prime] : ZMod p :=
    ∑ k ∈ range a, (2:ZMod p)^(k+1) / (k+1:ZMod p)
  let digitTest (p d n : ℕ) [Fact p.Prime] : ZMod p :=
    leadingSum p (n/p^d) - if p^d ∣ n then (2:ZMod p) / (n/p^d:ℕ) else 0
  let clean (p : ℕ) [Fact p.Prime] : Prop := ∀ a : Fin p, 0 < a.val →
      leadingSum p a ≠ 0 ∧ (1 < a.val → ¬ 2 ∣ a.val → leadingSum p a - 2/(a.val:ZMod p) ≠ 0)
  let passes (n : ℕ) : Prop := (ratExpression n).num ≡ 0 [ZMOD (n^2:ℤ)]
  let primePower (n : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ n = p^e
  let remaining (n : ℕ) : Prop :=
    ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ primePower n ∧
    ∀ p (hp : p.Prime), p ∣ n →
      letI : Fact p.Prime := ⟨hp⟩
      ¬ clean p ∧ digitTest p (Nat.log p n) n = 0
  ∀ p m : ℕ, p.Prime → 1 < m → m < p → remaining (p*m) →
      p^3 ∣ (ratExpression m).num.natAbs → ¬ passes (p*m)

theorem fermat_quotient {p : ℕ} (hp : p.Prime) (hp3 : 3<p) :
    ∃ q : ℤ, (2:ℤ)^(p-1)-1=p*q := by
  apply Int.prime_dvd_pow_sub_one hp
  exact (Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega))).symm)).intCast

theorem cubic_obstruction {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 0 < m) (hmp : m < p) (hscalar : H1)
    (hy : p^2 ∣ (ratExpression (p*m)).num.natAbs) : p^3 ∣ (ratExpression m).num.natAbs := by
  let Represents (x : ℚ) (v : ZMod (p^3)) : Prop :=
    ∃ a d : ℤ, IsUnit (d:ZMod (p^3)) ∧ x*(d:ℚ) = (a:ℚ) ∧ v*(d:ZMod (p^3)) = (a:ZMod (p^3))

  have integer (a : ℤ) : Represents (a:ℚ) (a:ZMod (p^3)) := by
    exact ⟨a,1,by simp,by simp,by simp⟩

  have natural (a : ℕ) : Represents (a:ℚ) (a:ZMod (p^3)) := by
    exact_mod_cast (integer (a:ℤ))

  have resAdd {x y : ℚ} {v w : ZMod (p^3)} (h : Represents x v) (k : Represents y w) :
      Represents (x+y) (v+w) := by
    obtain ⟨a,d,hd,hx,hv⟩ := h
    obtain ⟨b,e,he,hy,hw⟩ := k
    refine ⟨a*e+b*d,d*e,by simpa using hd.mul he,?_,?_⟩
    · push_cast
      linear_combination (e:ℚ)*hx + (d:ℚ)*hy
    · push_cast
      linear_combination (e:ZMod (p^3))*hv + (d:ZMod (p^3))*hw

  have resMul {x y : ℚ} {v w : ZMod (p^3)} (h : Represents x v) (k : Represents y w) :
      Represents (x*y) (v*w) := by
    obtain ⟨a,d,hd,hx,hv⟩ := h
    obtain ⟨b,e,he,hy,hw⟩ := k
    refine ⟨a*b,d*e,by simpa using hd.mul he,?_,?_⟩
    · push_cast
      linear_combination y*(e:ℚ)*hx + (a:ℚ)*hy
    · push_cast
      linear_combination w*(e:ZMod (p^3))*hv + (a:ZMod (p^3))*hw

  have resNeg {x : ℚ} {v : ZMod (p^3)} (h : Represents x v) : Represents (-x) (-v) := by
    obtain ⟨a,d,hd,hx,hv⟩ := h
    exact ⟨-a,d,hd,by simpa using congrArg Neg.neg hx,by simpa using congrArg Neg.neg hv⟩

  have resSub {x y : ℚ} {v w : ZMod (p^3)} (h : Represents x v) (k : Represents y w) :
      Represents (x-y) (v-w) := by simpa [Represents,sub_eq_add_neg] using resAdd h (resNeg k)

  have resSum {ι : Type} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod (p^3))
      (h : ∀ i ∈ s, Represents (f i) (g i)) : Represents (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using integer 0
    | @insert i s hi ih =>
      simp only [Represents,Finset.sum_insert hi]
      exact resAdd (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

  have frac (a d : ℕ) (hn : d ≠ 0) (w : ZMod (p^3)) (hw : w*d=1) :
      Represents ((a:ℚ)/d) ((a:ZMod (p^3))*w) := by
    refine ⟨a,d,?_,?_,?_⟩
    · exact_mod_cast (isUnit_iff_exists_inv'.mpr ⟨w,hw⟩ : IsUnit (d:ZMod (p^3)))
    · push_cast; field_simp
    · push_cast; rw [mul_assoc, hw, mul_one]

  have num_zero {x : ℚ} (h : Represents x (0:ZMod (p^3))) : (x.num:ZMod (p^3))=0 := by
    obtain ⟨a,d,hd,hx,ha⟩ := h
    have h0 : (a:ZMod (p^3))=0 := by simpa using ha.symm
    have hq : (x.num:ℚ)*(d:ℚ)=(a:ℚ)*(x.den:ℚ) := by
      rw [← Rat.mul_den_eq_num]
      linear_combination (x.den:ℚ)*hx
    have hi : x.num*d=a*x.den := by exact_mod_cast hq
    have hr : (x.num:ZMod (p^3))*(d:ZMod (p^3))=(a:ZMod (p^3))*(x.den:ZMod (p^3)) := by exact_mod_cast congrArg (Int.cast (R:=ZMod (p^3))) hi
    apply hd.mul_left_inj.mp
    simpa [h0] using hr
  let weighted (n : ℕ) : ℚ := ∑ i ∈ range n, (2:ℚ)^(i+1)/(i+1:ℚ)
  let unitsPart (p u : ℕ) : ℚ :=
    ∑ i ∈ range (p-1), (2:ℚ)^(i+1)/((u*p+i+1:ℕ):ℚ)

  have one_block (p u : ℕ) (hp : 0 < p) :
      weighted (p*(u+1)) = weighted (p*u) +
        ((2:ℚ)^p)^u*unitsPart p u + ((2:ℚ)^p)^(u+1)/((p*(u+1):ℕ):ℚ) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    unfold weighted unitsPart
    rw [Nat.mul_succ, sum_range_add, sum_range_succ]
    rw [Finset.mul_sum]
    simp only [Nat.succ_sub_one]
    have h (i : ℕ) : (2:ℚ)^((b+1)*u+i+1)/(((b+1)*u+i:ℕ)+1:ℚ) =
        ((2:ℚ)^(b+1))^u*((2:ℚ)^(i+1)/((u*(b+1)+i+1:ℕ):ℚ)) := by
      rw [Nat.add_assoc ((b+1)*u) i 1, pow_add, ← pow_mul]
      push_cast; ring_nf
    have hs : (∑ i ∈ range b, (2:ℚ)^((b+1)*u+i+1)/(((b+1)*u+i:ℕ)+1:ℚ)) =
        ∑ i ∈ range b, ((2:ℚ)^(b+1))^u*((2:ℚ)^(i+1)/((u*(b+1)+i+1:ℕ):ℚ)) :=
      sum_congr rfl fun i _ => h i
    rw [hs, ← pow_mul]
    have hl : (b+1)*u+b+1 = (b+1)*(u+1) := by ring
    rw [hl]
    simp only [Nat.succ_eq_add_one]
    push_cast
    ring_nf

  have block_difference (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
      (p:ℚ)*ratExpression (p*m) - ratExpression m =
      ∑ u ∈ range m, (((2:ℚ)^p)^u*((p:ℚ)*unitsPart p u) +
         (((2:ℚ)^p)^(u+1)-(2:ℚ)^(u+1))/(u+1:ℚ)) := by
    have core (j : ℕ) : (p:ℚ)*weighted (p*j) - weighted j =
        ∑ u ∈ range j, (((2:ℚ)^p)^u*((p:ℚ)*unitsPart p u) +
         (((2:ℚ)^p)^(u+1)-(2:ℚ)^(u+1))/(u+1:ℚ)) := by
      induction j with
      | zero => simp [weighted]
      | succ j ih =>
        rw [sum_range_succ, ← ih, one_block p j hp]
        have hj : weighted (j+1) = weighted j + (2:ℚ)^(j+1)/(j+1:ℚ) := by
          simp [weighted,sum_range_succ]
        rw [hj]
        push_cast
        field_simp; ring
    rw [← core]
    simp only [ratExpression, if_pos hm, if_pos (Nat.mul_pos hp hm), Nat.cast_mul]
    change (p:ℚ)*(-2/(p*m)+weighted (p*m))-(-2/m+weighted m) = _
    field_simp; ring
  let hSum : ZMod (p^3) := ∑ i ∈ range (p-1), 2^(i+1)*((i+1:ZMod (p^3))⁻¹)
  let jSum : ZMod (p^3) := ∑ i ∈ range (p-1), 2^(i+1)*((i+1:ZMod (p^3))⁻¹)^2
  have den_unit (x : ℚ) (h : p ∣ x.num.natAbs) :
      IsUnit (x.den : ZMod (p^3)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_gcd h hd).trans (by simp [x.reduced.gcd_eq_one]))

  have value_num {x : ℚ} {v : ZMod (p^3)}
      (h : Represents x v) : v*(x.den:ZMod (p^3))=(x.num:ZMod (p^3)) := by
    obtain ⟨a,d,hd,hx,hv⟩ := h
    have hq : (x.num:ℚ)*(d:ℚ)=(a:ℚ)*(x.den:ℚ) := by
      rw [← Rat.mul_den_eq_num]
      linear_combination (x.den:ℚ)*hx
    have hi : x.num*d=a*x.den := by exact_mod_cast hq
    have hr : (x.num:ZMod (p^3))*(d:ZMod (p^3))=(a:ZMod (p^3))*(x.den:ZMod (p^3)) := by exact_mod_cast congrArg (Int.cast (R:=ZMod (p^3))) hi
    apply hd.mul_left_inj.mp
    linear_combination (x.den:ZMod (p^3))*hv - hr

  obtain ⟨q,hq⟩ := fermat_quotient hp hp3
  let Q : ZMod (p^3) := q
  have ⟨hA,hH⟩ : (2:ZMod (p^3))^p=2*(1+(p:ZMod (p^3))*Q) ∧ (p:ZMod (p^3))*hSum = -2*((p:ZMod (p^3))*Q) := by
    dsimp only [Q]
    have hpow : (2:ℤ)^p=2*(1+p*q) := by
      calc
        _ = (2:ℤ)^(p-1)*2 := by rw [← pow_succ]; congr 1; omega
        _ = _ := by linarith
    constructor
    · exact_mod_cast congrArg (Int.cast (R:=ZMod (p^3))) hpow
    let F := ratExpression p
    let hrat := ∑ i ∈ range (p-1), (2:ℚ)^(i+1)/(i+1:ℚ)
    have hF : F = hrat+2*q := by
      have hsplit : ∑ i ∈ range p, (2:ℚ)^(i+1)/(i+1:ℚ) = hrat + (2:ℚ)^p/p := by
        dsimp [hrat]
        nth_rw 1 [show p = (p-1)+1 by omega]
        rw [sum_range_succ]
        have he : p-1+1=p := by omega
        rw [he]
        norm_cast
        rw [he]
      change ratExpression p = _
      rw [ratExpression, if_pos hp.pos, hsplit]
      have hcast : (2:ℚ)^p=2*(1+p*q) := by exact_mod_cast hpow
      rw [hcast]
      field_simp; ring
    have hsum : Represents hrat (hSum) := by
      apply resSum
      intro i hi
      have hu : IsUnit ((i+1:ℕ):ZMod (p^3)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp hi; omega))
      simpa [Represents] using frac (2^(i+1)) (i+1) (by omega) _ (ZMod.inv_mul_of_unit _ hu)
    have hrep : Represents F (hSum+2*(q:ZMod (p^3))) := by
      rw [hF]
      simpa [Represents] using resAdd hsum (integer (2*q))
    letI : Fact p.Prime := ⟨hp⟩
    have hz := Int.modEq_zero_iff_dvd.mp (OMA.R_OeisA108866_conjecture_R1.prime_congruence hp3)
    have hy : p^2 ∣ F.num.natAbs := by exact_mod_cast Int.natCast_dvd.mp hz
    have hd := den_unit F ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hy)
    have hzero : (p:ZMod (p^3))*(F.num:ZMod (p^3))=0 := by
      have hdiv : (p^3:ℤ) ∣ p*F.num := by
        simpa [pow_succ,mul_comm] using mul_dvd_mul_left (p:ℤ) hz
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (show ((p^3:ℕ):ℤ) ∣ p*F.num by exact_mod_cast hdiv)
      simpa using h
    apply hd.mul_left_inj.mp
    linear_combination (p:ZMod (p^3))*value_num hrep + hzero
  have hJ := hscalar p hp hp3 q hq
  have hlift : p^3 ∣ ((p:ℚ)*ratExpression (p*m)-ratExpression m).num.natAbs := by
    let P : ZMod (p^3) := p
    let A : ZMod (p^3) := 2^p
    have nil : P^3=0 := by change (p:ZMod (p^3))^3=0; rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    have rep : Represents ((p:ℚ)*ratExpression (p*m)-ratExpression m) (0:ZMod (p^3)) := by
      rw [block_difference p m hp.pos hm]
      rw [← Finset.sum_const_zero (s := range m) (M := ZMod (p^3))]
      apply resSum
      intro u hu
      have hu' : u+1 < p := by have := Finset.mem_range.mp hu; omega
      let s (i : ℕ) : ZMod (p^3) := i+1
      let d (i : ℕ) := u*p+i+1
      let w (i : ℕ) : ZMod (p^3) := (d i : ZMod (p^3))⁻¹
      let c (i : ℕ) : ZMod (p^3) := 2^(i+1)
      let W := ∑ i ∈ range (p-1), c i*w i
      have unit (k : ℕ) (hk : ¬ p ∣ k) : IsUnit (k:ZMod (p^3)) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr hk
      have small (i : ℕ) (hi : i ∈ range (p-1)) : ¬ p ∣ i+1 :=
        Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp hi; omega)
      have big (i : ℕ) (hi : i ∈ range (p-1)) : ¬ p ∣ d i := by
        change ¬ p ∣ u*p+i+1
        rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left p u)]
        exact small i hi
      have hW : Represents (unitsPart p u) W := by
        apply resSum
        intro i hi
        have hw := ZMod.inv_mul_of_unit _ (unit _ (big i hi))
        simpa [Represents,c,w,d] using frac (2^(i+1)) (d i) (by dsimp [d]; omega) (w i) hw
      have e := shift_block (range (p-1)) s (fun i => (s i)⁻¹) w c P (u:ZMod (p^3)) nil
        (fun i hi => by simpa [s] using ZMod.mul_inv_of_unit _ (unit _ (small i hi)))
        (fun i hi => by
          have h : s i+P*u=(d i:ZMod (p^3)) := by dsimp [s,P,d]; push_cast; ring
          rw [h]; exact ZMod.mul_inv_of_unit _ (unit _ (big i hi)))
      change P*W=P*hSum-u*P^2*jSum at e
      have hdiv := unit (u+1) (Nat.not_dvd_of_pos_of_lt (by omega) hu')
      have hh := ZMod.inv_mul_of_unit _ hdiv
      have hi := frac 1 (u+1) (by omega) _ hh
      have b1 := resMul (natural ((2^p)^u)) (resMul (natural p) hW)
      have b2 := resMul (resSub (natural ((2^p)^(u+1)))
        (natural (2^(u+1)))) hi
      have all := resAdd b1 b2
      simp only [Represents,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,one_mul,one_div] at all
      rw [div_eq_mul_inv]
      convert all using 1
      symm
      have hc := block_cancel (p:ZMod (p^3)) Q (hSum) (jSum) u nil hH hJ
      rw [← hA, ← e] at hc
      have ht := unit 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      have hj : IsUnit (u+1:ZMod (p^3)) := by simpa using hdiv
      apply (ht.mul hj).mul_right_inj.mp
      push_cast at hh
      linear_combination hc + (2:ZMod (p^3))*(((2:ZMod (p^3))^p)^(u+1)-2^(u+1))*hh
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (num_zero rep)
    exact_mod_cast (Int.natCast_dvd.mp hz)
  have represents_zero (x : ℚ) (h : p^3 ∣ x.num.natAbs) :
      Represents x (0:ZMod (p^3)) := by
    refine ⟨x.num,x.den,by simpa using den_unit x (dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) h),
      by simpa using Rat.mul_den_eq_num x, ?_⟩
    simp only [zero_mul]
    symm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    exact_mod_cast Int.natCast_dvd.mpr h

  have transfer {x y : ℚ}
      (hlift : p^3 ∣ ((p:ℚ)*y-x).num.natAbs) (hy : p^2 ∣ y.num.natAbs) :
      p^3 ∣ x.num.natAbs := by
    have hpy : Represents ((p:ℚ)*y) (0:ZMod (p^3)) := by
      refine ⟨(p:ℤ)*y.num,y.den,by simpa using den_unit y (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hy), ?_, ?_⟩
      · push_cast; rw [mul_assoc, Rat.mul_den_eq_num]
      · rw [zero_mul]
        symm
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        have hy' : (p^2:ℤ) ∣ y.num := by exact_mod_cast (Int.natCast_dvd.mpr hy)
        exact_mod_cast (by simpa [pow_succ, mul_comm] using mul_dvd_mul_left (p:ℤ) hy' : (p^3:ℤ) ∣ (p:ℤ)*y.num)
    have hr := resSub hpy (represents_zero _ hlift)
    have hx : Represents x (0:ZMod (p^3)) := by simpa [Represents] using hr
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (num_zero hx)
    exact_mod_cast Int.natCast_dvd.mp hz
  exact transfer hlift hy

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1.H2 := by
  intro hscalar hremaining p m hp hm hmp hrem _ hpass
  have h3 : 3 < p := by
    by_contra! h
    have hp2 := hp.two_le
    have he : p = 2 ∨ p = 3 := by omega
    rcases he with rfl|rfl
    · exact hrem.1 (dvd_mul_right _ _)
    · exact hrem.2.1 (dvd_mul_right _ _)
  change (ratExpression (p*m)).num ≡ 0 [ZMOD ((p*m : ℕ)^2:ℤ)] at hpass
  have hd := Int.modEq_zero_iff_dvd.mp hpass
  have hn : (p*m)^2 ∣ (ratExpression (p*m)).num.natAbs := by exact_mod_cast Int.natCast_dvd.mp hd
  have hy : p^2 ∣ (ratExpression (p*m)).num.natAbs :=
    (pow_dvd_pow_of_dvd (dvd_mul_right p m) 2).trans hn
  exact hremaining p m hp hm hmp hrem (cubic_obstruction hp h3 (by omega) hmp hscalar hy) hpass

end OMA.R_OeisA108866_conjecture_R1_H2_R1
