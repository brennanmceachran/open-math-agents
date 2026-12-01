import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-! Odd binary exponents of unitary perfect numbers: the valuation at three and a parity constraint. Credit @brennanmceachran. -/


namespace UnitaryThreeLocal

theorem divides_iff (p e : ℕ) : 3 ∣ 1+p^e ↔ p%3=2 ∧ Odd e := by
  have hs : (p:ZMod 3) = ((p%3:ℕ):ZMod 3) := by simp
  rw [←ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,Nat.cast_pow]
  rcases Nat.even_or_odd e with even|odd
  · obtain ⟨t,ht⟩ := even
    have no : ∀ z:ZMod 3,1+z*z≠0 := by decide
    rw [ht,pow_add]
    simp [no,show ¬Odd (t+t) by exact Nat.not_odd_iff_even.mpr ⟨t,rfl⟩]
  · have pos := odd.pos
    have opt : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    rcases opt with h|h|h
    · rw [h] at hs
      simp [hs,h,zero_pow pos.ne']
    · rw [h] at hs
      simp [hs,h]
      decide
    · rw [h] at hs
      have neg : (p:ZMod 3) = -1 := hs.trans (by decide)
      simp [neg,odd.neg_one_pow,h,odd]

theorem local_weight (p e : ℕ) :
    (1+p^e).factorization 3 =
    if p%3=2 ∧ Odd e then (p+1).factorization 3 + e.factorization 3 else 0 := by
  have prime : Nat.Prime 3 := by decide
  letI : Fact (Nat.Prime 3) := ⟨prime⟩
  split_ifs with h
  · have l := padicValNat.pow_add_pow (p:=3) (x:=p) (y:=1) (by decide : Odd 3)
          (by omega : 3 ∣ p+1) (by omega : ¬3 ∣ p) h.2
    simpa [Nat.factorization_def _ prime,add_comm] using l
  · exact Nat.factorization_eq_zero_of_not_dvd (mt (divides_iff p e).mp h)
#print axioms local_weight
end UnitaryThreeLocal

namespace UnitaryThreeLedger
open Finset

def contributing (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => p%3=2 ∧ Odd (n.factorization p))

theorem balance {n : ℕ} (hn : n≠0) (odd : Odd (n.factorization 2))
    (prod : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    n.factorization 3 = 1+(n.factorization 2).factorization 3 +
      ∑ p ∈ contributing n, ((p+1).factorization 3+(n.factorization p).factorization 3) := by
  have two : 2∈n.primeFactors := by
    by_contra h
    have h0 : n.factorization 2=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩)
    have := odd.pos
    omega
  have eq := congrArg (fun t : ℕ => t.factorization 3) prod
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 3 = (2*n).factorization 3 at eq
  rw [Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors) => by positivity : ∀ p∈n.primeFactors, 1+p^n.factorization p≠0)] at eq
  simp only [
    Nat.factorization_mul (by decide : 2≠0) hn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2), zero_add] at eq
  rw [←Finset.add_sum_erase _ _ two] at eq
  rw [←eq,UnitaryThreeLocal.local_weight 2,if_pos ⟨by decide,odd⟩]
  simp only [show (2+1:ℕ).factorization 3=1 from (by decide : Nat.Prime 3).factorization_self]
  rw [contributing,Finset.sum_filter]
  simp only [UnitaryThreeLocal.local_weight]

theorem count_bound {n : ℕ} (hn : n≠0) (odd : Odd (n.factorization 2))
    (prod : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    1+(n.factorization 2).factorization 3+(contributing n).card ≤ n.factorization 3 := by
  rw [balance hn odd prod]
  gcongr
  calc (contributing n).card = ∑ _ ∈ contributing n, 1 := by simp
       _ ≤ _ := Finset.sum_le_sum fun p hp => by
         have h := (Finset.mem_filter.mp hp).2.1
         have := (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega : p+1≠0) (by omega : 3∣p+1)
         omega
#print axioms balance
#print axioms count_bound
end UnitaryThreeLedger


namespace UnitaryThreeParity
open Finset

/-- Cancel the single factor of three before reducing the unitary identity modulo three. -/
theorem sign {a z : ℕ} (odd : Odd a) (binary : 1+2^a=3*z)
    (T : Finset ℕ) (x : ℕ → ℕ) (res : ∀ p ∈ T, (x p : ZMod 3)=1)
    (eq : (1+2^a)*4*(∏ p ∈ T, (1+x p))=2*(2^a*3*(∏ p ∈ T,x p))) :
    (z : ZMod 3) * (-1) ^ T.card = 1 := by
  rw [binary] at eq
  have cancel : z*4*(∏ p ∈ T,(1+x p))=2*2^a*(∏ p ∈ T,x p) := by nlinarith [eq]
  have lifts := congrArg (fun t : ℕ => (t : ZMod 3)) cancel
  push_cast at lifts
  have P : (∏ p ∈ T,(x p:ZMod 3))=1 := prod_eq_one res
  have S : (∏ p ∈ T,(1+(x p:ZMod 3)))=(-1)^T.card := by
    calc _ = ∏ _ ∈ T,(-1:ZMod 3) := prod_congr rfl fun p hp => by rw [res p hp]; decide
         _ = _ := by simp
  rw [P,S,show (2:ZMod 3)=-1 by decide,odd.neg_one_pow,show (4:ZMod 3)=1 by decide] at lifts
  simpa using lifts
#print axioms sign
end UnitaryThreeParity

namespace UnitaryThreeExact
open OMA.R_Erdos1052_erdos_1052_R1 UnitaryThreeLedger Finset

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : Odd (padicValNat 2 n)) :
    n.factorization 3 = 1+(padicValNat 2 n).factorization 3+
      ∑ p ∈ contributing n, ((p+1).factorization 3+(n.factorization p).factorization 3) := by
  rw [←Nat.factorization_def n Nat.prime_two] at *
  exact UnitaryThreeLedger.balance hn.2.ne' h (prod_eq_two_mul hn)

theorem sign {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : Odd (n.factorization 2))
    (one : n.factorization 3=1) :
    (((1+2^(n.factorization 2))/3 : ℕ) : ZMod 3) *
      (-1)^((n.primeFactors.erase 2).erase 3).card=1 := by
  have count := count_bound hn.2.ne' h (prod_eq_two_mul hn)
  have empty : contributing n=∅ := Finset.card_eq_zero.mp (by omega)
  have mem2 : 2∈n.primeFactors := by
    by_contra h2
    have : n.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (fun dv => h2 (Nat.mem_primeFactors.mpr ⟨by decide,dv,hn.2.ne'⟩))
    have := h.pos
    omega
  have mem3 : 3∈n.primeFactors.erase 2 := by
    refine mem_erase.mpr ⟨by decide,?_⟩
    by_contra h3
    have : n.factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun dv => h3 (Nat.mem_primeFactors.mpr ⟨by decide,dv,hn.2.ne'⟩))
    omega
  let T := (n.primeFactors.erase 2).erase 3
  let x (p : ℕ) := p^(n.factorization p)
  have split (f : ℕ → ℕ) : (∏ p ∈ n.primeFactors,f p)=f 2*f 3*(∏ p ∈ T,f p) := by
    rw [←mul_prod_erase _ _ mem2,←mul_prod_erase _ _ mem3,mul_assoc]
  have np : x 2*x 3*(∏ p ∈ T,x p)=n :=
    (split x).symm.trans (prod_primeFactors_pow_self hn.2.ne')
  have id : (1+x 2)*(1+x 3)*(∏ p ∈ T,(1+x p))=2*(x 2*x 3*(∏ p ∈ T,x p)) :=
    ((split (fun p => 1+x p)).symm.trans (prod_eq_two_mul hn)).trans (congrArg (2*·) np.symm)
  have x3 : x 3=3 := by simp [x,one]
  simp only [x3] at id
  have three := (UnitaryThreeLocal.divides_iff 2 (n.factorization 2)).mpr ⟨by decide,h⟩
  apply UnitaryThreeParity.sign h (Nat.mul_div_cancel' three).symm T x _ id
  intro p hp
  have ep := (mem_erase.mp hp).2
  have non : ¬(p%3=2 ∧ Odd (n.factorization p)) := by
    intro cond
    have mem : p∈contributing n := mem_filter.mpr ⟨ep,cond⟩
    simp [empty] at mem
  have no := mt (UnitaryThreeLocal.divides_iff p (n.factorization p)).mp non
  have pp := Nat.prime_of_mem_primeFactors (mem_erase.mp ep).2
  have nd : ¬3∣p := by
    intro div
    rcases (Nat.dvd_prime pp).mp div with bad|eq
    · omega
    · exact (mem_erase.mp hp).1 eq.symm
  have nz : (p:ZMod 3)≠0 := fun eq => nd ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have nx : ((x p:ℕ):ZMod 3)≠0 := by simpa [x] using pow_ne_zero (n.factorization p) nz
  have ny : 1+((x p:ℕ):ZMod 3)≠0 := by
    intro hy
    apply no
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [x] using hy)
  exact (show ∀ z:ZMod 3,z≠0 → 1+z≠0 → z=1 by decide) _ nx ny
#print axioms balance
#print axioms sign
end UnitaryThreeExact


namespace UnitaryThreeModSix

theorem residue (a : ℕ) : (2^a:ℕ)%9=(2^(a%6):ℕ)%9 := by
  have e : (2:ZMod 9)^a=2^(a%6) := calc
    (2:ZMod 9)^a = (2:ZMod 9)^(a%6+6*(a/6)) := by rw [Nat.mod_add_div]
    _ = (2:ZMod 9)^(a%6) := by rw [pow_add,pow_mul,show (2:ZMod 9)^6=1 by decide]; simp
  simpa only [←Nat.cast_ofNat (R := ZMod 9) (n:=2),←Nat.cast_pow,ZMod.val_natCast] using congrArg ZMod.val e

theorem parity {a j : ℕ} (h : (((1+2^a)/3:ℕ):ZMod 3)*(-1)^j=1) :
    (a%6=1 → Even j) ∧ (a%6=5 → Odd j) := by
  have r := residue a
  have coeff : (((1+2^a)/3:ℕ):ZMod 3)=((((1+2^a)/3)%3:ℕ):ZMod 3) := by simp
  constructor
  · intro ha
    rw [ha] at r
    norm_num at r
    rw [coeff,show (1+2^a)/3%3=1 by omega] at h
    rcases Nat.even_or_odd j with e|o
    · exact e
    · rw [o.neg_one_pow] at h
      contradiction
  · intro ha
    rw [ha] at r
    norm_num at r
    rw [coeff,show (1+2^a)/3%3=2 by omega] at h
    rcases Nat.even_or_odd j with e|o
    · rw [e.neg_one_pow] at h
      contradiction
    · exact o
#print axioms parity
end UnitaryThreeModSix

namespace UnitaryThreeExact

/-- With a single factor of three the binary exponent determines the parity of the
number of prime divisors other than two and three. -/
theorem count_parity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : Odd (n.factorization 2))
    (one : n.factorization 3=1) :
    let j := ((n.primeFactors.erase 2).erase 3).card
    (n.factorization 2%6=1 → Even j) ∧ (n.factorization 2%6=5 → Odd j) :=
  UnitaryThreeModSix.parity (sign hn h one)

#print axioms count_parity
end UnitaryThreeExact
