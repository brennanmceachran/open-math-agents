import Mathlib

/-! A245212: bounded search at a fixed cofactor of the fourth root, and excluded cofactor families. Credit @brennanmceachran. -/

namespace DivWeightPower
open Finset

def A (n : ℕ) := n*n.divisors.card
def F (n : ℕ) := ∑ d ∈ n.divisors,d*d.divisors.card
def S (n : ℕ) := ∑ d ∈ n.divisors,d

theorem card {p : ℕ} (hp : p.Prime) (e : ℕ) : (p^e).divisors.card=e+1 := by
  simp [Nat.divisors_prime_pow hp]

theorem series {p : ℕ} (hp : p.Prime) (e : ℕ) :
    F (p^e) = ∑ i ∈ range (e+1),p^i*(i+1) := by
  simp [F,Nat.sum_divisors_prime_pow hp,card hp]

theorem telescope {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*(∑ i ∈ range e,p^i*(i+1)) + S (p^e) = A (p^e) := by
  simp only [S,A,card hp,Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ (fun i => p^i*(i+1)),sum_range_succ (fun i => p^i) (e+1),pow_succ]
    have hp' : p-1+1=p := by have := hp.pos; omega
    nlinarith [ih,congrArg (fun t : ℕ => t*(p^e*(e+1))) hp']

theorem prime_power {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 0<e) :
    let m := p^e
    let x := A m-S m
    let y := F m-A m
    let k := x/y
    2^(k+1)*(x-k*y) ≠ x+y := by
  dsimp only
  let u := ∑ i ∈ range e,p^i*(i+1)
  have t := telescope hp e
  change (p-1)*u+S (p^e)=A (p^e) at t
  have fx : F (p^e)=u+A (p^e) := by rw [series hp,sum_range_succ,A,card hp]
  have pos : 0<u := by
    have single := single_le_sum (f:=fun i => p^i*(i+1)) (fun i _ => Nat.zero_le _) (mem_range.mpr he)
    have lower : 1≤u := by simpa [u] using single
    omega
  have y : F (p^e)-A (p^e)=u := by omega
  have x : A (p^e)-S (p^e)=(p-1)*u := by omega
  rw [x,y,Nat.mul_div_cancel _ pos,Nat.sub_self,mul_zero]
  omega
#print axioms prime_power
end DivWeightPower

namespace DivWeightProduct
open DivWeightPower Finset

theorem weight_mul {u v : ℕ} (cop : u.Coprime v) : F (u*v)=F u*F v := by
  unfold F
  rw [Nat.divisors_mul,Finset.mul_def,Finset.sum_image cop.mul_injOn_divisors]
  rw [sum_product,sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [(cop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hy)).card_divisors_mul]
  ring

theorem s_le (n : ℕ) : S n≤A n := by
  calc S n ≤ ∑ _∈n.divisors,n := sum_le_sum fun p hp => Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hp).2) (Nat.dvd_of_mem_divisors hp)
       _ = _ := by simp [A,mul_comm]

theorem a_le {n : ℕ} (pos : 0<n) : A n≤F n :=
  single_le_sum (f:=fun d => d*d.divisors.card) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ pos.ne')

theorem strict {n : ℕ} (big : 1<n) : A n<F n := by
  have self := Nat.mem_divisors_self n (by omega)
  have one : 1∈n.divisors.erase n := mem_erase.mpr ⟨by omega,Nat.one_mem_divisors.mpr (by omega)⟩
  have h := single_le_sum (f:=fun d : ℕ => d*d.divisors.card) (fun _ _ => Nat.zero_le _) one
  simp at h
  rw [F,←add_sum_erase _ _ self]
  dsimp [A]
  omega
#print axioms weight_mul
end DivWeightProduct

namespace DivWeightLocalMod
open Finset DivWeightPower

theorem residues {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (S (p^e):ZMod p)=1 ∧ (F (p^e):ZMod p)=1 := by
  rw [S,Nat.sum_divisors_prime_pow hp,series hp]
  simp [Finset.sum_range_succ',pow_succ,Nat.cast_sum,ZMod.natCast_self]

end DivWeightLocalMod

namespace DivWeightTest

theorem obstruction {p A S F x y k s f : ℕ} (xs : x+S=A) (ya : y+A=F)
    (quo : k=x/y) (sol : 2^(k+1)*(x-k*y)=x+y)
    (az : (A:ZMod p)=0) (sz : (S:ZMod p)=s) (fz : (F:ZMod p)=f) :
    p ∣ (2^(k+1)-1)*s+(k*2^(k+1)+1)*f := by
  have le : k*y≤x := quo ▸ Nat.div_mul_le_self _ _
  have balance : 2^(k+1)*x = x+y+2^(k+1)*(k*y) := by
    rw [←sol,←Nat.mul_add,Nat.sub_add_cancel le]
  have h := congrArg (fun t : ℕ => (t:ZMod p)) balance
  have u := congrArg (fun t : ℕ => (t:ZMod p)) xs
  have v := congrArg (fun t : ℕ => (t:ZMod p)) ya
  push_cast at h u v
  rw [az,sz] at u
  rw [az,fz,add_zero] at v
  have us : (x:ZMod p) = -s := eq_neg_of_add_eq_zero_left u
  rw [us,v] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 1≤2))]
  linear_combination -h

theorem bound {A B G x y k : ℕ} (xp : x≤A*B) (yp : A*(G-B)≤y)
    (ha : 0<A) (hg : B<G) (quo : k=x/y) : k≤B/(G-B) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have lower := Nat.mul_le_mul_left k yp
  have upper : k*y≤A*B := (quo ▸ Nat.div_mul_le_self _ _).trans xp
  apply Nat.le_of_mul_le_mul_left _ ha
  calc A*(k*(G-B)) = k*(A*(G-B)) := by ring
       _ ≤ _ := lower.trans upper
#print axioms obstruction
#print axioms bound
end DivWeightTest

namespace DivWeightFactor
open DivWeightPower DivWeightProduct

theorem complementary {p e b : ℕ} (hp : p.Prime) (he : e≠0) (co : (p^e).Coprime b) (hb : 1<b)
    (m x y k : ℕ) (hm : m=p^e*b) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y)
    (sol : 2^(k+1)*(x-k*y)=x+y) :
    p ∣ (2^(k+1)-1)*S b+(k*2^(k+1)+1)*F b ∧ k≤A b/(F b-A b) := by
  have pos : 0<p^e := pow_pos hp.pos _
  have posm : 0 < m := by rw [hm]; exact Nat.mul_pos pos (by omega)
  have am : A m=A (p^e)*A b := by rw [hm,A,A,A,co.card_divisors_mul]; ring
  have fm : F m=F (p^e)*F b := by rw [hm,weight_mul co]
  have sm : S m=S (p^e)*S b := by rw [hm]; exact co.sum_divisors_mul
  have r := DivWeightLocalMod.residues hp e
  have ya : y+A m=F m := by rw [hy,Nat.sub_add_cancel (a_le posm)]
  constructor
  · apply DivWeightTest.obstruction (by rw [hx,Nat.sub_add_cancel (s_le m)] : x+S m=A m) ya hk sol
    · simp [A,hm,ZMod.natCast_self,zero_pow he]
    · rw [sm,Nat.cast_mul,r.1,one_mul]
    · rw [fm,Nat.cast_mul,r.2,one_mul]
  · apply DivWeightTest.bound (A:=A (p^e)) (by rw [hx,←am];omega) _ _ (strict hb) hk
    · have q := Nat.mul_le_mul_right (F b) (a_le pos)
      have hsub := Nat.sub_add_cancel (a_le (by omega : 0<b))
      rw [am,fm] at ya
      nlinarith [congrArg (fun t : ℕ => A (p^e)*t) hsub]
    · simp [A,card hp]; positivity
#print axioms complementary
end DivWeightFactor

namespace DivWeightModPower
open DivWeightPower Finset

theorem shifts {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p-1:ℕ):ZMod (p^e))*(S (p^e):ℕ) = -1 ∧
    ((p-1:ℕ):ZMod (p^e))^2*(F (p^e):ℕ)=1 := by
  let q := p^e
  have base : (p-1)*S (p^e)+1=p*p^e := by
    simp only [S,Nat.sum_divisors_prime_pow hp]
    induction e with
    | zero => simp; have := hp.pos; omega
    | succ e ih =>
      rw [sum_range_succ (fun i => p^i) (e+1)]
      have id : p-1+1=p := by have := hp.pos; omega
      nlinarith [congrArg (fun t => t*p^(e+1)) id,ih, pow_succ p e]
  have weighted : (p-1)*F q+S q=p*A q := by
    have h := telescope hp e
    have h2 : F q=(∑ i ∈ range e,p^i*(i+1))+A q := by rw [series hp,sum_range_succ,A,card hp]
    rw [h2]
    change _+S q=A q at h
    have id : p-1+1=p := by have := hp.pos; omega
    nlinarith [congrArg (fun t => t*A q) id]
  change (p-1)*S q+1=p*q at base
  have h := congrArg (fun t : ℕ => (t:ZMod q)) base
  have g := congrArg (fun t : ℕ => (t:ZMod q)) weighted
  have z : (q:ZMod q)=0 := ZMod.natCast_self q
  have az : ((A q:ℕ):ZMod q)=0 := by simp [A,z]
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h g
  rw [z,mul_zero] at h
  rw [az,mul_zero] at g
  change ((p-1:ℕ):ZMod q)*(S q:ℕ) = -1 ∧ ((p-1:ℕ):ZMod q)^2*(F q:ℕ)=1
  constructor
  · linear_combination h
  · linear_combination ((p-1:ℕ):ZMod q)*g-h
#print axioms shifts
end DivWeightModPower

namespace DivWeightCongruence
open DivWeightPower DivWeightProduct

theorem full {p e b : ℕ} (hp : p.Prime) (co : (p^e).Coprime b) (hb : 0<b)
    {m x y k : ℕ} (hm : m=p^e*b) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y)
    (sol : 2^(k+1)*(x-k*y)=x+y) :
    (k*2^(k+1)+1)*F b ≡ (2^(k+1)-1)*(p-1)*S b [MOD p^e] := by
  let q := p^e
  have posm : 0 < m := by rw [hm]; exact Nat.mul_pos (pow_pos hp.pos _) hb
  have az : ((A m:ℕ):ZMod q)=0 := by change (((m*m.divisors.card:ℕ)):ZMod q)=0; have mfac : m=q*b := hm; rw [mfac]; simp only [Nat.cast_mul,ZMod.natCast_self,zero_mul]
  have dvd := DivWeightTest.obstruction (p:=q) (s:=S m) (f:=F m) (by rw [hx,Nat.sub_add_cancel (s_le m)] : x+S m=A m)
    (by rw [hy,Nat.sub_add_cancel (a_le posm)]) hk sol az rfl rfl
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have sm : S m=S q*S b := by rw [hm]; exact co.sum_divisors_mul
  have fm : F m=F q*F b := by rw [hm]; exact weight_mul co
  rw [sm,fm] at eq
  push_cast only [Nat.cast_add,Nat.cast_mul] at eq
  change _ ≡ _ [MOD q]
  rw [←ZMod.natCast_eq_natCast_iff]
  push_cast only [Nat.cast_add,Nat.cast_mul]
  obtain ⟨first,second⟩ := DivWeightModPower.shifts hp e
  change ((p-1:ℕ):ZMod q)*(S q:ℕ) = -1 at first
  change ((p-1:ℕ):ZMod q)^2*(F q:ℕ)=1 at second
  linear_combination ((p-1:ℕ):ZMod q)^2*eq -
    ((2^(k+1)-1:ℕ):ZMod q)*((p-1:ℕ):ZMod q)*(S b:ℕ)*first -
    ((k:ZMod q)*((2^(k+1):ℕ):ZMod q)+(1:ℕ))*(F b:ℕ)*second
#print axioms full
end DivWeightCongruence

namespace DivWeightFourth
open DivWeightPower DivWeightProduct Finset

theorem triangle (a : ℕ) : (∑ i∈range (4*a+1),((i:ZMod 2)+1))=1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    let t := 4*a+1
    change (∑ i∈range t,((i:ZMod 2)+1))=1 at ih
    rw [show 4*(a+1)+1=t+4 by dsimp [t];omega]
    simp only [show t+4=(t+1+1+1)+1 by omega,sum_range_succ]
    push_cast
    rw [show (∑ i∈range t,((i:ZMod 2)+1))=1 from ih]
    generalize (t:ZMod 2)=z
    revert z
    decide

theorem odd_weight (v : ℕ) : v≠0 → ((F (v^4):ℕ):ZMod 2)=1 := by
  induction v using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    intro _
    rw [←pow_mul,series hp,Nat.cast_sum]
    push_cast
    by_cases h : (p:ZMod 2)=0
    · simp [h,Finset.sum_range_succ',pow_succ]
    · have eq : (p:ZMod 2)=1 := (show ∀ z:ZMod 2,z≠0 → z=1 by decide) _ h
      simpa [eq,mul_comm] using triangle e
  | coprime a b _ _ co ia ib =>
    intro nz
    rw [mul_pow,weight_mul ((co.pow_left 4).pow_right 4),Nat.cast_mul,ia (left_ne_zero_of_mul nz),ib (right_ne_zero_of_mul nz),one_mul]
#print axioms odd_weight
end DivWeightFourth

namespace DivWeightFinite
open DivWeightPower DivWeightProduct

def primeCap (b : ℕ) : ℕ :=
  let k := A b/(F b-A b)
  (2^(k+1)-1)*S b+(k*2^(k+1)+1)*F b

def powerCap (b : ℕ) : ℕ :=
  let k := A b/(F b-A b)
  max ((k*2^(k+1)+1)*F b) ((2^(k+1)-1)*(primeCap b-1)*S b)

theorem cap {p e u : ℕ} (hp : p.Prime) (odd : Odd p) (he : e≠0) (co : (p^e).Coprime (u^4))
    (hu : 1<u) {m x y k : ℕ} (hm : m=p^e*u^4) (hx : x=A m-S m) (hy : y=F m-A m)
    (hk : k=x/y) (sol : 2^(k+1)*(x-k*y)=x+y) : p^e≤powerCap (u^4) := by
  let b := u^4
  have hb : 1<b := Nat.one_lt_pow (by decide) hu
  have ⟨dvd,small⟩ := DivWeightFactor.complementary hp he co hb _ _ _ _ hm hx hy hk sol
  have fb : 0<F b := (Nat.zero_le _).trans_lt (strict hb)
  have pp : p≤primeCap b := by
    apply (Nat.le_of_dvd (by positivity) dvd).trans
    dsimp [primeCap]
    gcongr <;> first | decide | assumption
  have cong := DivWeightCongruence.full hp co (by omega : 0<b) hm hx hy hk sol
  let L := (k*2^(k+1)+1)*F b
  let R := (2^(k+1)-1)*(p-1)*S b
  change L ≡ R [MOD p^e] at cong
  have unequal : L≠R := by
    intro eq
    have z := congrArg (fun n : ℕ => (n:ZMod 2)) eq
    have hF := DivWeightFourth.odd_weight u (by omega)
    have half : (p-1)%2=0 := by have := Nat.odd_iff.mp odd;omega
    have even : ((p-1:ℕ):ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    dsimp [L,R,b] at z
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at z
    rw [hF,even] at z
    simp [show (2:ZMod 2)=0 by decide] at z
  have cut : p^e ≤ max L R := by
    by_contra h
    exact unequal (cong.eq_of_lt_of_lt (by omega) (by omega))
  apply cut.trans
  dsimp [L,R,powerCap]
  apply max_le_max
  · gcongr <;> first | decide | assumption
  · gcongr <;> first | decide | assumption
#print axioms cap
end DivWeightFinite

namespace DivWeightCutoff

theorem cutoff {p K k B s f : ℕ} (kp : k≤K) (pq : 0<p)
    (low : (K*2^(K+1)+1)*f≤B^4) (up : (2^(K+1)-1)*s≤B^3)
    (diff : (k*2^(k+1)+1)*f≠(2^(k+1)-1)*(p-1)*s)
    (cong : (k*2^(k+1)+1)*f ≡ (2^(k+1)-1)*(p-1)*s [MOD p^4]) : p≤B := by
  by_contra! big
  have inc : B^4<p^4 := Nat.pow_lt_pow_left big (by decide)
  have hL : (k*2^(k+1)+1)*f ≤ (K*2^(K+1)+1)*f := by gcongr <;> first | decide | assumption
  have h1 : (2^(k+1)-1)*s ≤ (2^(K+1)-1)*s := by gcongr <;> first | decide | assumption
  have hR : (2^(k+1)-1)*(p-1)*s < p^4 := calc
    _ = ((2^(k+1)-1)*s)*(p-1) := by ring
    _ ≤ B^3*(p-1) := Nat.mul_le_mul_right _ (h1.trans up)
    _ ≤ B^3*p := Nat.mul_le_mul_left _ (by omega)
    _ < p^3*p := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left big (by decide)) pq
    _ = _ := by ring
  exact diff (cong.eq_of_lt_of_lt ((hL.trans low).trans_lt inc) hR)
#print axioms cutoff
end DivWeightCutoff

namespace DivWeightCertificate
open DivWeightPower

def Checked (u s f B K : ℕ) : Prop := ∀ p : Fin (B+1),∀ k : Fin (K+1),
  (p:ℕ).Prime → Odd (p:ℕ) → (p:ℕ).Coprime u → 1≤(k:ℕ) →
  ¬(((k:ℕ)*2^((k:ℕ)+1)+1)*f ≡ (2^((k:ℕ)+1)-1)*((p:ℕ)-1)*s [MOD (p:ℕ)^4])

theorem reject {u s f B K p e : ℕ} (hu : 1<u) (sf : S (u^4)=s) (ff : F (u^4)=f)
    (ofact : Odd f) (ub : A (u^4)/(F (u^4)-A (u^4))≤K)
    (l : (K*2^(K+1)+1)*f≤B^4) (r : (2^(K+1)-1)*s≤B^3) (checker : Checked u s f B K)
    (hp : p.Prime) (op : Odd p) (co : p.Coprime u) (he : 4≤e)
    {m x y k : ℕ} (hm : m=p^e*u^4) (hx : x=A m-S m) (hy : y=F m-A m)
    (hk : k=x/y) (start : 1≤k) (sol : 2^(k+1)*(x-k*y)=x+y) : False := by
  have big : 1<u^4 := Nat.one_lt_pow (by decide) hu
  have cp := (co.pow_left e).pow_right 4
  have small := (DivWeightFactor.complementary hp (by omega) cp big _ _ _ _ hm hx hy hk sol).2.trans ub
  have eq := (DivWeightCongruence.full hp cp (by omega) hm hx hy hk sol).of_dvd (pow_dvd_pow p he)
  rw [sf,ff] at eq
  have diff : (k*2^(k+1)+1)*f ≠ (2^(k+1)-1)*(p-1)*s := by
    intro h
    have even : Even (p-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp op; omega)
    have eP : Even (2^(k+1)) := by rw [pow_succ]; exact ⟨2^k,by omega⟩
    have a := ((eP.mul_left k).add_one).mul ofact
    have z := (even.mul_left (2^(k+1)-1)).mul_right s
    exact (Nat.not_odd_iff_even.mpr z) (h ▸ a)
  have bound := DivWeightCutoff.cutoff small hp.pos l r diff eq
  exact checker ⟨p,by omega⟩ ⟨k,by omega⟩ hp op co start eq
#print axioms reject
end DivWeightCertificate

namespace DivWeightConstants
open DivWeightPower Finset

theorem table3 : A (3^4)=405 ∧ S (3^4)=121 ∧ F (3^4)=547 := by
  have prime : Nat.Prime 3 := by decide
  change A (3^4)=_ ∧ S (3^4)=_ ∧ F (3^4)=_
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

theorem table5 : A (5^4)=3125 ∧ S (5^4)=781 ∧ F (5^4)=3711 := by
  have prime : Nat.Prime 5 := by decide
  change A (5^4)=_ ∧ S (5^4)=_ ∧ F (5^4)=_
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

theorem table7 : A (7^4)=12005 ∧ S (7^4)=2801 ∧ F (7^4)=13539 := by
  have prime : Nat.Prime 7 := by decide
  change A (7^4)=_ ∧ S (7^4)=_ ∧ F (7^4)=_
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

theorem table9 : A (9^4)=59049 ∧ S (9^4)=9841 ∧ F (9^4)=83653 := by
  have prime : Nat.Prime 3 := by decide
  rw [show (9:ℕ)^4=3^8 by norm_num]
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

theorem table13 : A (13^4)=142805 ∧ S (13^4)=30941 ∧ F (13^4)=152127 := by
  have prime : Nat.Prime 13 := by decide
  change A (13^4)=_ ∧ S (13^4)=_ ∧ F (13^4)=_
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

theorem table25 : A (25^4)=3515625 ∧ S (25^4)=488281 ∧ F (25^4)=4272461 := by
  have prime : Nat.Prime 5 := by decide
  rw [show (25:ℕ)^4=5^8 by norm_num]
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

theorem table27 : A (27^4)=6908733 ∧ S (27^4)=797161 ∧ F (27^4)=9964519 := by
  have prime : Nat.Prime 3 := by decide
  rw [show (27:ℕ)^4=3^12 by norm_num]
  rw [series prime,A,card prime,S,Nat.sum_divisors_prime_pow prime]
  decide +kernel

end DivWeightConstants

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace DivWeightExamples
open DivWeightCertificate DivWeightPower

theorem cofactor3 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 3) (he : 4≤e)
    (hm : m=p^e*3^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table3
  apply reject (B:=10) (K:=2) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor3

theorem cofactor5 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 5) (he : 4≤e)
    (hm : m=p^e*5^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table5
  apply reject (B:=37) (K:=5) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor5

theorem cofactor7 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 7) (he : 4≤e)
    (hm : m=p^e*7^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table7
  apply reject (B:=90) (K:=7) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor7

theorem cofactor9 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 9) (he : 4≤e)
    (hm : m=p^e*9^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table9
  apply reject (B:=41) (K:=2) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor9

theorem cofactor13 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 13) (he : 4≤e)
    (hm : m=p^e*13^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table13
  apply reject (B:=1266) (K:=15) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor13

theorem cofactor25 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 25) (he : 4≤e)
    (hm : m=p^e*25^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table25
  apply reject (B:=248) (K:=4) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor25

theorem cofactor27 {p e m x y k : ℕ} (hp : p.Prime) (op : Odd p) (co : p.Coprime 27) (he : 4≤e)
    (hm : m=p^e*27^4) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y) (start : 1≤k) :
    2^(k+1)*(x-k*y)≠x+y := by
  obtain ⟨av,sv,fv⟩ := DivWeightConstants.table27
  apply reject (B:=178) (K:=2) (by decide) sv fv (by decide)
    (by rw [av,fv] <;> decide) (by decide) (by decide) _ hp op co he hm hx hy hk start
  unfold Checked
  decide +kernel
#print axioms cofactor27

end DivWeightExamples

namespace DivWeightRepeated

theorem split {v : ℕ} (vo : Odd v) (ns : ¬Squarefree v) :
    ∃ p e u : ℕ,p.Prime ∧ Odd p ∧ 2≤e ∧ p.Coprime u ∧ Odd u ∧ v=p^e*u := by
  have nz := vo.pos.ne'
  rw [Nat.squarefree_iff_factorization_le_one nz] at ns
  push_neg at ns
  obtain ⟨p,big⟩ := ns
  have hp : p.Prime := by
    by_contra bad
    have := Nat.factorization_eq_zero_of_not_prime v bad
    omega
  let e := v.factorization p
  let u := ordCompl[p] v
  have eq : v=p^e*u := (Nat.ordProj_mul_ordCompl_eq_self v p).symm
  rw [eq,Nat.odd_mul] at vo
  have op : Odd p := by
    by_contra bad
    obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp bad
    have pos : 0<e := by dsimp [e];omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have o := vo.1
    rw [hj,pow_succ,Nat.odd_mul] at o
    exact bad o.2
  exact ⟨p,e,u,hp,op,big,Nat.coprime_ordCompl hp nz,vo.2,eq⟩
#print axioms split
end DivWeightRepeated
