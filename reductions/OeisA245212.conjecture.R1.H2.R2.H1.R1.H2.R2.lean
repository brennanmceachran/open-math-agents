import OMAReductions.R_OeisA245212_conjecture_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @brennanmceachran
/-! Remove a repeated prime from the fourth root. Each fixed cofactor leaves a finite search. -/
namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1_H2_R2
open Finset

/-- Exactly one repeated prime in the fourth root. -/
def H1 : Prop :=
  let A (n : ℕ) := n*n.divisors.card
  let F (n : ℕ) := ∑ d ∈ n.divisors,d*d.divisors.card
  let S (n : ℕ) := ∑ d ∈ n.divisors,d
  let primeCap (b : ℕ) : ℕ :=
    let k := A b/(F b-A b)
    (2^(k+1)-1)*S b+(k*2^(k+1)+1)*F b
  let powerCap (b : ℕ) : ℕ :=
    let k := A b/(F b-A b)
    max ((k*2^(k+1)+1)*F b) ((2^(k+1)-1)*(primeCap b-1)*S b)
  let admissibleRoot (v : ℕ) : Prop :=
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
        (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
      (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16]
  let cofactorTest (u : ℕ) : Prop := ∀ p e k : ℕ,
      p.Prime → Odd p → p.Coprime u → 2≤e → admissibleRoot (p^e*u) →
      let q := p^(e*4)
      let b := u^4
      let P := 2^(k+1)
      q≤powerCap b → 1≤k → k≤A b/(F b-A b) →
      (k*P+1)*F b ≡ (P-1)*(p-1)*S b [MOD q] →
      (P-1)*S q*S b+(k*P+1)*F q*F b ≠ (k+1)*P*A q*A b
  ∀ u : ℕ, 1<u → Odd u → Squarefree u → cofactorTest u

/-- At least two repeated primes in the fourth root. -/
def H2 : Prop :=
  let A (n : ℕ) := n*n.divisors.card
  let F (n : ℕ) := ∑ d ∈ n.divisors,d*d.divisors.card
  let S (n : ℕ) := ∑ d ∈ n.divisors,d
  let primeCap (b : ℕ) : ℕ :=
    let k := A b/(F b-A b)
    (2^(k+1)-1)*S b+(k*2^(k+1)+1)*F b
  let powerCap (b : ℕ) : ℕ :=
    let k := A b/(F b-A b)
    max ((k*2^(k+1)+1)*F b) ((2^(k+1)-1)*(primeCap b-1)*S b)
  let admissibleRoot (v : ℕ) : Prop :=
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
        (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
      (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16]
  let cofactorTest (u : ℕ) : Prop := ∀ p e k : ℕ,
      p.Prime → Odd p → p.Coprime u → 2≤e → admissibleRoot (p^e*u) →
      let q := p^(e*4)
      let b := u^4
      let P := 2^(k+1)
      q≤powerCap b → 1≤k → k≤A b/(F b-A b) →
      (k*P+1)*F b ≡ (P-1)*(p-1)*S b [MOD q] →
      (P-1)*S q*S b+(k*P+1)*F q*F b ≠ (k+1)*P*A q*A b
  ∀ u : ℕ, 1<u → Odd u → ¬Squarefree u → cofactorTest u

set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1.H2 := by
  let A (n : ℕ) := n*n.divisors.card

  let F (n : ℕ) := ∑ d ∈ n.divisors,d*d.divisors.card

  let S (n : ℕ) := ∑ d ∈ n.divisors,d

  have card {p : ℕ} (hp : p.Prime) (e : ℕ) : (p^e).divisors.card=e+1 := by
    simp [Nat.divisors_prime_pow hp]

  have series {p : ℕ} (hp : p.Prime) (e : ℕ) :
      F (p^e) = ∑ i ∈ range (e+1),p^i*(i+1) := by
    simp [F,Nat.sum_divisors_prime_pow hp,card hp]

  have telescope {p : ℕ} (hp : p.Prime) (e : ℕ) :
      (p-1)*(∑ i ∈ range e,p^i*(i+1)) + S (p^e) = A (p^e) := by
    simp only [S,A,card hp,Nat.sum_divisors_prime_pow hp]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ (fun i => p^i*(i+1)),sum_range_succ (fun i => p^i) (e+1),pow_succ]
      have hp' : p-1+1=p := by have := hp.pos; omega
      nlinarith [ih,congrArg (fun t : ℕ => t*(p^e*(e+1))) hp']

  have prime_power {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 0<e) :
      let m := p^e
      let x := A m-S m
      let y := F m-A m
      let k := x/y
      2^(k+1)*(x-k*y) ≠ x+y := by
    dsimp only
    let u := ∑ i ∈ range e,p^i*(i+1)
    have t := telescope hp e
    change (p-1)*u+S (p^e)=A (p^e) at t
    have fx : F (p^e)=u+A (p^e) := by rw [series hp,sum_range_succ]; simp only [A,u,card hp]
    have pos : 0<u := by
      have single := single_le_sum (f:=fun i => p^i*(i+1)) (fun i _ => Nat.zero_le _) (mem_range.mpr he)
      have lower : 1≤u := by simpa [u] using single
      omega
    have y : F (p^e)-A (p^e)=u := by omega
    have x : A (p^e)-S (p^e)=(p-1)*u := by omega
    rw [x,y,Nat.mul_div_cancel _ pos,Nat.sub_self,mul_zero]
    omega

  have weight_mul {u v : ℕ} (cop : u.Coprime v) : F (u*v)=F u*F v := by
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

  have s_le (n : ℕ) : S n≤A n := by
    calc S n ≤ ∑ _∈n.divisors,n := sum_le_sum fun p hp => Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hp).2) (Nat.dvd_of_mem_divisors hp)
         _ = _ := by simp [A,mul_comm]

  have a_le {n : ℕ} (pos : 0<n) : A n≤F n :=
    single_le_sum (f:=fun d => d*d.divisors.card) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ pos.ne')

  have strict {n : ℕ} (big : 1<n) : A n<F n := by
    have self := Nat.mem_divisors_self n (by omega)
    have one : 1∈n.divisors.erase n := mem_erase.mpr ⟨by omega,Nat.one_mem_divisors.mpr (by omega)⟩
    have h := single_le_sum (f:=fun d : ℕ => d*d.divisors.card) (fun _ _ => Nat.zero_le _) one
    simp at h
    simp only [F]; rw [←add_sum_erase _ _ self]
    dsimp [A]
    omega

  have obstruction {p A S F x y k s f : ℕ} (xs : x+S=A) (ya : y+A=F)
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

  have bound {A B G x y k : ℕ} (xp : x≤A*B) (yp : A*(G-B)≤y)
      (ha : 0<A) (hg : B<G) (quo : k=x/y) : k≤B/(G-B) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have lower := Nat.mul_le_mul_left k yp
    have upper : k*y≤A*B := (quo ▸ Nat.div_mul_le_self _ _).trans xp
    apply Nat.le_of_mul_le_mul_left _ ha
    calc A*(k*(G-B)) = k*(A*(G-B)) := by ring
         _ ≤ _ := lower.trans upper

  have residues {p : ℕ} (hp : p.Prime) (e : ℕ) :
      (S (p^e):ZMod p)=1 ∧ (F (p^e):ZMod p)=1 := by
    simp only [S]; rw [Nat.sum_divisors_prime_pow hp,series hp]
    simp [Finset.sum_range_succ',pow_succ,Nat.cast_sum,ZMod.natCast_self]

  have complementary {p e b : ℕ} (hp : p.Prime) (he : e≠0) (co : (p^e).Coprime b) (hb : 1<b)
      (m x y k : ℕ) (hm : m=p^e*b) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y)
      (sol : 2^(k+1)*(x-k*y)=x+y) :
      p ∣ (2^(k+1)-1)*S b+(k*2^(k+1)+1)*F b ∧ k≤A b/(F b-A b) := by
    have pos : 0<p^e := pow_pos hp.pos _
    have posm : 0 < m := by rw [hm]; exact Nat.mul_pos pos (by omega)
    have am : A m=A (p^e)*A b := by rw [hm]; simp only [A,co.card_divisors_mul]; ring
    have fm : F m=F (p^e)*F b := by rw [hm,weight_mul co]
    have sm : S m=S (p^e)*S b := by rw [hm]; exact co.sum_divisors_mul
    have r := residues hp e
    have ya : y+A m=F m := by rw [hy,Nat.sub_add_cancel (a_le posm)]
    constructor
    · apply obstruction (by rw [hx,Nat.sub_add_cancel (s_le m)] : x+S m=A m) ya hk sol
      · simp [A,hm,ZMod.natCast_self,zero_pow he]
      · rw [sm,Nat.cast_mul,r.1,one_mul]
      · rw [fm,Nat.cast_mul,r.2,one_mul]
    · apply bound (A:=A (p^e)) (by rw [hx,←am];omega) _ _ (strict hb) hk
      · have q := Nat.mul_le_mul_right (F b) (a_le pos)
        have hsub := Nat.sub_add_cancel (a_le (by omega : 0<b))
        rw [am,fm] at ya
        nlinarith [congrArg (fun t : ℕ => A (p^e)*t) hsub]
      · simp [A,card hp]; positivity

  have shifts {p : ℕ} (hp : p.Prime) (e : ℕ) :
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
      have h2 : F q=(∑ i ∈ range e,p^i*(i+1))+A q := by dsimp [q]; rw [series hp,sum_range_succ]; simp only [A,card hp]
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

  have full {p e b : ℕ} (hp : p.Prime) (co : (p^e).Coprime b) (hb : 0<b)
      {m x y k : ℕ} (hm : m=p^e*b) (hx : x=A m-S m) (hy : y=F m-A m) (hk : k=x/y)
      (sol : 2^(k+1)*(x-k*y)=x+y) :
      (k*2^(k+1)+1)*F b ≡ (2^(k+1)-1)*(p-1)*S b [MOD p^e] := by
    let q := p^e
    have posm : 0 < m := by rw [hm]; exact Nat.mul_pos (pow_pos hp.pos _) hb
    have az : ((A m:ℕ):ZMod q)=0 := by change (((m*m.divisors.card:ℕ)):ZMod q)=0; have mfac : m=q*b := hm; rw [mfac]; simp only [Nat.cast_mul,ZMod.natCast_self,zero_mul]
    have dvd := obstruction (p:=q) (s:=S m) (f:=F m) (by rw [hx,Nat.sub_add_cancel (s_le m)] : x+S m=A m)
      (by rw [hy,Nat.sub_add_cancel (a_le posm)]) hk sol az rfl rfl
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    have sm : S m=S q*S b := by rw [hm]; exact co.sum_divisors_mul
    have fm : F m=F q*F b := by rw [hm]; exact weight_mul co
    rw [sm,fm] at eq
    push_cast only [Nat.cast_add,Nat.cast_mul] at eq
    change _ ≡ _ [MOD q]
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast only [Nat.cast_add,Nat.cast_mul]
    obtain ⟨first,second⟩ := shifts hp e
    change ((p-1:ℕ):ZMod q)*(S q:ℕ) = -1 at first
    change ((p-1:ℕ):ZMod q)^2*(F q:ℕ)=1 at second
    linear_combination ((p-1:ℕ):ZMod q)^2*eq -
      ((2^(k+1)-1:ℕ):ZMod q)*((p-1:ℕ):ZMod q)*(S b:ℕ)*first -
      ((k:ZMod q)*((2^(k+1):ℕ):ZMod q)+(1:ℕ))*(F b:ℕ)*second

  have triangle (a : ℕ) : (∑ i∈range (4*a+1),((i:ZMod 2)+1))=1 := by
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

  have odd_weight (v : ℕ) : v≠0 → ((F (v^4):ℕ):ZMod 2)=1 := by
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

  let primeCap (b : ℕ) : ℕ :=
    let k := A b/(F b-A b)
    (2^(k+1)-1)*S b+(k*2^(k+1)+1)*F b

  let powerCap (b : ℕ) : ℕ :=
    let k := A b/(F b-A b)
    max ((k*2^(k+1)+1)*F b) ((2^(k+1)-1)*(primeCap b-1)*S b)

  have cap {p e u : ℕ} (hp : p.Prime) (odd : Odd p) (he : e≠0) (co : (p^e).Coprime (u^4))
      (hu : 1<u) {m x y k : ℕ} (hm : m=p^e*u^4) (hx : x=A m-S m) (hy : y=F m-A m)
      (hk : k=x/y) (sol : 2^(k+1)*(x-k*y)=x+y) : p^e≤powerCap (u^4) := by
    let b := u^4
    have hb : 1<b := Nat.one_lt_pow (by decide) hu
    have ⟨dvd,small⟩ := complementary hp he co hb _ _ _ _ hm hx hy hk sol
    have fb : 0<F b := (Nat.zero_le _).trans_lt (strict hb)
    have pp : p≤primeCap b := by
      apply (Nat.le_of_dvd (Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) fb)) dvd).trans
      dsimp [primeCap]
      gcongr <;> first | decide | assumption
    have cong := full hp co (by omega : 0<b) hm hx hy hk sol
    let L := (k*2^(k+1)+1)*F b
    let R := (2^(k+1)-1)*(p-1)*S b
    change L ≡ R [MOD p^e] at cong
    have unequal : L≠R := by
      intro eq
      have z := congrArg (fun n : ℕ => (n:ZMod 2)) eq
      have hF := odd_weight u (by omega)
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

  have split {v : ℕ} (vo : Odd v) (ns : ¬Squarefree v) :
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

  let admissibleRoot (v : ℕ) : Prop :=
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
        (v^2).divisors.card ≡ 1 [MOD 2^s]) ∧
      (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16]

  let cofactorTest (u : ℕ) : Prop := ∀ p e k : ℕ,
      p.Prime → Odd p → p.Coprime u → 2≤e → admissibleRoot (p^e*u) →
      let q := p^(e*4)
      let b := u^4
      let P := 2^(k+1)
      q≤powerCap b → 1≤k → k≤A b/(F b-A b) →
      (k*P+1)*F b ≡ (P-1)*(p-1)*S b [MOD q] →
      (P-1)*S q*S b+(k*P+1)*F q*F b ≠ (k+1)*P*A q*A b

  have linear_test {P k x y a s f : ℕ} (pos : 0<P) (hx : x+s=a) (hy : y+a=f)
      (le : k*y≤x) (sol : P*(x-k*y)=x+y) :
      (P-1)*s+(k*P+1)*f=(k+1)*P*a := by
    have t : P*x=x+y+P*(k*y) := by rw [←sol,←Nat.mul_add,Nat.sub_add_cancel le]
    subst a
    subst f
    have sub : P-1+1=P := by omega
    nlinarith only [t,congrArg (fun z : ℕ => z*s) sub]

  intro first second v vo vb vr hres h16
  let m := v^4
  let x := A m-S m
  let y := F m-A m
  let k := x/y
  simp only [ArithmeticFunction.sigma_one_apply]
  change 1≤k → 2^(k+1)*(x-k*y)≠x+y
  intro start sol
  obtain ⟨p,e,u,hp,op,rep,co,ou,fac⟩ := split vo vr
  let q := p^(e*4)
  let b := u^4
  have hm : m=q*b := by dsimp [m,q,b]; rw [fac,mul_pow,pow_mul]
  have exp : 0<e*4 := by omega
  have hu : 1<u := by
    by_contra h
    have u1 : u=1 := by have := ou.pos; omega
    have mq : m=q := by simpa [b,u1] using hm
    have no := prime_power hp exp
    change 2^((A q-S q)/(F q-A q)+1)*((A q-S q)-(A q-S q)/(F q-A q)*(F q-A q))≠_ at no
    apply no
    simpa only [k,x,y,mq] using sol
  have cp := (co.pow_left (e*4)).pow_right 4
  have big : 1<b := Nat.one_lt_pow (by decide) hu
  have pp : 0 < m := by dsimp [m]; positivity
  have bounded := cap hp op exp.ne' cp hu hm (show x=A m-S m from rfl) (show y=F m-A m from rfl) (show k=x/y from rfl) sol
  have index := (complementary hp exp.ne' cp big _ _ _ _ hm rfl rfl (show k=x/y from rfl) sol).2
  have filt := full hp cp (by omega : 0<b) hm (show x=A m-S m from rfl) (show y=F m-A m from rfl) (show k=x/y from rfl) sol
  have rule : cofactorTest u := by
    by_cases sq : Squarefree u
    · exact first u hu ou sq
    · exact second u hu ou sq
  have av : admissibleRoot (p^e*u) := fac ▸ (⟨hres,h16⟩ : admissibleRoot v)
  apply rule p e k hp op co rep av bounded start index filt
  have r := linear_test (Nat.two_pow_pos (k+1)) (show x+S m=A m from Nat.sub_add_cancel (s_le m))
    (show y+A m=F m from Nat.sub_add_cancel (a_le pp)) (Nat.div_mul_le_self x y) sol
  have am : A m=A q*A b := by
    have cpf : q.Coprime b := cp
    rw [hm]; simp only [A,cpf.card_divisors_mul]; ring
  have fm : F m=F q*F b := by rw [hm,weight_mul cp]
  have sm : S m=S q*S b := by rw [hm]; exact cp.sum_divisors_mul
  simpa only [am,fm,sm,mul_assoc] using r

end OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1_H2_R2
