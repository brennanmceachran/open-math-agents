import OMAReductions.R_oeis_a379724_R1

-- Credit: @brennanmceachran
namespace OMA.R_oeis_a379724_R1_H2_R1

open OMA.S_oeis_a379724 Finset

/-- Divisor constraints on any positive pair with the two target divisor sums. -/
theorem obstruction {k m d e : ℕ} (kp : 0<k) (mp : 0 < m)
    (fk : sigma k=k+m) (fm : sigma m=k) (dk : d∣k) (em : e∣m) :
    (d.abundancyIndex-1)*e.abundancyIndex ≤ 1 := by
  have a := Nat.abundancyIndex_le_of_dvd kp.ne' dk
  have b := Nat.abundancyIndex_le_of_dvd mp.ne' em
  have rate (n : ℕ) : n.abundancyIndex=(sigma n:ℚ)/n := by
    simp [Nat.abundancyIndex,sigma]
  have ma : m.abundancyIndex=(k:ℚ)/m := by rw [rate,fm]
  have ka : k.abundancyIndex=((k:ℚ)+m)/k := by rw [rate,fk,Nat.cast_add]
  have ep : 0 ≤ e.abundancyIndex := by rw [rate]; positivity
  have mp' : (0:ℚ) < m := by exact_mod_cast mp
  have kp' : (0:ℚ)<k := by exact_mod_cast kp
  have hsub : k.abundancyIndex-1=(m:ℚ)/k := by rw [ka]; field_simp; ring
  calc (d.abundancyIndex-1)*e.abundancyIndex ≤ (k.abundancyIndex-1)*e.abundancyIndex :=
           mul_le_mul_of_nonneg_right (sub_le_sub_right a 1) ep
       _ ≤ ((m:ℚ)/k)*(k/m) := by rw [hsub]; exact mul_le_mul_of_nonneg_left (b.trans_eq ma) (by positivity)
       _ = 1 := by field_simp
theorem no_common_four {k m : ℕ} (kp : 0<k) (mp : 0 < m) (fk : sigma k=k+m) (fm : sigma m=k) :
    ¬(4∣k ∧ 4∣m) := by
  rintro ⟨dk,dm⟩
  have h := obstruction kp mp fk fm dk dm
  have impossible : ¬(((4:ℕ).abundancyIndex-1)*(4:ℕ).abundancyIndex ≤ 1) := by norm_num [Nat.abundancyIndex,show (4:ℕ).divisors={1,2,4} by decide +kernel]
  exact impossible h

theorem lt_sigma {m : ℕ} (h : 1 < m) : m<sigma m := by
  have one := single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr h)
  unfold sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- Every candidate k is deficient, so none of its divisors can be perfect or abundant. -/
theorem index_lt_two {k m d : ℕ} (big : 1 < m) (hk : sigma k=k+m) (hm : sigma m=k) (dk : d∣k) :
    d.abundancyIndex<2 := by
  have lt : m<k := (lt_sigma big).trans_eq hm
  have pos : 0<k := by omega
  apply (Nat.abundancyIndex_le_of_dvd pos.ne' dk).trans_lt
  have rate : k.abundancyIndex=(sigma k:ℚ)/k := by simp [Nat.abundancyIndex,sigma]
  rw [rate,hk,Nat.cast_add,div_lt_iff₀ (by exact_mod_cast pos)]
  linarith only [show (m:ℚ)<k by exact_mod_cast lt]
theorem six_excluded {k m : ℕ} (big : 1 < m) (hk : sigma k=k+m) (hm : sigma m=k) : ¬6∣k := by
  intro d
  exact (show ¬(6:ℕ).abundancyIndex<2 by norm_num [Nat.abundancyIndex,show (6:ℕ).divisors={1,2,3,6} by decide +kernel]) (index_lt_two big hk hm d)

/-- If every ordered factorization of a residue consists of distinct additive
opposites, swapping complementary divisors annihilates its divisor sum. -/
theorem paired {q n : ℕ} (r : ZMod q) (hn : (n : ZMod q)=r)
    (pairs : ∀ x y : ZMod q,x*y=r → x+y=0 ∧ x≠y) : q∣sigma n := by
  have info (a : ℕ × ℕ) (ha : a∈n.divisorsAntidiagonal) :
      (a.1:ZMod q)+a.2=0 ∧ (a.1:ZMod q)≠a.2 := by
    apply pairs
    rw [←Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp ha).1,hn]
  apply (ZMod.natCast_eq_zero_iff (sigma n) q).mp
  rw [sigma,Nat.cast_sum,←Nat.sum_divisorsAntidiagonal (fun i _ => (i:ZMod q))]
  apply sum_involution (fun a _ => a.swap)
  · exact fun a ha => (info a ha).1
  · intro a ha _ eq
    exact (info a ha).2 (congrArg (fun v : ℕ × ℕ => (v.1:ZMod q)) eq).symm
  · intro a _
    rfl
  · intro a ha
    exact Nat.swap_mem_divisorsAntidiagonal.mpr ha

theorem three {n : ℕ} (h : n%3=2) : 3∣sigma n := by
  apply paired (2 : ZMod 3) _ (by decide)
  calc (n : ZMod 3) = ((n%3:ℕ):ZMod 3) := by simp
       _ = _ := by rw [h]; rfl

theorem odd_sigma_shape (n : ℕ) : Odd (sigma n) → ∃ u,n=u^2 ∨ n=2*u^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => ⟨0,Or.inl (by decide)⟩
  | prime_pow p a hp =>
    intro h
    by_cases eq : p=2
    · subst p
      obtain he|ho := Nat.even_or_odd a
      · obtain ⟨r,rfl⟩ := he
        exact ⟨2^r,Or.inl (by rw [pow_add]; ring)⟩
      · obtain ⟨r,rfl⟩ := ho
        exact ⟨2^r,Or.inr (by rw [pow_succ,show 2*r=r+r by omega,pow_add]; ring)⟩
    · have po := hp.odd_of_ne_two eq
      have sum_mod (b : ℕ) : (∑ i∈range b,p^i)%2=b%2 := by
        induction b with
        | zero => simp
        | succ b ih =>
          rw [sum_range_succ,Nat.add_mod,ih,Nat.odd_iff.mp (show Odd (p^b) from po.pow)]
          omega
      have g : sigma (p^a) % 2 = (a+1)%2 := by
        unfold sigma
        rw [Nat.sum_divisors_prime_pow hp]
        exact sum_mod _
      have o := Nat.odd_iff.mp h
      have ha : a= a/2+a/2 := by omega
      exact ⟨p^(a/2),Or.inl (by calc p^a = p^(a/2+a/2) := congrArg (fun j => p^j) ha
                                  _ = _ := by rw [pow_add,sq])⟩
  | coprime a b _ _ co ia ib =>
    intro h
    have eq : sigma (a*b)=sigma a*sigma b := co.sum_divisors_mul
    rw [eq,Nat.odd_mul] at h
    obtain ⟨u,hu|hu⟩ := ia h.1 <;> obtain ⟨v,hv|hv⟩ := ib h.2
    · exact ⟨u*v,Or.inl (by rw [hu,hv]; ring)⟩
    · exact ⟨u*v,Or.inr (by rw [hu,hv]; ring)⟩
    · exact ⟨u*v,Or.inr (by rw [hu,hv]; ring)⟩
    · exact ⟨2*u*v,Or.inl (by rw [hu,hv]; ring)⟩

theorem coordinates {k m : ℕ} (big : 1 < m) (fk : sigma k=k+m) (fm : sigma m=k)
    (ek : Even k) (em : Even m) :
    ∃ v w : ℕ,v%6=1 ∧ w%3=1 ∧ k=2*v ∧ m=4*w ∧ 3*sigma v=k+m := by
  obtain ⟨x,hx⟩ := ek
  obtain ⟨y,hy⟩ := em
  have no6 := six_excluded big fk fm
  have no3 : ¬3∣k := by omega
  have double (t : ℕ) (ot : Odd t) : sigma (2*t)=3*sigma t := by
    unfold sigma
    rw [ot.coprime_two_left.sum_divisors_mul,show (∑ d∈(2:ℕ).divisors,d)=3 by decide +kernel]
  have ym : 2*y=m := by omega
  have four : 4∣m := by
    by_contra h
    have oy : Odd y := Nat.odd_iff.mpr (by omega)
    have t := double y oy
    rw [ym,fm] at t
    exact no3 ⟨_,t⟩
  have kp : 0<k := by have := (lt_sigma big).trans_eq fm; omega
  have not4 : ¬4∣k := fun h => no_common_four kp (by omega) fk fm ⟨h,four⟩
  have ox : Odd x := Nat.odd_iff.mpr (by omega)
  have xm : 2*x=k := by omega
  have total := double x ox
  rw [xm,fk] at total
  have not2 : m%3≠2 := fun h => no3 (fm ▸ three h)
  obtain ⟨w,hw⟩ := four
  have sum3 : (k%3 + m%3)%3=0 := by
    rw [←Nat.add_mod,total,Nat.mul_mod]
    simp
  have wk : w%3=m%3 := by rw [hw,Nat.mul_mod]; simp
  have xk : (2*(x%3))%3=k%3 := by rw [←xm,Nat.mul_mod 2 x 3]
  have mk : m%3=1 := by omega
  have k3 : k%3=2 := by omega
  have x3 : x%3=1 := by omega
  have xr : x%6=1 := by
    have hr : x%6%3=x%3 := Nat.mod_mod_of_dvd _ (by decide : 3∣6)
    have ht : x%6%2=x%2 := Nat.mod_mod_of_dvd _ (by decide : 2∣6)
    have par := Nat.odd_iff.mp ox
    omega
  exact ⟨x,w,xr,wk.trans mk,xm.symm,hw,total.symm⟩

/-- Odd values of k force the partner to be a square or twice a square. -/
def H1 : Prop := ∀ c u : ℕ, c ∈ ({1,2} : Finset ℕ) → 1 < c*u^2 →
  Odd (sigma (c*u^2)) → ¬ (c*u^2).Prime →
  sigma (sigma (c*u^2)) ≠ sigma (c*u^2)+c*u^2

/-- With k even and the partner odd, k has square odd part. -/
def H2 : Prop := ∀ c u m : ℕ, c ∈ ({1,2} : Finset ℕ) → Even (c*u^2) →
  Odd m → ¬ m.Prime → sigma (c*u^2)=c*u^2+m → sigma m ≠ c*u^2

/-- The even-even branch becomes simultaneous divisor-sum equations in v and w,
with v congruent to 1 modulo 6 and w congruent to 1 modulo 3. -/
def H3 : Prop := ∀ v w : ℕ, v%6=1 → w%3=1 → sigma (4*w)=2*v →
  3*sigma v ≠ 2*v+4*w

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379724_R1.H2 := by
  intro hs ht he k hk composite sol
  let m := sigma k-k
  change sigma m=k at sol
  change ¬m.Prime at composite
  have fk : sigma k=k+m := by
    have bound := lt_sigma (show 1<k by omega)
    dsimp [m]
    omega
  have big : 1 < m := by
    by_contra h
    have small : m=0 ∨ m=1 := by omega
    rcases small with h|h <;> rw [h] at sol <;> simp [sigma] at sol <;> omega
  have shape (n : ℕ) (o : Odd (sigma n)) : ∃ c∈({1,2}:Finset ℕ),∃ u,n=c*u^2 := by
    obtain ⟨u,h|h⟩ := odd_sigma_shape n o
    · exact ⟨1,by simp,u,by simpa using h⟩
    · exact ⟨2,by simp,u,h⟩
  rcases Nat.even_or_odd k with ek|ok
  · rcases Nat.even_or_odd m with em|om
    · obtain ⟨v,w,hv,hw,kv,mw,eq⟩ := coordinates big fk sol ek em
      rw [kv,mw] at eq
      exact he v w hv hw (by simpa only [←kv,←mw] using sol) eq
    · have o : Odd (sigma k) := by rw [fk]; exact ek.add_odd om
      obtain ⟨c,cm,u,ku⟩ := shape k o
      rw [ku] at ek sol fk
      exact ht c u m cm ek om composite fk sol
  · obtain ⟨c,cm,u,mu⟩ := shape m (by rwa [sol])
    rw [←sol,mu] at fk
    rw [mu] at big composite sol
    exact hs c u cm big (by rwa [sol]) composite fk

end OMA.R_oeis_a379724_R1_H2_R1
