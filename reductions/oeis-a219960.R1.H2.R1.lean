import OMAReductions.R_oeis_a219960_R1
import Mathlib

/-! A nondecreasing step with ceiling c has square gap c+j. Near the diagonal,
even j admits a two-step descent and odd j admits a three-step descent.
The two remaining subgoals allow either a repeated iterate or a smaller value. -/
namespace CeilOrbitBands
open OMA.S_oeis_a219960
theorem band {c n : ℕ} (lo : c^2<n) (hi : n≤(c+1)^2) : csqrt n=c+1 := by
  by_cases eq : n=(c+1)^2
  · subst n
    simp [csqrt,Nat.sqrt_eq',pow_two]
  · have root : n.sqrt=c := (Nat.eq_sqrt'.mpr ⟨lo.le,lt_of_le_of_ne hi eq⟩).symm
    rw [csqrt,root,if_neg (by nlinarith)]
theorem step {c n d : ℕ} (lo : c^2<n) (gap : n+d=(c+1)^2) : g n=(c+1)*d := by
  rw [g,band lo (by omega)]
  congr 1
  omega
end CeilOrbitBands

namespace CeilOrbitAcceleration
open OMA.S_oeis_a219960

theorem gap {a n d : ℕ} (pos : 0<a) (hd : d+1<2*a) (sum : n+d=a^2) :
    g n=a*d := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply CeilOrbitBands.step _ sum
  nlinarith

theorem evenProduct {c h : ℕ} (pos : 0<c) (small : h^2+1<2*(c+h)) :
    g (c*(c+2*h))=(c+h)*h^2 :=
  gap (by omega) small (by ring)

theorem oddProduct {c h : ℕ} (small : h^2<c) :
    g (c*(c+2*h+1))=(c+h+1)*((c+h+1)+h*(h+1)) := by
  apply gap (by omega) _ (by ring)
  nlinarith

theorem evenSteps {n c h : ℕ} (eq : n+(c+2*h)=c^2) (band : c+2*h+1<2*c)
    (small : h^2+1<2*(c+h)) : g (g n)=(c+h)*h^2 := by
  rw [gap (by omega) band eq,evenProduct (by omega) small]

theorem oddSteps {n c h t : ℕ} (eq : n+(c+2*h+1)=c^2) (band : c+2*h+2<2*c)
    (small : h^2<c) (half : h*(h+1)=2*t)
    (next : t^2+1<2*(c+h+1+t)) : g (g (g n))=(c+h+1+t)*t^2 := by
  rw [gap (by omega) band eq,oddProduct small,half,evenProduct (by omega) next]
end CeilOrbitAcceleration

namespace CeilOrbitDescent
open OMA.S_oeis_a219960 CeilOrbitAcceleration

/-- A later value R*z lies below the original input throughout this band. -/
theorem drop {n c j R z : ℕ} (eq : n+(c+j)=c^2) (band : c+j+1<2*c)
    (big : 4<c) (width : R≤2*c) (small : 4*z≤c) : R*z<n := by
  have budget := Nat.mul_le_mul width small
  nlinarith [show 4*c<c^2 by nlinarith [Nat.mul_lt_mul_of_pos_right big (by omega : 0<c)]]

theorem even_drop {n c h : ℕ} (eq : n+(c+2*h)=c^2) (band : c+2*h+1<2*c)
    (big : 4<c) (small : 4*h^2≤c) : g (g n)<n := by
  rw [evenSteps eq band (by omega)]
  exact drop eq band big (by omega) small

theorem odd_drop {n c h t : ℕ} (eq : n+(c+2*h+1)=c^2) (band : c+2*h+2<2*c)
    (big : 4<c) (half : h*(h+1)=2*t) (small : 4*t^2≤c) : g (g (g n))<n := by
  have tt : t≤t^2 := by simpa [pow_two] using Nat.le_mul_self t
  have hs : h^2<c := by nlinarith
  have width : c+h+1+t≤2*c := by omega
  rw [oddSteps eq band hs half (by omega)]
  exact drop (j:=2*h+1) (by omega) (by omega) big width small
end CeilOrbitDescent

namespace CeilOrbitCoordinates
open OMA.S_oeis_a219960

/-- A nondecreasing first step has a uniquely determined excess above c in its gap. -/
theorem growing {n : ℕ} (pos : 0<n) (growth : n≤g n) :
    ∃ c j : ℕ, c=csqrt n ∧ n+(c+j)=c^2 ∧ c+j+1<2*c := by
  let c := csqrt n
  have ht : (c-1)^2<n ∧ n≤c^2 := by
    dsimp [c,csqrt]
    split_ifs with sq
    · obtain ⟨r,hr⟩ : ∃ r,n.sqrt=r+1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        intro z
        rw [z] at sq
        omega
      rw [hr] at sq ⊢
      simp only [Nat.add_sub_cancel] 
      constructor <;> nlinarith
    · have a := Nat.sqrt_le n
      have z := Nat.lt_succ_sqrt' n
      simp only [Nat.add_sub_cancel]
      constructor
      · nlinarith [lt_of_le_of_ne a sq]
      · exact z.le
  let d := c^2-n
  have eq : n+d=c^2 := by dsimp [d];omega
  have gg : g n=c*d := rfl
  have cp : 0<c := by by_contra! h; have := ht.2; rw [show c=0 by omega] at this; simp_all
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero cp.ne'
  have w : d+1<2*c := by
    have lo := ht.1
    rw [hr] at lo eq ⊢
    simp at lo
    nlinarith
  have cd : c≤d := by
    by_contra! h
    have bound := Nat.mul_le_mul_left c (show d≤c-1 by omega)
    have identity : c*(c-1)+c=c^2 := by rw [hr]; simp;ring
    rw [gg] at growth
    nlinarith
  exact ⟨c,d-c,rfl,by omega,by omega⟩
end CeilOrbitCoordinates

namespace CeilOrbitReturn
open Function

/-- A finite prefix preserves boundedness of the tail. -/
theorem prepend {g : ℕ → ℕ} {n t : ℕ} (h : (∃ B : ℕ, ∀ k : ℕ, g^[k] (g^[t] n)≤B)) : (∃ B : ℕ, ∀ k : ℕ, g^[k] n≤B) := by
  obtain ⟨B,bnd⟩ := h
  let C := (Finset.range t).sup (fun i => g^[i] n)
  refine ⟨max B C,fun k => ?_⟩
  by_cases lt : k<t
  · exact le_trans (Finset.le_sup (f:=fun i => g^[i] n) (Finset.mem_range.mpr lt)) (le_max_right ..)
  · obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (by omega : t≤k)
    rw [eq,Nat.add_comm,Function.iterate_add_apply]
    exact (bnd j).trans (le_max_left ..)

theorem periodic {g : ℕ → ℕ} {n t : ℕ} (pos : 0<t) (rep : g^[t] n=n) : (∃ B : ℕ, ∀ k : ℕ, g^[k] n≤B) := by
  refine ⟨(Finset.range t).sup (fun i => g^[i] n),fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases lt : k<t
    · exact Finset.le_sup (f:=fun i => g^[i] n) (Finset.mem_range.mpr lt)
    · obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (by omega : t≤k)
      have prev := ih j (by omega)
      rw [eq,Nat.add_comm,Function.iterate_add_apply,rep]
      exact prev

theorem all {g : ℕ → ℕ} (localStep : ∀ n, ((∃ i j : ℕ, i<j ∧ g^[i] n=g^[j] n) ∨ ∃ k : ℕ, g^[k] n<n)) : ∀ n,(∃ B : ℕ, ∀ k : ℕ, g^[k] n≤B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases localStep n with ⟨i,j,lt,r⟩|⟨k,hk⟩
    · obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le lt.le
      rw [eq,Nat.add_comm,Function.iterate_add_apply] at r
      exact prepend (periodic (by omega : 0<t) r.symm)
    · exact prepend (ih _ hk)
end CeilOrbitReturn

namespace CeilOrbitSeeds
open OMA.S_oeis_a219960

set_option maxRecDepth 10000 in
theorem low : ∀ i : Fin 101, g^[10] i.val=0 := by decide +kernel

end CeilOrbitSeeds

namespace CeilOrbitClassification
open OMA.S_oeis_a219960 CeilOrbitReturn

theorem classify
    (ev : ∀ n c h : ℕ, 100<n → n+(c+2*h)=c^2 → c+2*h+1<2*c →
        c<4*h^2 → ((∃ i j : ℕ, i<j ∧ g^[i] n=g^[j] n) ∨ ∃ k : ℕ, g^[k] n<n))
    (od : ∀ n c h t : ℕ, 100<n → n+(c+2*h+1)=c^2 → c+2*h+2<2*c →
        h*(h+1)=2*t → c<4*t^2 → ((∃ i j : ℕ, i<j ∧ g^[i] n=g^[j] n) ∨ ∃ k : ℕ, g^[k] n<n)) :
    ∀ n,(∃ B : ℕ, ∀ k : ℕ, g^[k] n≤B) := by
  apply CeilOrbitReturn.all
  intro n
  by_cases low : n≤100
  · have x := CeilOrbitSeeds.low ⟨n,by omega⟩
    change g^[10] n=0 at x
    left
    refine ⟨10,11,by decide,?_⟩
    rw [Function.iterate_succ_apply' g 10,x]
    rfl
  by_cases down : g n<n
  · exact Or.inr ⟨1,by simpa using down⟩
  obtain ⟨c,j,_,eq,band⟩ := CeilOrbitCoordinates.growing (by omega : 0<n) (by omega)
  have big : 4<c := by
    by_contra! small
    have bound := Nat.pow_le_pow_left small 2
    norm_num at bound
    omega
  rcases Nat.even_or_odd j with ⟨h,hj⟩|⟨h,hj⟩
  · have je : j=2*h := by omega
    rw [je] at eq band
    by_cases small : 4*h^2≤c
    · exact Or.inr ⟨2,CeilOrbitDescent.even_drop eq band big small⟩
    · exact ev n c h (by omega) eq band (by omega)
  · have jo : j=2*h+1 := by omega
    rw [jo] at eq band
    obtain ⟨t,ht⟩ := Nat.even_mul_succ_self h
    have half : h*(h+1)=2*t := by omega
    have eq' : n+(c+2*h+1)=c^2 := by omega
    have band' : c+2*h+2<2*c := by omega
    by_cases small : 4*t^2≤c
    · exact Or.inr ⟨3,CeilOrbitDescent.odd_drop eq' band' big half small⟩
    · exact od n c h t (by omega) eq' band' half (by omega)
end CeilOrbitClassification

namespace OMA.R_oeis_a219960_R1_H2_R1
open OMA.S_oeis_a219960

def H1 : Prop := ∀ n c h : ℕ, 100<n → n+(c+2*h)=c^2 → c+2*h+1<2*c →
        c<4*h^2 → ((∃ i j : ℕ, i<j ∧ g^[i] n=g^[j] n) ∨ ∃ k : ℕ, g^[k] n<n)

def H2 : Prop := ∀ n c h t : ℕ, 100<n → n+(c+2*h+1)=c^2 → c+2*h+2<2*c →
        h*(h+1)=2*t → c<4*t^2 → ((∃ i j : ℕ, i<j ∧ g^[i] n=g^[j] n) ∨ ∃ k : ℕ, g^[k] n<n)

theorem main : H1 → H2 → OMA.R_oeis_a219960_R1.H2 := by
  intro ev od n _
  exact CeilOrbitClassification.classify ev od n

end OMA.R_oeis_a219960_R1_H2_R1
