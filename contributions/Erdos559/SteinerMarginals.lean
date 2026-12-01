import contributions.Erdos559.SteinerReservoir

namespace SteinerMarginals
open Finset SteinerSampling
variable {K I : Type*} [DecidableEq K] [DecidableEq I]

theorem below (S A : Finset I) (sub : A⊆S) (p : ℝ) :
    (∑ X∈A.powerset,wt S X p)=(1-p)^(S\A).card := by
  have one (X : Finset I) (hx : X∈A.powerset) : wt S X p=(1-p)^(S\A).card*wt A X p := by
    have xa := mem_powerset.mp hx
    have eq : (S\X).card=(S\A).card+(A\X).card := by
      rw [card_sdiff_of_subset (xa.trans sub),card_sdiff_of_subset sub,card_sdiff_of_subset xa]
      have lo := card_le_card xa
      have hi := card_le_card sub
      omega
    simp only [wt,eq,pow_add]; ring
  rw [sum_congr rfl one,←mul_sum,total,mul_one]

/-- Equality of lower-set masses on every subset determines each atom. -/
theorem atom (S : Finset K) (f g : Finset K → ℝ)
    (cdf : ∀ A⊆S, ∑ X∈A.powerset, f X = ∑ X∈A.powerset,g X) :
    ∀ A⊆S,f A=g A := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro sub
    have eq := cdf A sub
    have mem : A∈A.powerset := mem_powerset.mpr Subset.rfl
    have smaller : ∑ X∈A.powerset.erase A, f X = ∑ X∈A.powerset.erase A,g X := by
      apply sum_congr rfl
      intro X hx
      obtain ⟨ne,inc⟩ := mem_erase.mp hx
      have xs := mem_powerset.mp inc
      exact ih X (Finset.ssubset_iff_subset_ne.mpr ⟨xs,ne⟩) (xs.trans sub)
    linarith only [eq,smaller,sum_erase_add _ f mem,sum_erase_add _ g mem]

def active (S : Finset K) (pool : K → Finset I) (X : Finset I) :=
  S.filter (fun B => (X∩pool B).Nonempty)

theorem marginal (S : Finset K) (pool : K → Finset I) (m : ℕ)
    (dis : (S:Set K).PairwiseDisjoint pool) (size : ∀ b∈S, (pool b).card=m)
    (q : ℝ) (Y : Finset K) (ys : Y⊆S) :
    let W := S.biUnion pool
    (∑ X∈W.powerset.filter (fun X => active S pool X=Y), wt W X q)=wt S Y (1-(1-q)^m) := by
  classical
  let W := S.biUnion pool
  apply atom S (fun Y => ∑ X∈W.powerset.filter (fun X => active S pool X=Y), wt W X q)
      (fun Y => wt S Y (1-(1-q)^m)) _ Y ys
  intro A aS
  let U := A.biUnion pool
  have uw : U⊆W := biUnion_subset.mpr (fun a ha x hx => mem_biUnion.mpr ⟨a,aS ha,hx⟩)
  have eqv : W.powerset.filter (fun X => active S pool X∈A.powerset) = U.powerset := by
    ext X
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨xw,sub⟩ i hi
      obtain ⟨b,hb,ib⟩ := mem_biUnion.mp (xw hi)
      exact mem_biUnion.mpr ⟨b,sub (mem_filter.mpr ⟨hb,⟨i,mem_inter.mpr ⟨hi,ib⟩⟩⟩),ib⟩
    · intro xu
      refine ⟨xu.trans uw,?_⟩
      intro b hb
      obtain ⟨bs,i,hi⟩ := mem_filter.mp hb
      obtain ⟨ix,ib⟩ := mem_inter.mp hi
      obtain ⟨a,aa,ia⟩ := mem_biUnion.mp (xu ix)
      by_contra notin
      exact disjoint_left.mp (dis bs (aS aa) (fun eq => notin (eq ▸ aa))) ib ia
  have eq := sum_fiberwise_eq_sum_filter W.powerset A.powerset (active S pool) (fun X => wt W X q)
  rw [eqv,below W U uw] at eq
  rw [eq,below S A aS]
  have ws : W.card=S.card*m := by rw [card_biUnion dis]; exact sum_const_nat size
  have us : U.card=A.card*m := by rw [card_biUnion (s:=A) (t:=pool) (fun a ha b hb ne => dis (aS ha) (aS hb) ne)]; exact sum_const_nat (fun a ha => size a (aS ha))
  rw [card_sdiff_of_subset uw,card_sdiff_of_subset aS,ws,us,←Nat.sub_mul]
  simp only [sub_sub_cancel,←pow_mul,Nat.mul_comm m]
#print axioms marginal
end SteinerMarginals
