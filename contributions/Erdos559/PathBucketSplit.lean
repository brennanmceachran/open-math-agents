import contributions.Erdos559.BinomialRelativeTail
import contributions.Erdos559.BinomialProjection
import contributions.Erdos559.SteinerJointOutcome

namespace PathBucketSplit
open Finset Real BinomialProjection SteinerSampling
variable {V : Type*} [DecidableEq V]

theorem bisect (U : Finset V) (F : Finset (Finset V)) (h : ℝ)
    (inside : ∀ A∈F,A⊆U) (large : ∀ A∈F,h≤A.card) (rare : F.card*(2*exp (-h/32))<1) :
    ∃ X⊆U,∀ A∈F,h/4≤((X∩A).card:ℝ) ∧ h/4≤((A\X).card:ℝ) := by
  classical
  let bad (A : Finset V) := U.powerset.filter (fun X => ((X∩A).card:ℝ)≤(A.card:ℝ)/4 ∨
    (3/4:ℝ)*A.card≤(X∩A).card)
  have tailA (A : Finset V) (ha : A∈F) : (∑ X∈bad A,wt U X (1/2))≤2*exp (-h/32) := by
    let high := A.powerset.filter (fun Y => (3/4:ℝ)*A.card≤Y.card)
    let low := A.powerset.filter (fun Y => (Y.card:ℝ)≤(A.card:ℝ)/4)
    have law := restrict U A (inside A ha) (1/2)
    have move := law.event (low∪high) (union_subset (filter_subset ..) (filter_subset ..))
    have eq : bad A=U.powerset.filter (fun X => X∩A∈low∪high) := by
      apply filter_congr
      intro X _
      simp [low,high,mem_powerset,inter_subset_right]
    rw [eq,move]
    apply (SteinerFrequentHost.union_bound A low high (1/2) (by norm_num) (by norm_num)).trans
    obtain ⟨hi,lo⟩ := BinomialRelativeTail.both A (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only [low,high]
    ring_nf at hi lo ⊢
    have leExp := exp_le_exp.mpr (show -((A.card:ℝ)/32)≤ -h/32 by linarith only [large A ha])
    ring_nf at leExp
    linarith only [hi,lo,leExp]
  let E := F.biUnion bad
  have err := (family_union U (1/2) (by norm_num) (by norm_num) F bad _ tailA).trans_lt rare
  obtain ⟨X,xu,ok,_⟩ := SteinerJointOutcome.choose U (1/2) (by norm_num) (by norm_num) E ∅
    (biUnion_subset.mpr (fun _ _ => filter_subset ..)) (empty_subset _) (by simpa using err)
  refine ⟨X,xu,?_⟩
  intro A ha
  have fresh : X∉bad A := fun hx => ok (mem_biUnion.mpr ⟨A,ha,hx⟩)
  have bounds := not_or.mp (fun h => fresh (mem_filter.mpr ⟨mem_powerset.mpr xu,h⟩))
  have eq : ((A\X).card:ℝ)+((X∩A).card:ℝ)=A.card := by
    rw [inter_comm X A]; exact_mod_cast card_sdiff_add_card_inter A X
  constructor <;> linarith only [large A ha,lt_of_not_ge bounds.1,lt_of_not_ge bounds.2,eq]

#print axioms bisect
end PathBucketSplit
