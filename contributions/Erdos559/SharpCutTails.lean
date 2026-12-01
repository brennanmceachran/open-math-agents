import contributions.Erdos559.BinomialProjection
import contributions.Erdos559.BinomialRelativeTail
import contributions.Erdos559.SteinerFrequentHost
namespace SharpCutTails
open Finset Real SteinerSampling BinomialProjection
variable {I : Type*} [DecidableEq I]
noncomputable def bad (S T : Finset I) (p η : ℝ) :=
  S.powerset.filter (fun X => ((X∩T).card:ℝ)≤(1-η)*(p*T.card) ∨ (1+η)*(p*T.card)≤(X∩T).card)
theorem mass (S T : Finset I) (ts : T⊆S) (p η : ℝ) (p0 : 0≤p) (p1 : p≤1) (ep : 0<η) (e1 : η≤1) :
    (∑ X∈bad S T p η,wt S X p)≤2*exp (-(η^2*(p*T.card))/4) := by
  classical
  let hi := T.powerset.filter (fun Y => (1+η)*(p*T.card)≤Y.card)
  let lo := T.powerset.filter (fun Y => (Y.card:ℝ)≤(1-η)*(p*T.card))
  let f (X : Finset I) := X∩T
  have iden : bad S T p η=S.powerset.filter (fun X => f X∈hi∪lo) := by
    ext X
    simp only [bad,f,hi,lo,mem_filter,mem_powerset,mem_union]
    have sub : X∩T⊆T := inter_subset_right ..
    tauto
  obtain ⟨high,low⟩ := BinomialRelativeTail.both T p η p0 p1 ep e1
  have base := (restrict S T ts p).event (hi∪lo) (union_subset (filter_subset ..) (filter_subset ..))
  rw [iden,base]
  linarith only [SteinerFrequentHost.union_bound T hi lo p p0 p1,high,low]
end SharpCutTails
