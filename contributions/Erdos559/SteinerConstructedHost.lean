import contributions.Erdos559.SteinerMatchingWhp
import contributions.Erdos559.SteinerJointHost

namespace SteinerConstructedHost
open SteinerMatchExist
open Finset Filter Topology Real SteinerMatchingLaw SteinerRealized SteinerTwentyOne
open SteinerSparseChoice SteinerSampledRegular SteinerSampling SteinerSampledHost

theorem joint (N q s : ℕ) (S : Finset (Finset (Fin N))) (sp : 0<s) (q2 : 2≤q) (qN : q≤N)
    (size : ∀ B∈S, B.card=q) (unique : ∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (ε α ρ η p : ℝ) (ep : 0<ε) (ap : 0<α) (a1 : α≤1) (pp : 0<p) (p1 : p≤1)
    (loss : 16*ρ≤α/3200*α) (etap : 0<η) (eta1 : η≤1)
    (room : 2*(limit ε (ramseyBound s):ℝ)≤α*N)
    (blocksize : 16*(limit ε (ramseyBound s):ℝ)≤(α/3200)^2*α*q)
    (hostr : 20*(q:ℝ)^2 ≤ p*N*(scale ε α (ramseyBound s))^2)
    (totalr : 10*(q:ℝ)^2 ≤ p*N) (cellr : ((limit ε (ramseyBound s):ℝ)+2)*q^2 ≤ (α/3200)*p*N)
    (grow : 1≤tolerance q η*(p*(((N-1)/(q-1):ℕ):ℝ)))
    (budget : exp (-(N:ℝ))+((limit ε (ramseyBound s):ℝ)+1)*(N+1)*(2*exp (-(N:ℝ)))+
      N*(2*exp (-((tolerance q η)^2*(p*(((N-1)/(q-1):ℕ):ℝ)))/4))+exp (-(p*S.card))<1) :
    ∃ Y⊆S, ((host Y).edgeFinset.card:ℝ)≤3*p*(N:ℝ)^2 ∧ hasCells N q s ε α ρ p Y ∧
      HasMatchings Y (p*(((N-1)/(q-1):ℕ):ℝ)) η := by
  classical
  let U : Finset (Fin N) := univ
  have nu : U.card=N := by simp [U]
  obtain ⟨A,_,sa,goodA⟩ := twenty_one U S q s sp q2 (by omega) size (fun _ _ => subset_univ _)
    (fun x _ y _ => unique x y) ε α ρ p ep ap a1 pp p1 loss (by simpa only [nu] using room) blocksize
    (by simpa only [nu] using hostr) (by simpa only [nu] using totalr) (by simpa only [nu] using cellr)
  obtain ⟨B,_,sb,goodB⟩ := matching_event S q q2 (by simpa using qN) size unique p η pp p1 etap eta1
    (by simpa only [Fintype.card_fin] using grow)
  rw [nu] at sa
  simp only [Fintype.card_fin] at sb goodB
  have pos (Y : Finset (Finset (Fin N))) : 0≤wt S Y p := by unfold wt; positivity
  have eqv : (∑ Y∈A∪B, wt S Y p)+(∑ Y∈A∩B, wt S Y p) = (∑ Y∈A, wt S Y p)+(∑ Y∈B, wt S Y p) := sum_union_inter
  have rate : (∑ Y∈A∪B,wt S Y p)+exp (-(p*S.card))<1 := by
    linarith only [eqv,sa,sb,sum_nonneg (s:=A∩B) (fun Y _ => pos Y),budget]
  obtain ⟨Y,hy,edges⟩ := choose_sparse S (A∪B) q p _ pp.le p1 size (capacity S q size unique) le_rfl rate
  obtain ⟨ys,ng⟩ := mem_sdiff.mp hy
  refine ⟨Y,mem_powerset.mp ys,by simpa using edges,?_,goodB Y (mem_sdiff.mpr ⟨ys,fun h => ng (mem_union_right _ h)⟩)⟩
  intro H inst sub R dense many
  simpa only [nu] using goodA Y (mem_sdiff.mpr ⟨ys,fun h => ng (mem_union_left _ h)⟩) H sub R
    (subset_univ _) (by simpa only [nu] using dense) many
#print axioms joint
end SteinerConstructedHost
