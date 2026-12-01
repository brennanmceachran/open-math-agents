import contributions.Erdos559.LongCycleLists
import contributions.Erdos559.RandomListPath
import contributions.Erdos559.LongArmScale

namespace RandomLongCycles
open Finset Real Filter LongCycleLists SteinerBinomialCoupling SteinerSampling SparseRamseySlicing
/-- Long cycles with an adjustable minimum length. Each candidate list is inside
the neighborhood of an external anchor of bounded multiplicity. -/
theorem whp (α A γ ξ : ℝ) (ap : 0 < α) (Ap : 0 < A) (gp : 0 < γ) (g1 : γ ≤ 1)
    (xp : 0 < ξ) (half : ξ < 1/2) (d : ℕ) :
    ∃ ell : ℕ,∃ c ε : ℝ,0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      let p := (N:ℝ)^(-1/2+ξ)
      ∃ E⊆(allEdges (Fin N)).powerset,(∑ X∈E,wt (allEdges (Fin N)) X p)≤
        2/(N:ℝ)^2+(N+1:ℝ)^2*exp (-6*log N) ∧
      ∀ X∈(allEdges (Fin N)).powerset\E,∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],G ≤ graph X →
      ∀ l : ℕ,ell ≤ l → (l:ℝ)≤c*N → ∀ (L : ℕ → Finset (Fin N)) (s : ℕ → Fin N),
      (∀ i,i < l → α*N*p≤(L i).card ∧ ((L i).card:ℝ)≤A*N*p) →
      (∀ i,i < l → ∀ j,j < l → Adjacent l i j → RegularPair G p ε (L i) (L j) ∧ γ*p≤(G.edgeDensity (L i) (L j):ℝ)) →
      (∀ i,i < l → ∀ y∈L i,(graph X).Adj (s i) y) →
      (∀ x,((range l).filter (fun i => s i=x)).card ≤ d) →
      ∃ f : Fin l ↪ Fin N,(∀ i,f i∈L i.val) ∧
        ∀ i : Fin l,G.Adj (f i) (f ⟨(i.val+1)%l,Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)⟩) := by
  classical
  obtain ⟨k,β,bp,scale⟩ := LongArmScale.parameters α γ ξ ap gp xp half
  obtain ⟨c,cp,path⟩ := RandomListPath.whp β (γ/2) ξ bp (by positivity) (by linarith) xp half d
  let σ := min (1/4) (γ/8)
  let ε := min (σ/2) (σ*β/A)
  have sp : 0 < σ := lt_min (by norm_num) (by positivity)
  have epos : 0 < ε := lt_min (by positivity) (by positivity)
  let h := k+1
  refine ⟨2*h+1,c,ε,cp,epos,?_⟩
  filter_upwards [scale,path,eventually_ge_atTop 1] with N scale path np
  let p := (N:ℝ)^(-1/2+ξ)
  obtain ⟨pp,p1,lg,r,four,res,br,eg,reach⟩ := scale
  change 0 < p at pp
  obtain ⟨F,fs,fm,paths⟩ := path
  obtain ⟨B,bs,bm,cut⟩ := EntropyCuts.uniform N np p pp.le p1
  refine ⟨F∪B,union_subset fs bs,(SteinerFrequentHost.union_bound _ F B p pp.le p1).trans (add_le_add fm bm),?_⟩
  intro X hx G _ sub l lower upper L s size pairs near multi
  obtain ⟨xs,miss⟩ := mem_sdiff.mp hx
  have xf := mem_sdiff.mpr ⟨xs,fun h => miss (mem_union_left _ h)⟩
  have xb := mem_sdiff.mpr ⟨xs,fun h => miss (mem_union_right _ h)⟩
  let t := l-2*h
  have len : l=2*h+t := by dsimp [t]; omega
  have tp : 0 < t := by dsimp [t]; omega
  have eq : ∃ t,0 < t ∧ l=2*(k+1)+t := ⟨t,tp,len⟩
  clear t len tp
  obtain ⟨t,tp,rfl⟩ := eq
  have all := LongCycleLists.embed G X sub p ε σ (γ*p) (β*N*p) pp (mul_pos gp pp) sp.le (min_le_left ..)
    (by linarith only [min_le_left (σ/2) (σ*β/A)]) (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (1/4:ℝ) (γ/8)) pp.le])
    r k t four tp L (fun i hi => by exact_mod_cast res.trans (size i hi).1)
    (fun i hi => by have ub : ((L i).card:ℝ)≤A*N*p := (size i hi).2; nlinarith only [mul_le_mul_of_nonneg_left ub epos.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ Ap).mp (min_le_right (σ/2) (σ*β/A))) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) pp.le)])
    pairs lg eg br reach (cut X xb)
  apply all
  intro T rows regs
  have path := paths X xf G sub t (by exact (Nat.cast_le.mpr (show t+1 ≤ 2*h+t by dsimp [h]; omega)).trans upper)
    σ (by linarith only [min_le_right (1/4:ℝ) (γ/8)]) T (fun i => s (h+i))
    (fun i hi => (rows i hi).2) (fun i hi => (regs i hi).1)
    (fun i hi => by change γ/2*p≤_; nlinarith only [(regs i hi).2]) (fun i hi y hy => near _ (by dsimp [h]; omega) y ((rows i hi).1 hy))
  apply path
  intro x
  apply le_trans _ (multi x)
  apply card_le_card_of_injOn (fun i => h+i)
  · intro i hi
    obtain ⟨past,eq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp past; dsimp [h]; omega),eq⟩
  · intro a _ b _ eq; exact Nat.add_left_cancel eq

#print axioms whp
end RandomLongCycles
