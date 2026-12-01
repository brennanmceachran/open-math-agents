import contributions.Erdos559.SteinerConditionedHost
import contributions.Erdos559.SteinerMarginals

namespace SteinerBinomialCoupling
open Finset Filter Topology SteinerSampling SteinerTwentyOne SteinerFrequentHost SteinerMarginals
variable {V : Type*} [Fintype V] [DecidableEq V]

def pairs (B : Finset V) := B.powersetCard 2
def allEdges (V : Type*) [Fintype V] [DecidableEq V] := pairs (univ:Finset V)
def graph (X : Finset (Finset V)) : SimpleGraph V where
  Adj x y := x≠y ∧ ({x,y}:Finset V)∈X
  symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem pair_sub (x y : V) (B : Finset V) : ({x,y}:Finset V)⊆B ↔ x∈B ∧ y∈B := by
  simp only [insert_subset_iff,singleton_subset_iff]

theorem partition (S : Finset (Finset V))
    (unique : ∀ x y : V, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) :
    (S:Set (Finset V)).PairwiseDisjoint pairs ∧ S.biUnion pairs=allEdges V := by
  classical
  constructor
  · intro B hb A ha ne
    apply disjoint_left.mpr
    intro e eb ea
    obtain ⟨sub,two⟩ := mem_powersetCard.mp eb
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp two
    have inB := (pair_sub _ _ _).mp sub
    have inA := (pair_sub _ _ _).mp (mem_powersetCard.mp ea).1
    obtain ⟨D,eq⟩ := card_eq_one.mp (unique x y xy)
    have hb' : B∈S.filter (fun B => x∈B ∧ y∈B) := mem_filter.mpr ⟨hb,inB⟩
    have ha' : A∈S.filter (fun B => x∈B ∧ y∈B) := mem_filter.mpr ⟨ha,inA⟩
    rw [eq,mem_singleton] at hb' ha'
    exact ne (hb'.trans ha'.symm)
  · ext e
    constructor
    · intro h
      obtain ⟨_,_,he⟩ := mem_biUnion.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
    · intro h
      have two := (mem_powersetCard.mp h).2
      obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp two
      obtain ⟨B,hB⟩ := card_pos.mp (show 0<(S.filter (fun B => x∈B ∧ y∈B)).card by rw [unique x y xy]; decide)
      have hb := mem_filter.mp hB
      exact mem_biUnion.mpr ⟨B,hb.1,mem_powersetCard.mpr ⟨eq ▸ (pair_sub _ _ _).mpr hb.2,two⟩⟩

theorem graph_le_host (S : Finset (Finset V))
    (unique : ∀ x y : V, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1)
    (X : Finset (Finset V)) : graph X ≤ SteinerSampledHost.host (active S pairs X) := by
  intro x y adj
  obtain ⟨ne,inc⟩ := adj
  obtain ⟨B,hB⟩ := card_pos.mp (show 0<(S.filter (fun B => x∈B ∧ y∈B)).card by rw [unique x y ne]; decide)
  obtain ⟨bs,xb,yb⟩ := mem_filter.mp hB
  have edge : ({x,y}:Finset V)∈pairs B := mem_powersetCard.mpr ⟨(pair_sub _ _ _).mpr ⟨xb,yb⟩,by simp [ne]⟩
  exact ⟨ne,B,mem_filter.mpr ⟨bs,⟨_,mem_inter.mpr ⟨inc,edge⟩⟩⟩,xb,yb⟩

/-- Fine states are ordinary binomial graphs: each of the unordered pairs
is sampled independently with probability u. The projection records which
Steiner blocks receive any fine edge. -/
theorem host_selection (q s : ℕ) (q2 : 2≤q) (sp : 0<s) (ε α ρ η : ℝ) (ep : 0<ε) (ap : 0<α)
    (a1 : α≤1) (loss : 16*ρ≤α/3200*α) (etap : 0<η) (eta1 : η≤1)
    (sizeq : 16*(SteinerSampledRegular.limit ε (ramseyBound s):ℝ)≤(α/3200)^2*α*q) :
    ∀ᶠ N : ℕ in atTop, ∀ (S : Finset (Finset (Fin N))) (u p : ℝ), 0≤u → u≤1 →
    p=1-(1-u)^(q.choose 2) → 0<p → p≤1 → Real.sqrt N≤p*N →
    (∀ B∈S, B.card=q) → (∀ x y : Fin N, x≠y → (S.filter (fun B => x∈B ∧ y∈B)).card=1) →
    ∀ Bad⊆(allEdges (Fin N)).powerset, (∑ X∈Bad,wt (allEdges (Fin N)) X u)≤1/100 →
    ∃ Y⊆S, Good N q s ε α ρ η p Y ∧ 0<wt S Y p ∧
      (∑ X∈Bad.filter (fun X => active S pairs X=Y),wt (allEdges (Fin N)) X u) ≤ (1/10)*wt S Y p := by
  classical
  filter_upwards [law q s q2 sp ε α ρ η ep ap a1 loss etap eta1 sizeq (1/2) (by norm_num)] with N main
  intro S u p u0 u1 prob pp p1 den size unique Bad sub rare
  obtain ⟨dis,eq⟩ := partition S unique
  let W := allEdges (Fin N)
  have wp (X : Finset (Finset (Fin N))) (_ : X∈W.powerset) : 0≤wt W X u := by unfold wt; positivity
  have marg (Y) (ys : Y∈S.powerset) : (∑ X∈W.powerset.filter (fun X => active S pairs X=Y),wt W X u)=wt S Y p := by
    have h := marginal S pairs (q.choose 2) dis (fun B hb => by simp [pairs,size _ hb]) u Y (mem_powerset.mp ys)
    dsimp only at h
    simpa only [W,eq,prob] using h
  obtain ⟨E,es,small,ok⟩ := main S p pp p1 den size unique
  obtain ⟨Y,hy,hp,good⟩ := SteinerConditionedHost.select S E es W.powerset Bad sub (active S pairs)
    (fun X => wt W X u) p (1/2) (1/10) pp.le p1 (by norm_num) wp
    (fun _ _ => mem_powerset.mpr (filter_subset ..)) marg small (rare.trans_lt (by norm_num))
  rw [marg Y (mem_sdiff.mp hy).1] at good
  exact ⟨Y,mem_powerset.mp (mem_sdiff.mp hy).1,ok Y hy,hp,good⟩
#print axioms host_selection
end SteinerBinomialCoupling
