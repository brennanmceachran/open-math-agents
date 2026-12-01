import contributions.Erdos559.InheritanceStars
import contributions.Erdos559.InheritanceExposure

namespace InheritanceWitnessLaw
open Finset InheritanceStars InheritanceObstructions SteinerSampling SteinerBinomialCoupling BinomialLargeCuts
open scoped Classical
variable {N : ℕ}
abbrev Lists (N : ℕ) := Bool → Finset (V N)

theorem fixed_matching (A : Bool → Finset (V N)) (dis : Disjoint (A false) (A true))
    (F : Finset (V N × V N)) (sep : (F:Set (V N × V N)).PairwiseDisjoint ends)
    (out : ∀ e∈F,∀ b t,center e b∉A t) (Y : Finset (Finset (V N))) (ys : Y⊆cross (A false) (A true))
    (pool : Finset (Lists N)) (q : Bool → ℕ)
    (valid : ∀ L∈pool,∀ b,L b⊆A b ∧ (L b).card=q b) (p : ℝ) (pp : 0≤p) (p1 : p≤1) :
    let S := allEdges (V N)
    let R := cross (A false) (A true)
    let bad := S.powerset.filter (fun X => X∩R=Y ∧ ∀ e∈F,∃ L∈pool,∀ b,∀ x∈L b,(graph X).Adj (center e b) x)
    (∑ X∈bad,wt S X p)≤(pool.card:ℝ)^F.card*(wt R Y p*p^(F.card*(q false+q true))) := by
  classical
  let S := allEdges (V N)
  let R := cross (A false) (A true)
  let extend (g : F → pool) (e : V N × V N) : Lists N := if h : e∈F then (g ⟨e,h⟩).val else fun _ => ∅
  have ok (g : F → pool) (e) (he : e∈F) (b) : extend g e b⊆A b ∧ (extend g e b).card=q b := by
    simpa only [extend,dif_pos he] using valid _ (g ⟨e,he⟩).property b
  let cert (g : F → pool) := bundle F (extend g)
  let family := (univ : Finset (F → pool)).image cert
  let event (B : Finset (Finset (V N))) := S.powerset.filter (fun X => X∩R=Y ∧ B⊆X)
  have data (B) (hB : B∈family) : R∪B⊆S ∧ Disjoint R B ∧ B.card=F.card*(q false+q true) := by
    obtain ⟨g,_,rfl⟩ := mem_image.mp hB
    obtain ⟨bs,ds,sz⟩ := geometry F A (extend g) q dis sep out (fun e he b => (ok g e he b).1)
      (fun e he b => (ok g e he b).2)
    exact ⟨union_subset (inter_subset_left ..) bs,ds,sz⟩
  have count : family.card≤pool.card^F.card := by
    simpa [family] using (card_image_le (s:=(univ:Finset (F → pool))) (f:=cert))
  have prob := InheritanceExposure.certificates S R Y ys p pp p1 family _ data
  have pos : 0≤wt R Y p*p^(F.card*(q false+q true)) := by unfold wt; positivity
  apply le_trans _ (prob.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) pos))
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => by unfold wt; positivity)
  intro X hx
  obtain ⟨xs,atom,win⟩ := mem_filter.mp hx
  have found (e : F) : ∃ L : pool,∀ b,∀ x∈L.val b,(graph X).Adj (center e.val b) x := by
    obtain ⟨L,lp,good⟩ := win e.val e.property
    exact ⟨⟨L,lp⟩,good⟩
  choose g hg using found
  refine mem_biUnion.mpr ⟨cert g,mem_image_of_mem _ (mem_univ _),mem_filter.mpr ⟨xs,atom,?_⟩⟩
  intro edge hEdge
  obtain ⟨⟨e,b⟩,heb,starMem⟩ := mem_biUnion.mp hEdge
  obtain ⟨x,hx,rfl⟩ := mem_image.mp starMem
  have ef := (mem_product.mp heb).1
  exact (hg ⟨e,ef⟩ b x (by simpa only [extend,dif_pos ef] using hx)).2

#print axioms fixed_matching
end InheritanceWitnessLaw
