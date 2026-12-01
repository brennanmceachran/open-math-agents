import Mathlib

/-! Extraction of an expanding induced subgraph from the large-cut condition
in Draganic–Petrova, Appendix A. Integer thresholds avoid rounding assumptions. -/
namespace JointExpander
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def neighbors (U X : Finset V) := U.filter (fun v => ∃ x∈X,G.Adj x v)
def closed (U X : Finset V) := X ∪ neighbors G U X

def Joint (U : Finset V) (s : ℕ) :=
  ∀ A⊆U, ∀ B⊆U, Disjoint A B → s≤A.card → s≤B.card → ∃ a∈A, ∃ b∈B, G.Adj a b

def Expands (U : Finset V) (s d : ℕ) :=
  ∀ (X : Finset V), X ⊆ U → (X.card ≤ s) → d * X.card ≤ (neighbors G U X).card

theorem large_neighborhood (U : Finset V) (s : ℕ) (joint : Joint G U s)
    (A : Finset V) (sub : A⊆U) (sz : A.card=s) :
    U.card < 2*s+(neighbors G U A).card := by
  let Z := U\closed G U A
  have small : Z.card<s := by
    by_contra! big
    have dis : Disjoint A Z := disjoint_left.mpr (fun x hx hz =>
      (mem_sdiff.mp hz).2 (mem_union_left _ hx))
    obtain ⟨a,ha,b,hb,edge⟩ := joint A sub Z sdiff_subset dis sz.ge big
    exact (mem_sdiff.mp hb).2 (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,a,ha,edge⟩))
  have incl : closed G U A ⊆ U := union_subset sub (filter_subset ..)
  have zcard : Z.card=U.card-(closed G U A).card := card_sdiff_of_subset incl
  have bound := card_union_le A (neighbors G U A)
  change (closed G U A).card ≤ _ at bound
  omega

theorem closed_step (U B X : Finset V) :
    closed G U (B∪X) ⊆ closed G U B ∪ (X ∪ neighbors G (U\B) X) := by
  intro v hv
  rcases mem_union.mp hv with own | near
  · rcases mem_union.mp own with hb | hx
    · exact mem_union_left _ (mem_union_left _ hb)
    · exact mem_union_right _ (mem_union_left _ hx)
  · obtain ⟨vu,x,hx,edge⟩ := mem_filter.mp near
    rcases mem_union.mp hx with hb | xx
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vu,x,hb,edge⟩))
    · by_cases vb : v∈B
      · exact mem_union_left _ (mem_union_left _ vb)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vu,vb⟩,x,xx,edge⟩))

/-- Delete fewer than s vertices. The graph induced on the remainder has
d-fold neighborhood expansion for every set of at most s vertices. -/
theorem extract (U : Finset V) (s d : ℕ) (sp : 0<s)
    (large : ∀ A⊆U,A.card=s → 2*(d+1)*s ≤ (neighbors G U A).card) :
    ∃ B⊆U,B.card<s ∧ Expands G (U\B) s d := by
  classical
  let candidates := U.powerset.filter (fun B => B.card<s ∧ (closed G U B).card≤(d+1)*B.card)
  have empty : ∅∈candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _),by simpa using sp,by simp [closed,neighbors]⟩
  obtain ⟨B,mem,maxi⟩ := candidates.exists_max_image card ⟨_,empty⟩
  obtain ⟨bp,bs,bc⟩ := mem_filter.mp mem
  have bu := mem_powerset.mp bp
  refine ⟨B,bu,bs,?_⟩
  intro X xu xs
  by_contra! bad
  have dis : Disjoint B X := disjoint_left.mpr (fun x hb hx => (mem_sdiff.mp (xu hx)).2 hb)
  have unionCard := card_union_of_disjoint dis
  have inc : B∪X⊆U := union_subset bu (xu.trans sdiff_subset)
  have bound : (closed G U (B∪X)).card ≤ (d+1)*(B∪X).card := by
    have h := (card_le_card (closed_step G U B X)).trans (card_union_le ..)
    have j := card_union_le X (neighbors G (U\B) X)
    rw [unionCard,Nat.mul_add]
    nlinarith only [h,j,bc,bad]
  by_cases h : (B∪X).card<s
  · have key := maxi (B∪X) (mem_filter.mpr ⟨mem_powerset.mpr inc,h,bound⟩)
    have xp : X.card≠0 := fun e => by simp [e] at bad
    omega
  · obtain ⟨A,aU,ac⟩ := exists_subset_card_eq (Nat.le_of_not_gt h)
    have low := large A (aU.trans inc) ac
    have mono : neighbors G U A ⊆ closed G U (B∪X) := by
      intro v hv
      obtain ⟨vu,x,hx,edge⟩ := mem_filter.mp hv
      exact mem_union_right _ (mem_filter.mpr ⟨vu,x,aU hx,edge⟩)
    have cap : (B∪X).card<2*s := by omega
    have lim := Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos d)
    nlinarith only [low,card_le_card mono,bound,lim]

theorem of_joint (U : Finset V) (s d : ℕ) (sp : 0<s)
    (room : (2*(d+1)+2)*s ≤ U.card) (joint : Joint G U s) :
    ∃ B⊆U, B.card<s ∧ Expands G (U\B) s d := by
  apply extract G U s d sp
  intro A sub sz
  have h := large_neighborhood G U s joint A sub sz
  nlinarith only [h,room]

#print axioms of_joint
end JointExpander
