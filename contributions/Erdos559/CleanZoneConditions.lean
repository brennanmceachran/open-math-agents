import contributions.Erdos559.TwentyZoneEmbedding
namespace CleanZoneConditions
open Finset TwentyZones TwentyZoneEmbedding SparseRamseySlicing
variable {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
def neighbors (a : V) := univ.filter (G.Adj a)
@[simp] theorem mem_neighbors {x y : V} : y∈neighbors G x ↔ G.Adj x y := by simp [neighbors]

/-- Admissible candidate lists always come from anchors outside both of the
tested classes. External anchors all lie in the reserved twenty-first class. -/
theorem source (Z : Key → Finset V) (R : Finset V) (prev : W → Option W) (ext : W → V)
    (loc : ∀ v,prev v=none → ext v∈R) {i j : Key} {Y : Finset V}
    (test : admissible G Z prev (fun x => neighbors G (ext x)) i j Y) :
    ∃ x,(x∈R ∨ ∃ a : Key,a≠i ∧ a≠j ∧ x∈Z a) ∧ ∀ y∈Y,G.Adj x y := by
  rcases test.2 with ⟨v,hv,hy⟩|⟨a,ai,aj,x,hx,hy⟩
  · exact ⟨ext v,Or.inl (loc _ hv),fun y h => (mem_neighbors G).mp (hy h)⟩
  · exact ⟨x,Or.inr ⟨a,ai,aj,hx⟩,hy⟩
variable {N : ℕ}
theorem conditions (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (Z : Key → Finset (Fin N)) (R : Finset (Fin N))
    (prev : W → Option W) (ext : W → Fin N) (ell : ℕ) (low p ε γ : ℝ)
    (sep : Pairwise (fun i j => Disjoint (Z i) (Z j))) (outside : ∀ i,Disjoint R (Z i))
    (loc : ∀ v,prev v=none → ext v∈R) (freq : ∀ x,(univ.filter (fun v => ext v=x)).card ≤ 3)
    (extdeg : ∀ x∈R,∀ i,low ≤ ((Z i).filter (F.Adj x)).card)
    (deg : ∀ i j : Key,i≠j → ∀ x∈Z i,low ≤ ((Z j).filter (F.Adj x)).card)
    (inherit : ∀ i j : Key,i≠j → ∀ x y : Fin N,
      (x∈R ∨ ∃ a : Key,a≠i ∧ a≠j ∧ x∈Z a) → (y∈R ∨ ∃ a : Key,a≠i ∧ a≠j ∧ y∈Z a) →
      ∀ A⊆Z i,∀ B⊆Z j,A.card=ell → B.card=ell → (∀ v∈A,F.Adj x v) → (∀ v∈B,F.Adj y v) →
        RegularPair F p ε A B ∧ γ*p ≤ (F.edgeDensity A B:ℝ)) :
    Conditions F Z prev ext (fun x => neighbors F (ext x)) low p ε γ ell := by
  refine ⟨sep,fun _ _ _ h => (mem_neighbors F).mp h,?_,?_,?_,deg,?_⟩
  · intro v h mem
    rcases mem_union.mp mem with h'|h'
    all_goals obtain ⟨j,_,z⟩ := mem_biUnion.mp h'; exact disjoint_left.mp (outside _) (loc _ h) z
  · intro x
    exact (card_le_card (show univ.filter (fun v => prev v=none ∧ ext v=x) ⊆ univ.filter (fun v => ext v=x) from fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩)).trans (freq x)
  · intro v hv i
    have eq : Z i∩neighbors F (ext v)=(Z i).filter (F.Adj (ext v)) := by ext; simp
    rw [eq]
    exact extdeg (ext v) (loc v hv) i
  · intro i j ne A B ha hb ac bc
    obtain ⟨x,lx,hx⟩ := source F Z R prev ext loc ha
    obtain ⟨y,ly,hy⟩ := source F Z R prev ext loc hb
    have ly' : y∈R ∨ ∃ a : Key,a≠i ∧ a≠j ∧ y∈Z a := by
      rcases ly with ok|⟨a,aj,ai,z⟩
      · exact Or.inl ok
      · exact Or.inr ⟨a,ai,aj,z⟩
    exact inherit i j ne x y lx ly' A ha.1 B hb.1 ac bc hx hy
end CleanZoneConditions
