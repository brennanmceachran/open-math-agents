import contributions.Erdos559.ReservedZoneEmbedding
import contributions.Erdos559.SuperRegularZones
namespace InheritedZoneTuple
open Finset ReservedZoneEmbedding SparseRamseySlicing
open scoped Classical
variable {N : ℕ}
/-- Combine exceptional covers from neighborhood inheritance and the
minimum-degree cleaning step to obtain all twenty-one usable cells. -/
theorem prepare (F Γ : SimpleGraph (Fin N)) [DecidableRel F.Adj] (sub : F ≤ Γ)
    (P : Cell → Finset (Fin N)) (sep : Pairwise (fun i j => Disjoint (P i) (P j)))
    (n m b t h : ℕ) (p e θ d γ : ℝ) (ep : 0 ≤ e) (dp : 0 ≤ d) (size : ∀ i,(P i).card=n)
    (test : e*n ≤ m) (budget : e*n ≤ b)
    (room : m+1+Fintype.card Cell*b+Fintype.card (Cell × Cell)*t ≤ n)
    (regular : ∀ i j,i≠j → RegularPair F p e (P i) (P j))
    (den : ∀ i j,i≠j → d+e*p ≤ (F.edgeDensity (P i) (P j):ℝ))
    (density : ∀ i j,i≠j → γ*p+θ*p ≤ (F.edgeDensity (P i) (P j):ℝ))
    (inherit : ∀ i j,i≠j → ∃ D : Finset (Fin N),D.card ≤ t ∧
      ∀ x∉P i∪P j∪D,∀ y∉P i∪P j∪D,∀ A⊆P i,∀ B⊆P j,A.card=h → B.card=h →
        (∀ v∈A,Γ.Adj x v) → (∀ w∈B,Γ.Adj y w) →
          RegularPair F p θ A B ∧ |(F.edgeDensity A B:ℝ)-(F.edgeDensity (P i) (P j):ℝ)| ≤ θ*p) :
    ∃ Z : Cell → Finset (Fin N),(∀ i,Z i⊆P i ∧ m+1 ≤ (Z i).card) ∧ Ready F Z h (d*m) p θ γ := by
  classical
  let D (i j : Cell) := if ne : i≠j then (inherit i j ne).choose else ∅
  let E := (univ : Finset (Cell × Cell)).biUnion (fun q => D q.1 q.2)
  let A (i) := P i\E
  have cardE : E.card ≤ Fintype.card (Cell × Cell)*t := by
    apply (card_biUnion_le_card_mul _ _ _ ?_).trans_eq (by rw [card_univ])
    intro z _
    by_cases ne : z.1≠z.2
    · simpa only [D,dif_pos ne] using (inherit _ _ ne).choose_spec.1
    · simp only [D,dif_neg ne,card_empty,Nat.zero_le]
  have big (i) : m+1+Fintype.card Cell*b ≤ (A i).card := by
    have op := card_le_card (show P i ⊆ A i∪E from fun x hx => by
      by_cases h : x∈E
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have cap := op.trans (card_union_le ..)
    rw [size] at cap
    omega
  obtain ⟨Z,sets,degree⟩ := SuperRegularZones.clean F P A p e d ep dp n b m size (fun _ => sdiff_subset) big test budget regular den
  have zsub (i) : Z i⊆P i := (sets i).1.trans sdiff_subset
  refine ⟨Z,fun i => ⟨zsub i,(sets i).2⟩,⟨fun i j ne => (sep ne).mono (zsub i) (zsub j),degree,?_⟩⟩
  intro i j ne a b ai aj bi bj x hx y hy U us B bs uc bc ux by'
  let I' := some i
  let J' := some j
  have diff : I'≠J' := fun eq => ne (Option.some.inj eq)
  have outside (z : Cell) (zi : z≠I') (zj : z≠J') (v : Fin N) (vz : v∈Z z) : v∉P I'∪P J'∪D I' J' := by
    intro h
    rcases mem_union.mp h with inpair|bad
    · rcases mem_union.mp inpair with left|right
      · exact disjoint_left.mp (sep zi) (zsub _ vz) left
      · exact disjoint_left.mp (sep zj) (zsub _ vz) right
    · exact (mem_sdiff.mp ((sets z).1 vz)).2 (mem_biUnion.mpr ⟨(I',J'),mem_univ _,bad⟩)
  have ox := outside a ai aj x hx
  have oy := outside b bi bj y hy
  simp only [D,dif_pos diff] at ox oy
  obtain ⟨reg,acc⟩ := (inherit I' J' diff).choose_spec.2 x ox y oy U (us.trans (zsub _)) B (bs.trans (zsub _)) uc bc
    (fun v hv => sub (ux v hv)) (fun v hv => sub (by' v hv))
  exact ⟨reg,by linarith only [(abs_le.mp acc).1,density I' J' diff]⟩
end InheritedZoneTuple
