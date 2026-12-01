import contributions.Erdos559.InheritanceTypicalRows
import contributions.Erdos559.SparseRegularCells
namespace SamplingGraphRows
open Finset InheritanceTypicalRows SparseRamseySlicing
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def row (x : V) := univ.filter (G.Adj x)
theorem count (X Y : Finset V) :
    (∑ x∈X,((row G x∩Y).card:ℝ))=((G.interedges X Y).card:ℝ) := by
  classical
  have one (x) : row G x∩Y=Y.filter (G.Adj x) := by ext y; simp [row,and_comm]
  simp_rw [one]
  have eq : (G.interedges X Y).card=∑ x∈X,(Y.filter (G.Adj x)).card := by
    change (Rel.interedges G.Adj X Y).card=_
    rw [Rel.interedges_eq_biUnion,card_biUnion]
    · simp
    · intro a _ b _ ne
      apply disjoint_left.mpr
      intro z ha hb
      obtain ⟨y,_,rfl⟩ := mem_map.mp ha
      obtain ⟨v,_,h⟩ := mem_map.mp hb
      exact ne (congrArg Prod.fst h).symm
  exact_mod_cast eq.symm
theorem density_mul (X Y : Finset V) :
    (G.edgeDensity X Y:ℝ)*X.card*Y.card=∑ x∈X,((row G x∩Y).card:ℝ) := by
  rw [count,SimpleGraph.edgeDensity_def]
  rcases X.eq_empty_or_nonempty with rfl|hx
  · simp [SimpleGraph.interedges_def]
  rcases Y.eq_empty_or_nonempty with rfl|hy
  · simp [SimpleGraph.interedges_def]
  push_cast
  field_simp [ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr hx) : (0:ℝ)<X.card),
    ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr hy) : (0:ℝ)<Y.card)]

theorem fromRegular (A B : Finset V) (p e d : ℝ) (reg : RegularPair G p e A B)
    (room : d+e*p≤(G.edgeDensity A B:ℝ)) : Lower A B (row G) e d := by
  intro X xa lx Y yb ly
  have test := reg X xa Y yb lx ly
  have lo : d≤(G.edgeDensity X Y:ℝ) := by linarith only [test,neg_le_abs ((G.edgeDensity X Y:ℝ)-(G.edgeDensity A B:ℝ)),room]
  rw [←density_mul]
  calc d*Y.card*X.card = d*X.card*Y.card := by ring
       _ ≤ _ := by gcongr

theorem sandwich (A B : Finset V) (e p d δ : ℝ) (ap : A.Nonempty) (bp : B.Nonempty) (ep : 0<e) (e1 : e≤1)
    (width : 2*δ≤e*p)
    (close : ∀ X⊆A,∀ Y⊆B,e*A.card≤X.card → e*B.card≤Y.card →
      d-δ≤(G.edgeDensity X Y:ℝ) ∧ (G.edgeDensity X Y:ℝ)≤d+δ) :
    RegularPair G p e A B ∧ d-δ≤(G.edgeDensity A B:ℝ) := by
  have center := close A Subset.rfl B Subset.rfl (by simpa using mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α:=ℝ) A.card))
    (by simpa using mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α:=ℝ) B.card))
  refine ⟨?_,center.1⟩
  intro X hx Y hy lx ly
  obtain ⟨L,H⟩ := close X hx Y hy lx ly
  exact abs_le.mpr ⟨by linarith only [center.2,L,width],by linarith only [center.1,H,width]⟩
end SamplingGraphRows
