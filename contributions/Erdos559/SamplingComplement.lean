import contributions.Erdos559.SamplingGraphRows
namespace SamplingComplement
open Finset InheritanceTypicalRows SamplingGraphRows SparseRamseySlicing
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem split (Γ G C : SimpleGraph V) [DecidableRel Γ.Adj] [DecidableRel G.Adj] [DecidableRel C.Adj]
    (part : ∀ x y,Γ.Adj x y ↔ G.Adj x y ∨ C.Adj x y) (dis : ∀ x y,G.Adj x y → ¬C.Adj x y)
    (A B : Finset V) : (Γ.edgeDensity A B:ℝ)=(G.edgeDensity A B:ℝ)+(C.edgeDensity A B:ℝ) := by
  have eq : Γ.interedges A B=G.interedges A B∪C.interedges A B := by
    ext z; simp only [SimpleGraph.mem_interedges_iff,mem_union,part]; tauto
  have dj : Disjoint (G.interedges A B) (C.interedges A B) := by
    apply disjoint_left.mpr
    intro z g c
    exact dis _ _ (G.mem_interedges_iff.mp g).2.2 (C.mem_interedges_iff.mp c).2.2
  simp only [SimpleGraph.edgeDensity_def,eq,card_union_of_disjoint dj]
  push_cast
  ring

theorem target (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (d e : ℝ)
    (lower : Lower A B (row G) e d) (X Y : Finset V) (xb : X⊆A) (yb : Y⊆B)
    (xl : e*A.card≤X.card) (yl : e*B.card≤Y.card) (xp : 0<(X.card:ℝ)) (yp : 0<(Y.card:ℝ)) :
    d≤(G.edgeDensity X Y:ℝ) := by
  have h := lower X xb xl Y yb yl
  rw [←density_mul, mul_right_comm d] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h yp) xp

/-- Recover two-sided control from lower bounds on both colors and an upper
bound on the host. The complementary lower bound can be negative. -/
theorem sampled (Γ G C : SimpleGraph V) [DecidableRel Γ.Adj] [DecidableRel G.Adj] [DecidableRel C.Adj]
    (part : ∀ x y,Γ.Adj x y ↔ G.Adj x y ∨ C.Adj x y) (dis : ∀ x y,G.Adj x y → ¬C.Adj x y)
    (A B : Finset V) (e p d δ k : ℝ) (ep : 0<e) (e1 : e≤1) (ap : A.Nonempty) (bp : B.Nonempty)
    (lo : Lower A B (row G) e (d-δ)) (co : Lower A B (row C) e (p-d-δ))
    (host : ∀ X⊆A,∀ Y⊆B,e*A.card≤X.card → e*B.card≤Y.card → (Γ.edgeDensity X Y:ℝ)≤p+k)
    (kn : 0≤k) (err : 2*(δ+k)≤e*p) :
    RegularPair G p e A B ∧ d-(δ+k)≤(G.edgeDensity A B:ℝ) := by
  apply sandwich G A B e p d (δ+k) ap bp ep e1 err
  intro X hx Y hy lx ly
  have xp := (mul_pos ep (Nat.cast_pos.mpr (card_pos.mpr ap))).trans_le lx
  have yp := (mul_pos ep (Nat.cast_pos.mpr (card_pos.mpr bp))).trans_le ly
  have g := target G A B _ e lo X Y hx hy lx ly xp yp
  have c := target C A B _ e co X Y hx hy lx ly xp yp
  have h := host X hx Y hy lx ly
  rw [split Γ G C part dis] at h
  constructor <;> linarith only [g,c,h,kn]

end SamplingComplement
