import contributions.Erdos559.BicliqueTransversal
import contributions.Erdos559.TreeBlowupDichotomy

namespace RedTransversal
open Finset BicliqueLists TreeBlowupDichotomy
variable {V W : Type*} [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W]
variable (F : SimpleGraph W) [DecidableRel F.Adj] (red blue : SimpleGraph V) [DecidableRel red.Adj]

theorem embed (L : W → Finset V) (s D : ℕ) (sp : 0<s) (deg : ∀ w,F.degree w≤D)
    (room : ∀ w,(2*s)^D*(D*s+1)≤(L w).card)
    (dis : Pairwise (fun a b => Disjoint (L a) (L b)))
    (cover : ∀ a b,F.Adj a b → ∀ x∈L a,∀ y∈L b,red.Adj x y ∨ blue.Adj x y)
    (none : ∀ a b,F.Adj a b → ¬CompletePair blue L s a b) :
    ∃ f : W ↪ V,(∀ w,f w∈L w) ∧ ∀ a b,F.Adj a b → red.Adj (f a) (f b) := by
  classical
  have joint (a b) (ab : F.Adj a b) : Joined red (L a) (L b) s := by
    intro X xa Y yb sx sy
    by_contra! neg
    exact none a b ab ⟨X,xa,Y,yb,sx,sy,fun x hx y hy =>
      (cover a b ab x (xa hx) y (yb hy)).resolve_left (neg x hx y hy)⟩
  have cap (a : W) (_ : a∈(univ:Finset W)) :
      (2*s)^((F.neighborFinset a)∩univ).card*(D*s+1)≤(L a).card := by
    simp only [inter_univ,F.card_neighborFinset_eq_degree]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (deg a))).trans (room a)
  obtain ⟨f,hf,edge⟩ := BicliqueTransversal.extend F red L s D sp deg joint univ L (fun _ _ => Subset.rfl) cap
  refine ⟨⟨f,?_⟩,fun w => hf w (mem_univ _),fun a b => edge a (mem_univ _) b (mem_univ _)⟩
  intro a b eq
  by_contra ne
  exact disjoint_left.mp (dis ne) (hf a (mem_univ _)) (eq ▸ hf b (mem_univ _))

#print axioms embed
end RedTransversal
