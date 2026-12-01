import contributions.Erdos559.SteinerRichBlowup
import contributions.Erdos559.SteinerJointScale
import contributions.Erdos559.JointTreeRamsey

/-! Actual uncolored tree blow-ups in the same random hosts as Definition 5.14. -/
namespace SteinerLayerTrees
open Finset Filter Real SteinerSampling SteinerLayerDegrees SteinerRichBlocks SteinerPowerHost
variable {V : Type} [Fintype V] [DecidableEq V] {z : ℕ}

theorem embed (M : Fin z → Finset (Finset V)) (X : Finset (Tag z (Finset V)))
    (Y : Finset (Finset V)) (i : Fin z) (S : Finset V) (k s d : ℕ)
    (sub : M i⊆Y) (dis : (M i:Set (Finset V)).PairwiseDisjoint id)
    (room : (2*(d+2)+2)*s≤(rich (M i) S k).card)
    (joint : JointExpander.Joint (layer M X i) (rich (M i) S k) s)
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (tree : T.IsTree) (deg : ∀ w,T.degree w≤d) (size : 2*(Fintype.card W-1)+1 ≤ s) :
    ∃ f : (W × Fin k) ↪ ↑S, (∃ g : W ↪ Finset V,
        (∀ w,g w∈rich (M i) S k ∧ ∀ j,(f (w,j):V)∈g w) ∧
        ∀ a b,T.Adj a b → (layer M X i).Adj (g a) (g b)) ∧ ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) →
      (gamma M X Y).Adj (f a) (f b) := by
  classical
  let R := rich (M i) S k
  obtain ⟨g,whereG,adjG⟩ := JointTreeRamsey.embed (layer M X i) T R s d tree deg size room joint
  let inRich : W ↪ ↑R := ⟨fun w => ⟨g w,whereG w⟩,fun a b h => g.injective (congrArg Subtype.val h)⟩
  let lift := inRich.prodMap (Function.Embedding.refl (Fin k))
  obtain ⟨f,infiber,ok⟩ := SteinerRichBlowup.embed Y M X i S k sub dis
  refine ⟨lift.trans f,⟨g,fun w => ⟨whereG w,fun j => infiber (lift (w,j))⟩,adjG⟩,?_⟩
  intro a b ne h
  apply ok (lift a) (lift b) (lift.injective.ne ne)
  rcases h with same|edge
  · exact Or.inl (congrArg inRich same)
  · right
    let F := (layer M X i).induce (R:Set (Finset V))
    have e : F.Adj (inRich a.1) (inRich b.1) := adjG _ _ edge
    exact ⟨SimpleGraph.Walk.cons e .nil,by change 1≤3; decide⟩

theorem layer_joint (M : Fin z → Finset (Finset V)) (X : Finset (Tag z (Finset V)))
    (i : Fin z) (R : Finset (Finset V)) (sub : R⊆M i) (s : ℕ)
    (hit : ∀ A⊆M i,∀ D⊆M i,Disjoint A D → s≤A.card → s≤D.card →
      ∃ a∈A,∃ d∈D,(i,({a,d}:Finset (Finset V)))∈X) :
    JointExpander.Joint (layer M X i) R s := by
  intro A aR D dR dis la ld
  obtain ⟨a,ha,d,hd,t⟩ := hit A (aR.trans sub) D (dR.trans sub) dis la ld
  exact ⟨a,ha,d,hd,sub (aR ha),sub (dR hd),fun eq => disjoint_left.mp dis ha (eq ▸ hd),t⟩

#print axioms embed
end SteinerLayerTrees
