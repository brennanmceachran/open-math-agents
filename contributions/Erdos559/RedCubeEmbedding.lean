import contributions.Erdos559.RedTransversal
import contributions.Erdos559.TreeStrongProduct
import contributions.Erdos559.RedTreeScaffold
import contributions.Erdos559.JointStars

namespace RedCubeEmbedding
open Finset JointExpander TreeBlowupDichotomy
variable {B V : Type} [DecidableEq B] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph B) [DecidableRel H.Adj] (red blue : SimpleGraph V) [DecidableRel red.Adj]

theorem embed (U A : Finset B) (k d j s n : ℕ) (parts : Bool × Fin k → Finset B)
    (L : B → Finset V) (jp : 0<j) (sp : 0<s) (joint : Joint H U j)
    (au : A⊆U) (subs : ∀ i,parts i⊆U) (sep : ∀ i,Disjoint A (parts i))
    (dis : Pairwise (fun i t => Disjoint (parts i) (parts t)))
    (capacity : (2*(d+2)+2)*max j (2*n)+2*k*(j-1)≤A.card)
    (leaf : ∀ i,(2*(d+2)+2)*max j (2*n)+(j-1)≤(parts i).card)
    (fiberDis : (U:Set B).PairwiseDisjoint L)
    (fiberSize : ∀ a∈U,(2*s)^((d+1)*k)*(((d+1)*k)*s+1)≤(L a).card)
    (none : ∀ i t,i≠t → ∀ a∈parts i,∀ b∈parts t,¬CompletePair blue L s a b)
    (cube : ∀ a∈U,∀ b∈U,a≠b → (∃ w : H.Walk a b,w.length≤3) →
      ∀ x∈L a,∀ y∈L b,red.Adj x y ∨ blue.Adj x y)
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (tree : T.IsTree) (degree : ∀ w,T.degree w≤d) (ord : Fintype.card W≤n) :
    ∃ f : (W × Fin k) ↪ V,(∀ w,∃ i∈U,f w∈L i) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → red.Adj (f a) (f b) := by
  classical
  let b := max j (2*n)
  let m := (2*(d+2)+2)*b
  obtain ⟨C,ca,cs,g,sys⟩ := JointStars.build H U A parts j m joint au subs sep
    (by simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using capacity) leaf
  have jc : Joint H C b := fun X hx Y hy ds lx ly =>
    joint X ((hx.trans ca).trans au) Y ((hy.trans ca).trans au) ds ((le_max_left ..).trans lx) ((le_max_left ..).trans ly)
  have : Nonempty W := tree.connected.nonempty
  have pos := Fintype.card_pos (α:=W)
  have lim : 2*(Fintype.card W-1)+1≤b := by dsimp [b]; omega
  obtain ⟨center,ins,edges⟩ := JointTreeRamsey.embed H T C b d tree degree lim cs.ge jc
  let root : W := Classical.choice inferInstance
  let color (w : W) := decide (T.dist root w%2=1)
  have proper (a b) (ab : T.Adj a b) : color a≠color b := by
    have h := tree.dist_eq_dist_add_one_of_adj root ab
    simp only [color,ne_eq,decide_eq_decide]; omega
  obtain ⟨f,inP,paths⟩ := RedTreeScaffold.scaffold T H k color proper center edges C ins parts dis g
    (fun i => (sys i).1) (fun i => (sys i).2)
  let F := TreeStrongProduct.blowup T k
  have inU (w) : f w∈U := subs _ (inP w)
  obtain ⟨v,mem,ok⟩ := RedTransversal.embed F red blue (fun w => L (f w)) s ((d+1)*k) sp
    (TreeStrongProduct.degree T k d degree) (fun w => fiberSize _ (inU w))
    (fun a b ne => fiberDis (inU a) (inU b) (f.injective.ne ne))
    (fun a b ab => cube _ (inU a) _ (inU b) (f.injective.ne ab.ne) (paths a b ab.1 ab.2).2)
    (fun a b ab => none _ _ (paths a b ab.1 ab.2).1 _ (inP a) _ (inP b))
  exact ⟨v,fun w => ⟨_,inU w,mem w⟩,fun a b ne adj => ok a b ⟨ne,adj⟩⟩

#print axioms embed
end RedCubeEmbedding
