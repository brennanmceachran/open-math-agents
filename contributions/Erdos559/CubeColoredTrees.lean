import contributions.Erdos559.RedCubeEmbedding

namespace CubeColoredTrees
open Finset JointExpander TreeBlowupDichotomy
variable {B V : Type} [DecidableEq B] [DecidableEq V] [Nonempty V]

def Universal (G : SimpleGraph V) (U : Finset B) (L : B → Finset V) (k n d : ℕ) :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    Fintype.card W≤n → T.IsTree → (∀ x,T.degree x≤d) →
    ∃ f : (W × Fin k) ↪ V,(∀ w,∃ i∈U,f w∈L i) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → G.Adj (f a) (f b)

def width (d k : ℕ) := (d^2+d)*k
def listSize (d k : ℕ) := max (width d k) ((2*width d k)^((d+1)*k)*(((d+1)*k)*width d k+1))
def order (k d j n : ℕ) := max (20*n*d^2*(2*k+1))
  (5*d^2*(2*k+1)*((2*(d+2)+2)*max j (2*n)+(2*k+1)*j))

noncomputable def labels (k : ℕ) : Option (Bool × Fin k) ≃ Fin (2*k+1) :=
  Fintype.equivFinOfCardEq (by simp)

theorem one_color (H : SimpleGraph B) [DecidableRel H.Adj] (red blue : SimpleGraph V)
    [DecidableRel red.Adj] (U : Finset B) (L : B → Finset V) (k d j n : ℕ)
    (kp : 0<k) (dp : 0<d) (jp : 0<j) (np : 0<n) (joint : Joint H U j)
    (cap : order k d j n≤U.card) (dis : (U:Set B).PairwiseDisjoint L)
    (clique : ∀ i∈U,blue.IsClique (L i:Set V)) (size : ∀ i∈U,listSize d k≤(L i).card)
    (cube : ∀ a∈U,∀ b∈U,a≠b → (∃ w : H.Walk a b,w.length≤3) →
      ∀ x∈L a,∀ y∈L b,red.Adj x y ∨ blue.Adj x y) :
    Universal blue U L k n d ∨ Universal red U L k n d := by
  let q := 2*k+1
  let s := width d k
  have sp : 0<s := by dsimp [s,width]; positivity
  have first : 20*n*d^2*q≤U.card := (le_max_left ..).trans cap
  rcases dichotomy blue L U n d k q dp np (Nat.succ_pos _) first dis clique
    (fun i hi => (le_max_left ..).trans (size i hi)) with all|parts
  · exact Or.inl all
  · right
    obtain ⟨P,sub,cross⟩ := parts
    let key := labels k
    let A := P (key none)
    let Z (i : Bool × Fin k) := P (key (some i))
    let m := (2*(d+2)+2)*max j (2*n)
    have low (i) : m+(2*k+1)*j ≤ (P i).card := by
      have floor : 5*d^2*q*(m+(2*k+1)*j)≤U.card := (le_max_right ..).trans cap
      exact Nat.le_of_mul_le_mul_left (floor.trans (sub i).2) (by dsimp [q]; positivity)
    have room : m+2*k*(j-1)≤A.card := by
      apply le_trans _ (low _)
      have mul := Nat.mul_le_mul (show 2*k≤2*k+1 by omega) (Nat.sub_le j 1)
      omega
    have per (i) : m+(j-1)≤(Z i).card := by
      apply le_trans _ (low _)
      have h : j≤(2*k+1)*j := Nat.le_mul_of_pos_left j (by omega)
      omega
    have sep (i) : Disjoint A (Z i) := (cross _ _ (key.injective.ne (by simp))).1
    have dd : Pairwise (fun i h => Disjoint (Z i) (Z h)) :=
      fun i h ne => (cross _ _ (key.injective.ne (by simpa using ne))).1
    intro W fw dw T dt ord tree deg
    exact RedCubeEmbedding.embed H red blue U A k d j s n Z L jp sp joint (sub _).1
      (fun i => (sub _).1) sep dd room per dis (fun i hi => (le_max_right ..).trans (size i hi))
      (fun i t ne => (cross _ _ (key.injective.ne (by simpa using ne))).2)
      cube T tree deg ord

#print axioms one_color
end CubeColoredTrees
