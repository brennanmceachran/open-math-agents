import contributions.Erdos559.CubeColoredTrees
import contributions.Erdos559.CubeFiberRamsey

/-! A quantitative joint-graph version of Theorem 6.3 in Draganić–Petrova.
Uniform in the target tree. The fiber constant uses a greedy list embedding
in the red case and the truncated-tree lift in the blue case. -/
namespace CubeRamseyHost
open Finset CubeColoredTrees JointExpander
variable {I V : Type} [DecidableEq I] [LinearOrder V] [Nonempty V]

theorem enlarge {G : SimpleGraph V} {U B : Finset I} {A L : I → Finset V} {k n d : ℕ}
    (ub : B⊆U) (sub : ∀ i∈B,L i⊆A i) (win : Universal G B L k n d) :
    Universal G U A k n d := by
  intro W fw dw T dt ord tree deg
  obtain ⟨f,loc,ed⟩ := win W T ord tree deg
  refine ⟨f,?_,ed⟩
  intro w; obtain ⟨i,ib,here⟩ := loc w; exact ⟨i,ub ib,sub i ib here⟩

def fiberSize (d k : ℕ) := (listSize d k+listSize d k).choose (listSize d k)

theorem ramsey (H : SimpleGraph I) [DecidableRel H.Adj] (red blue : SimpleGraph V)
    [DecidableRel red.Adj] [DecidableRel blue.Adj] (U : Finset I) (A : I → Finset V)
    (k d j n : ℕ) (kp : 0<k) (dp : 0<d) (jp : 0<j) (np : 0<n)
    (joint : Joint H U j) (cap : 2*order k d j n≤U.card)
    (dis : (U:Set I).PairwiseDisjoint A) (sizes : ∀ i∈U,fiberSize d k≤(A i).card)
    (within : ∀ i∈U,∀ x∈A i,∀ y∈A i,x≠y → red.Adj x y ∨ blue.Adj x y)
    (across : ∀ i∈U,∀ t∈U,i≠t → (∃ w : H.Walk i t,w.length≤3) →
      ∀ x∈A i,∀ y∈A t,red.Adj x y ∨ blue.Adj x y) :
    Universal blue U A k n d ∨ Universal red U A k n d := by
  classical
  obtain ⟨B,bu,half,L,small,cl⟩ := CubeFiberRamsey.majority red blue U A (listSize d k) sizes within
  have smaller (i) (hi : i∈B) : L i⊆A i := (small i hi).1
  have len (i) (hi : i∈B) : listSize d k≤(L i).card := (small i hi).2.ge
  have enough : order k d j n≤B.card := by omega
  have cuts : Joint H B j := fun X hx Y hy => joint X (hx.trans bu) Y (hy.trans bu)
  have separate : (B:Set I).PairwiseDisjoint L :=
    fun i hi t ht ne => (dis (bu hi) (bu ht) ne).mono (smaller i hi) (smaller t ht)
  have cover (i) (ib : i∈B) (t) (tb : t∈B) (ne : i≠t) (walk : ∃ w : H.Walk i t,w.length≤3)
      (x) (hx : x∈L i) (y) (hy : y∈L t) :=
    across i (bu ib) t (bu tb) ne walk x (smaller _ ib hx) y (smaller _ tb hy)
  rcases cl with cl|cl
  · exact (one_color H red blue B L k d j n kp dp jp np cuts enough separate cl len cover).imp
      (enlarge bu smaller) (enlarge bu smaller)
  · exact (one_color H blue red B L k d j n kp dp jp np cuts enough separate cl len
      (fun i hi t ht ne w x hx y hy => (cover i hi t ht ne w x hx y hy).symm)).symm.imp
      (enlarge bu smaller) (enlarge bu smaller)

#print axioms ramsey
end CubeRamseyHost
