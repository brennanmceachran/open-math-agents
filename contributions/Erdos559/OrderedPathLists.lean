import contributions.Erdos559.OrderedBucketEmbedding
import contributions.Erdos559.CommonNeighborFixed

namespace OrderedPathLists
open Finset OrderedBucketEmbedding CommonNeighborLaw SteinerBinomialCoupling
variable {N : ℕ}
def eligible (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (U L : ℕ → Finset (Fin N))
    (i : ℕ) (f : ℕ → Fin N) (j : ℕ) :=
  if i=0 then (if j=0 then U j∩L i else ∅) else (U j∩L i).filter (G.Adj (f (i-1)))

def anchors (s f : ℕ → Fin N) (i : ℕ) : Finset (Fin N) :=
  if i=0 then ∅ else {s i,f (i-1)}

theorem loc (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (U L : ℕ → Finset (Fin N))
    (i : ℕ) (f : ℕ → Fin N) (j : ℕ) : eligible G U L i f j⊆U j∩L i := by
  unfold eligible
  split_ifs <;> first | exact Subset.rfl | exact empty_subset _ | exact filter_subset ..

theorem frequency (s f : ℕ → Fin N) (n d : ℕ) (x : Fin N) (inj : Set.InjOn f (range n : Finset ℕ))
    (external : ((range n).filter (fun i => s i=x)).card≤d) :
    ((range n).filter (fun i => x∈anchors s f i)).card≤d+1 := by
  classical
  let F := (range n).filter (fun i => i≠0 ∧ f (i-1)=x)
  have small : F.card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ar,az,ax⟩ := mem_filter.mp ha
    obtain ⟨br,bz,bx⟩ := mem_filter.mp hb
    have an := mem_range.mp ar
    have bn := mem_range.mp br
    have eq := inj (mem_range.mpr (show a-1<n by omega)) (mem_range.mpr (show b-1<n by omega)) (ax.trans bx.symm)
    omega
  have sub : (range n).filter (fun i => x∈anchors s f i)⊆((range n).filter (fun i => s i=x))∪F := by
    intro i hi
    obtain ⟨past,mem⟩ := mem_filter.mp hi
    by_cases zero : i=0
    · simp [anchors,zero] at mem
    · simp only [anchors,if_neg zero,mem_insert,mem_singleton] at mem
      exact mem.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨past,h.symm⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨past,zero,h.symm⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add external small))

theorem common (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (U L : ℕ → Finset (Fin N))
    (s f : ℕ → Fin N) (X : Finset (Finset (Fin N))) (sub : G≤graph X) (i j : ℕ) (non : i≠0)
    (near : ∀ y∈L i,(graph X).Adj (s i) y) :
    eligible G U L i f j⊆hits (graph X) {anchors s f i} univ := by
  classical
  intro y hy
  rw [eligible,if_neg non] at hy
  obtain ⟨hu,adj⟩ := mem_filter.mp hy
  simp only [hits,mem_filter,mem_univ,true_and,mem_singleton,exists_eq_left,anchors,if_neg non]
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact near _ (mem_inter.mp hu).2
  · rw [mem_singleton.mp hx]; exact sub adj

#print axioms frequency
#print axioms common
end OrderedPathLists
