import contributions.Erdos559.TreeBagSize
import contributions.Erdos559.TreeBlowupLists

/-! The blue blow-up lift of Kamčev–Liebenau–Wood–Yepremyan, Lemma 3.2
(Draganić–Petrova Appendix A.5). -/
namespace TreeBlueLift
open Finset TreeBags TreeTruncation
variable {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (tree : T.IsTree) (root : W) (G : SimpleGraph V)

theorem lift (d k : ℕ) (dp : 0<d) (degree : ∀ x,T.degree x≤d)
    (fiber : Node T root → Finset V)
    (dis : Pairwise (fun i j => Disjoint (fiber i) (fiber j)))
    (clique : ∀ i,(fiber i:Set V).Pairwise G.Adj)
    (big : ∀ i,(d^2+d)*k≤(fiber i).card)
    (pairs : ∀ i, i≠base T root →
      ∃ L⊆fiber (up T tree root i),∃ R⊆fiber i,
        (d^2+d)*k≤L.card ∧ (d^2+d)*k≤R.card ∧ ∀ a∈L,∀ b∈R,G.Adj a b) :
    ∃ f : (W × Fin k) ↪ V, (∀ w,f w∈fiber (slot T tree root w.1)) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → G.Adj (f a) (f b) := by
  classical
  let base' := base T root
  have full (i : Node T root) : ∃ L⊆fiber (up T tree root i),∃ R⊆fiber i,
        (d^2+d)*k≤L.card ∧ (d^2+d)*k≤R.card ∧ (i≠base' → ∀ a∈L,∀ b∈R,G.Adj a b) := by
    by_cases h : i=base'
    · exact ⟨_,Subset.rfl,_,Subset.rfl,big _,big _,fun ne => (ne h).elim⟩
    · obtain ⟨L,li,R,ri,l,r,c⟩ := pairs i h
      exact ⟨L,li,R,ri,l,r,fun _ => c⟩
  choose L li R ri lb rb edge using full
  let list (x : W) := if x=root then fiber base' else if odd : T.dist root x%2=1
    then L ⟨x,Or.inr odd⟩ else R (slot T tree root x)
  have inside (x) : list x⊆fiber (slot T tree root x) := by
    by_cases eq : x=root
    · subst x; simp [list,base',slot_root]
    · by_cases odd : T.dist root x%2=1
      · simpa only [list,if_neg eq,dif_pos odd,slot] using li ⟨x,Or.inr odd⟩
      · simpa only [list,if_neg eq,dif_neg odd] using ri (slot T tree root x)
  have large (x) : (d^2+d)*k≤(list x).card := by
    dsimp only [list]; split
    · exact big _
    · split
      · exact lb _
      · exact rb _
  have cross (x : W) (ne : x≠root) (different : slot T tree root x≠slot T tree root (parent T tree root x)) :
      ∀ a∈list x,∀ b∈list (parent T tree root x),G.Adj a b := by
    let p := parent T tree root x
    have slots := edge_slots T tree root ne
    by_cases odd : T.dist root x%2=1
    · simp only [odd,dif_pos] at slots
      exact (different slots).elim
    · simp only [odd,dif_neg] at slots
      obtain ⟨po,sx,_⟩ := slots
      have pn := odd_ne_root T root po
      change p≠root at pn
      change T.dist root p%2=1 at po
      let i : Node T root := ⟨p,Or.inr po⟩
      have nb : i≠base' := fun h => pn (congrArg Subtype.val h)
      have lx : list x=R i := by simp only [list,if_neg ne,dif_neg odd,sx]; rfl
      have lp : list p=L i := by simp only [list,if_neg pn,dif_pos po]; rfl
      intro a ha b hb
      rw [lx] at ha; change b∈list p at hb; rw [lp] at hb
      exact (edge i nb b hb a ha).symm
  obtain ⟨f,mem,ok⟩ := TreeBlowupLists.lift T G k (slot T tree root) fiber list dis inside
    (fun x => (Nat.mul_le_mul_right k (TreeBagSize.slot_size T tree root d dp degree _)).trans (large x))
    clique (by
      intro a b ab diff
      rcases edge_orient T tree root ab with ⟨rfl,ne⟩|⟨rfl,ne⟩
      · exact cross _ ne diff
      · intro u hu v hv; exact (cross _ ne (Ne.symm diff) v hv u hu).symm)
  exact ⟨f,fun w => inside _ (mem w),ok⟩

#print axioms lift
end TreeBlueLift
