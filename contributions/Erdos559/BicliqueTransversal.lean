import contributions.Erdos559.BicliqueLists

namespace BicliqueTransversal
open Finset BicliqueLists
variable {W V : Type*} [Fintype W] [DecidableEq W] [DecidableEq V] [Nonempty V]
    (F : SimpleGraph W) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem extend (A : W → Finset V) (s D : ℕ) (sp : 0 < s)
    (deg : ∀ w,F.degree w≤D) (joint : ∀ a b,F.Adj a b → Joined G (A a) (A b) s)
    (U : Finset W) : ∀ L : W → Finset V, (∀ a∈U,L a⊆A a) →
      (∀ a∈U,(2*s)^((F.neighborFinset a)∩U).card*(D*s+1)≤(L a).card) →
      ∃ f : W → V,(∀ a∈U,f a∈L a) ∧ ∀ a∈U,∀ b∈U,F.Adj a b → G.Adj (f a) (f b) := by
  classical
  induction U using Finset.induction_on with
  | empty => intro L _ _; exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp⟩
  | @insert a R out ih =>
    intro L sub room
    let N := F.neighborFinset a ∩ R
    let r (w : W) := (2*s)^((F.neighborFinset w)∩R).card*(D*s+1)
    let bad (w : W) := (L a).filter (fun x => (hits G (L w) x).card<r w)
    have pos (w) : 0<r w := by dsimp [r]; positivity
    have large {w} (h : F.Adj a w) (win : w∈R) : 2*s*r w≤(L w).card := by
      have adj := (F.mem_neighborFinset w a).mpr h.symm
      have eq : F.neighborFinset w ∩ insert a R = insert a (F.neighborFinset w ∩ R) := by
        ext x; simp only [mem_inter,mem_insert]; grind
      have cnt := room w (mem_insert_of_mem win)
      rw [eq,card_insert_of_notMem (fun e => out (mem_inter.mp e).2),pow_succ] at cnt
      dsimp [r]; nlinarith only [cnt]
    have count (w) (wn : w∈N) : (bad w).card ≤ s := by
      obtain ⟨nb,win⟩ := mem_inter.mp wn
      have adj := (F.mem_neighborFinset a w).mp nb
      exact (few_bad G _ _ _ _ s (r w) sp (pos w) (joint a w adj) (sub a (mem_insert_self ..))
        (sub w (mem_insert_of_mem win)) (large adj win)).le
    have bound : (N.biUnion bad).card ≤ D*s := by
      apply card_biUnion_le.trans
      calc _ ≤ ∑ _w∈N,s := sum_le_sum count
           _ ≤ _ := by
             have h := (card_le_card (inter_subset_left (s₁:=F.neighborFinset a) (s₂:=R))).trans
               ((F.card_neighborFinset_eq_degree a).le.trans (deg a))
             simpa using Nat.mul_le_mul_right s h
    have one : 1 ≤ (2*s)^((F.neighborFinset a)∩insert a R).card := Nat.succ_le_of_lt (pow_pos (by omega) _)
    have ineq := Nat.mul_le_mul_right (D*s+1) one
    have cnt := room a (mem_insert_self ..)
    have haveX : ¬L a⊆N.biUnion bad := fun h => by have := card_le_card h; omega
    obtain ⟨x,hx,safe⟩ := not_subset.mp haveX
    let M (w : W) := if F.Adj a w then hits G (L w) x else L w
    have subM (w) : M w⊆L w := by dsimp [M]; split; exact filter_subset ..; exact Subset.rfl
    have good (w) (hw : w∈R) : r w≤(M w).card := by
      by_cases adj : F.Adj a w
      · rw [show M w=hits G (L w) x from if_pos adj]
        by_contra! loss
        exact safe (mem_biUnion.mpr ⟨w,mem_inter.mpr ⟨(F.mem_neighborFinset ..).mpr adj,hw⟩,mem_filter.mpr ⟨hx,loss⟩⟩)
      · rw [show M w=L w from if_neg adj]
        have notA : a∉F.neighborFinset w := fun ha => adj ((F.mem_neighborFinset ..).mp ha).symm
        have eq : F.neighborFinset w∩insert a R=F.neighborFinset w∩R := by ext v; simp only [mem_inter,mem_insert]; grind
        have q := room w (mem_insert_of_mem hw)
        rwa [eq] at q
    obtain ⟨f,mem,ok⟩ := ih M (fun w hw => (subM w).trans (sub w (mem_insert_of_mem hw))) good
    let g := Function.update f a x
    have ga : g a=x := Function.update_self ..
    have gr (w) (hw : w∈R) : g w=f w := Function.update_of_ne (show w≠a from fun eq => out (eq ▸ hw)) _ _
    have link (w) (hw : w∈R) (adj : F.Adj a w) : G.Adj x (g w) := by
      have h := mem w hw
      rw [show M w=hits G (L w) x from if_pos adj] at h
      rw [gr _ hw]; exact (mem_filter.mp h).2
    refine ⟨g,?_,?_⟩
    · intro w hw; rcases mem_insert.mp hw with rfl|wr
      · rwa [ga]
      · rw [gr _ wr]; exact subM _ (mem _ wr)
    · intro u hu v hv edge
      rcases mem_insert.mp hu with rfl|ur
      · rw [ga]; exact link _ ((mem_insert.mp hv).resolve_left edge.ne.symm) edge
      · rcases mem_insert.mp hv with rfl|vr
        · rw [ga]; exact (link _ ur edge.symm).symm
        · rw [gr _ ur,gr _ vr]; exact ok u ur v vr edge

#print axioms extend
end BicliqueTransversal
