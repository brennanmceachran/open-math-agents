import contributions.Erdos559.JointTreeRamsey

/-! A finite quantitative tree-versus-multipartite Ramsey lemma. Failure to
embed a fixed tree in every remaining set supplies a small set with few
neighbors. Accumulate these sets until one whole part is available. -/
namespace TreeMultipartite
open Finset JointExpander
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]

def CopyIn (U : Finset V) := ∃ f : W ↪ V, (∀ a,f a∈U) ∧ ∀ a b,T.Adj a b → G.Adj (f a) (f b)

theorem mono {A B : Finset V} (sub : A⊆B) (h : CopyIn G T A) : CopyIn G T B := by
  obtain ⟨f,inA,ed⟩ := h
  exact ⟨f,fun a => sub (inA a),ed⟩

theorem part (U : Finset V) (s d m : ℕ) (tree : T.IsTree) (degree : ∀ a,T.degree a ≤ d)
    (size : 2*(Fintype.card W-1)+1  ≤  s) (mp : 0 < m) (room : (d+2)*(m+s) ≤ U.card)
    (absent : ¬CopyIn G T U) :
    ∃ B⊆U, m ≤ B.card ∧ (closed G U B).card ≤ (d+2)*(m+s) := by
  classical
  let Q := U.powerset.filter (fun B => B.card ≤ m+s ∧ (closed G U B).card ≤ (d+2)*B.card)
  have empty : ∅∈Q := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,by simp [closed,neighbors]⟩
  obtain ⟨B,bQ,maxB⟩ := Q.exists_max_image card ⟨_,empty⟩
  obtain ⟨bp,bs,bc⟩ := mem_filter.mp bQ
  have bu := mem_powerset.mp bp
  refine ⟨B,bu,?_,bc.trans (Nat.mul_le_mul_left _ bs)⟩
  by_contra! small
  let A := U\closed G U B
  have inc : closed G U B⊆U := union_subset bu (filter_subset ..)
  have apos : A.Nonempty := by
    rw [←card_pos,show A.card=U.card-(closed G U B).card from card_sdiff_of_subset inc]
    have h := Nat.mul_lt_mul_of_pos_left (show B.card < m+s by omega) (show 0 < d+2 by omega)
    omega
  have bad : ¬Expands G A s (d+1) := fun h =>
    absent (mono G T (sdiff_subset : A⊆U) (ExpanderTreeEmbedding.embed G A s d apos h T tree degree size))
  unfold Expands at bad
  push Not at bad
  obtain ⟨X,xA,xs,fail⟩ := bad
  have dis : Disjoint B X := disjoint_left.mpr (fun x hb hx =>
    (mem_sdiff.mp (xA hx)).2 (mem_union_left _ hb))
  have uc := card_union_of_disjoint dis
  have bound : closed G U (B∪X) ⊆ closed G U B ∪ (X ∪ neighbors G A X) := by
    intro v hv
    by_cases old : v∈closed G U B
    · exact mem_union_left _ old
    apply mem_union_right
    rcases mem_union.mp hv with own|near
    · rcases mem_union.mp own with b|x
      · exact (old (mem_union_left _ b)).elim
      · exact mem_union_left _ x
    · obtain ⟨vu,w,hw,edge⟩ := mem_filter.mp near
      rcases mem_union.mp hw with b|x
      · exact (old (mem_union_right _ (mem_filter.mpr ⟨vu,w,b,edge⟩))).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vu,old⟩,w,x,edge⟩)
  have b1 := (card_le_card bound).trans (card_union_le ..)
  have b2 := card_union_le X (neighbors G A X)
  have qq : B∪X∈Q := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (union_subset bu (xA.trans sdiff_subset)),by omega,?_⟩
    rw [uc,Nat.mul_add]
    nlinarith only [bc,b1,b2,fail]
  have max := maxB _ qq
  have nz : X.card≠0 := fun h => by simp [h] at fail
  omega

/-- Parts of size at least m cost only (d+2)(m+s) vertices apiece,
where s is the expansion cutoff for the missing tree. -/
theorem parts (U : Finset V) (s d m q : ℕ) (tree : T.IsTree) (degree : ∀ a,T.degree a ≤ d)
    (size : 2*(Fintype.card W-1)+1  ≤  s) (mp : 0 < m)
    (room : q*((d+2)*(m+s)) ≤ U.card) (absent : ¬CopyIn G T U) :
    ∃ P : Fin q → Finset V, (∀ i,P i⊆U ∧ m ≤ (P i).card) ∧
      ∀ i j,i≠j → Disjoint (P i) (P j) ∧ ∀ a∈P i,∀ b∈P j,¬G.Adj a b := by
  induction q generalizing U with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ q ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨B,bu,bm,cost⟩ := part G T U s d m tree degree size mp (by omega) absent
    let A := U\closed G U B
    have inc : closed G U B⊆U := union_subset bu (filter_subset ..)
    have ac : A.card=U.card-(closed G U B).card := card_sdiff_of_subset inc
    obtain ⟨P,sets,cross⟩ := ih A (by omega) (fun h => absent (mono G T sdiff_subset h))
    have gap (j) : Disjoint B (P j) ∧ ∀ a∈B,∀ b∈P j,¬G.Adj a b := by
      constructor
      · exact disjoint_left.mpr (fun v vb vj => (mem_sdiff.mp ((sets j).1 vj)).2 (mem_union_left _ vb))
      · intro a aa b bb e
        obtain ⟨bin,bout⟩ := mem_sdiff.mp ((sets j).1 bb)
        exact bout (mem_union_right _ (mem_filter.mpr ⟨bin,a,aa,e⟩))
    refine ⟨Fin.cases B P,?_,?_⟩
    · intro i; refine Fin.cases ⟨bu,bm⟩ (fun j => ⟨(sets j).1.trans sdiff_subset,(sets j).2⟩) i
    · intro i; refine Fin.cases ?_ ?_ i
      · intro j; refine Fin.cases (fun ne => (ne rfl).elim) (fun t _ => gap t) j
      · intro t j; refine Fin.cases ?_ ?_ j
        · intro _; exact ⟨(gap t).1.symm,fun a ha b hb e => (gap t).2 b hb a ha e.symm⟩
        · intro w ne; exact cross t w (fun h => ne (congrArg Fin.succ h))

#print axioms parts
end TreeMultipartite
