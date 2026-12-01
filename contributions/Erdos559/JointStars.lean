import contributions.Erdos559.JointExpander

/-! Disjoint star systems in a joint graph (red case of Theorem 6.3).
Greedy simultaneous extension loses at most q(s−1) possible centers. -/
namespace JointStars
open Finset JointExpander
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I] (G : SimpleGraph V)

def System (A : Finset V) (B : I → Finset V) (g : I → V → V) :=
  ∀ i,(A:Set V).InjOn (g i) ∧ ∀ a∈A,g i a∈B i ∧ G.Adj a (g i a)

theorem build (U A : Finset V) (B : I → Finset V) (s m : ℕ) (joint : Joint G U s)
    (au : A⊆U) (bu : ∀ i,B i⊆U) (sep : ∀ i,Disjoint A (B i))
    (room : m+Fintype.card I*(s-1)≤A.card) (leafRoom : ∀ i,m+(s-1)≤(B i).card) :
    ∃ C⊆A,C.card=m ∧ ∃ g : I → V → V,System G C B g := by
  classical
  let Q := A.powerset.filter (fun C => C.card ≤ m ∧ ∃ g,System G C B g)
  have empty : ∅∈Q := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _),by simp,fun _ x => x,by simp [System]⟩
  obtain ⟨C,mem,maxC⟩ := Q.exists_max_image card ⟨_,empty⟩
  obtain ⟨cp,small,g,sys⟩ := mem_filter.mp mem
  have ca := mem_powerset.mp cp
  refine ⟨C,ca,?_,g,sys⟩
  by_contra ne
  have lt : C.card < m := by omega
  let R := A\C
  let F (i) := B i\C.image (g i)
  let bad (i) := R.filter (fun a => ∀ b∈F i,¬G.Adj a b)
  have available (i) : s≤(F i).card := by
    have inc : C.image (g i)⊆B i := image_subset_iff.mpr (fun a ha => ((sys i).2 a ha).1)
    have bound := card_image_le (s:=C) (f:=g i)
    have cap := leafRoom i
    rw [show (F i).card=(B i).card-(C.image (g i)).card from card_sdiff_of_subset inc]
    omega
  have few (i) : (bad i).card ≤ s-1 := by
    by_contra! h
    have ar : bad i⊆A := (filter_subset ..).trans sdiff_subset
    have br : F i⊆B i := sdiff_subset
    obtain ⟨a,ha,b,hb,e⟩ := joint (bad i) (ar.trans au) (F i) (br.trans (bu i))
      ((sep i).mono ar br) (by omega) (available i)
    exact (mem_filter.mp ha).2 b hb e
  have sum : (univ.biUnion bad).card≤Fintype.card I*(s-1) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=univ) (fun i _ => few i)
  have rcard : R.card=A.card-C.card := card_sdiff_of_subset ca
  have outside : ¬R⊆univ.biUnion bad := fun inc => by have := card_le_card inc; omega
  obtain ⟨a,ha,good⟩ := not_subset.mp outside
  have ok (i) : ∃ b∈F i,G.Adj a b := by
    by_contra! h
    exact good (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨ha,h⟩⟩)
  choose b hb edge using ok
  have ac := (mem_sdiff.mp ha).2
  let f (i) := Function.update (g i) a (b i)
  have larger : insert a C∈Q := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp ha).1 ca),by rw [card_insert_of_notMem ac]; omega,f,?_⟩
    intro i
    have tail (x) (hx : x∈C) : f i x=g i x := Function.update_of_ne (show x≠a from fun eq => ac (eq ▸ hx)) _ _
    have first : f i a=b i := Function.update_self ..
    have fresh (x) (hx : x∈C) : b i≠g i x :=
      fun eq => (mem_sdiff.mp (hb i)).2 (mem_image.mpr ⟨x,hx,eq.symm⟩)
    constructor
    · intro x hx y hy eq
      rcases mem_insert.mp hx with rfl|xc <;> rcases mem_insert.mp hy with rfl|yc
      · rfl
      · exact (fresh _ yc (first.symm.trans (eq.trans (tail _ yc)))).elim
      · exact (fresh _ xc (first.symm.trans (eq.symm.trans (tail _ xc)))).elim
      · exact (sys i).1 xc yc ((tail _ xc).symm.trans (eq.trans (tail _ yc)))
    · intro x hx
      rcases mem_insert.mp hx with rfl|xc
      · rw [first]; exact ⟨(mem_sdiff.mp (hb i)).1,edge i⟩
      · rw [tail _ xc]; exact (sys i).2 x xc
  have h := maxC _ larger
  rw [card_insert_of_notMem ac] at h
  omega

#print axioms build
end JointStars
