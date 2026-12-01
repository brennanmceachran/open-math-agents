import contributions.Erdos559.ExpanderTreeStep

namespace ExpanderTreeLeaf
open Finset JointExpander ExpanderTreeExtension ExpanderTreeStep
variable {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) [DecidableRel T.Adj]

structure Placement (U : Finset V) (s d : ℕ) where
  f : W ↪ V
  inside : ∀ x,f x∈U
  edges : ∀ {a b},T.Adj a b → G.Adj (f a) (f b)
  r : V → ℕ
  cap : ∀ x∈U,r x≤d
  fresh : ∀ x∉univ.map f,r x=d
  credit : ∀ x,d≤r (f x)+T.degree x
  feasible : Feasible G U (univ.map f) r s

theorem degree_remove (v : W) (a : ↑({v}ᶜ : Set W)) :
    (T.induce {v}ᶜ).degree a = ((T.neighborFinset a.val).erase v).card := by
  classical
  have h := congrArg card (SimpleGraph.map_neighborFinset_induce (G:=T) a)
  rw [card_map,SimpleGraph.card_neighborFinset_eq_degree] at h
  rw [h]
  congr 1
  ext x
  simp [and_comm]

/-- Extend a placement on a tree with a leaf removed. -/
theorem attach (U : Finset V) (s d : ℕ) (xp : Expands G U s (d+1))
    (v p : W) (adj : T.Adj v p) (only : ∀ x,T.Adj v x → x=p)
    (pdeg : T.degree p≤d) (room : 2*(Fintype.card W-1)+1≤ s)
    (P : Placement G (T.induce {v}ᶜ) U s d) : Nonempty (Placement G T U s d) := by
  classical
  let W' := ({v}ᶜ : Set W)
  have pv : p≠v := adj.ne.symm
  let a : W' := ⟨p,pv⟩
  let used := univ.map P.f
  have coeDegree : (T.induce {v}ᶜ).degree a+1=T.degree p := by
    rw [degree_remove, card_erase_add_one]
    · exact SimpleGraph.card_neighborFinset_eq_degree ..
    · exact (T.mem_neighborFinset _ _).mpr adj.symm
  have need : 0<P.r (P.f a) := by have := P.credit a; omega
  have usedcard : used.card=Fintype.card W-1 := by
    rw [show used.card=(univ.map P.f).card from rfl,card_map,card_univ,Fintype.card_compl_set]; simp
  obtain ⟨y,free,e,feas⟩ := step G U used s d P.r (P.f a) xp P.cap (by omega) P.feasible (P.inside a) need
  obtain ⟨yu,yn⟩ := mem_sdiff.mp free
  have usedf (w : W') : P.f w∈used := mem_map.mpr ⟨w,mem_univ _,rfl⟩
  let f (w : W) := if h : w=v then y else P.f ⟨w,h⟩
  have fv : f v=y := by simp [f]
  have fo (w : W') : f w.val=P.f w := dif_neg (show w.val≠v from w.property)
  have inj : Function.Injective f := by
    intro u w eq
    by_cases uv : u=v
    · subst u
      by_contra wv
      have w' : w≠v := Ne.symm wv
      rw [fv,fo ⟨w,w'⟩] at eq
      exact yn (eq ▸ usedf ⟨w,w'⟩)
    · by_cases wv : w=v
      · subst w
        rw [fo ⟨u,uv⟩,fv] at eq
        exact (yn (eq ▸ usedf ⟨u,uv⟩)).elim
      · rw [fo ⟨u,uv⟩,fo ⟨w,wv⟩] at eq
        exact congrArg Subtype.val (P.f.injective eq)
  let emb : W ↪ V := ⟨f,inj⟩
  have rangeEq : univ.map emb=insert y used := by
    ext x
    constructor
    · rintro hx
      obtain ⟨w,_,rfl⟩ := mem_map.mp hx
      by_cases h : w=v
      · subst w; exact mem_insert.mpr (Or.inl fv)
      · apply mem_insert_of_mem
        change f w∈used
        rw [fo ⟨w,h⟩]; exact usedf ⟨w,h⟩
    · intro hx
      rcases mem_insert.mp hx with rfl|mem
      · exact mem_map.mpr ⟨v,mem_univ _,fv⟩
      · obtain ⟨w,_,rfl⟩ := mem_map.mp mem
        exact mem_map.mpr ⟨w.val,mem_univ _,fo w⟩
  let r' := Function.update P.r (P.f a) (P.r (P.f a)-1)
  refine ⟨⟨emb,?_,?_,r',?_,?_,?_,?_⟩⟩
  · intro w; change f w∈U; by_cases h : w=v
    · subst w; exact fv.symm ▸ yu
    · exact (fo ⟨w,h⟩).symm ▸ P.inside ⟨w,h⟩
  · intro x w edge
    change G.Adj (f x) (f w)
    by_cases xv : x=v
    · subst x; rw [only w edge,fv,fo a]; exact e.symm
    · by_cases wv : w=v
      · subst w; rw [only x edge.symm,fo a,fv]; exact e
      · rw [fo ⟨x,xv⟩,fo ⟨w,wv⟩]; exact P.edges edge
  · intro x hx
    by_cases h : x=P.f a
    · subst x; rw [show r' (P.f a)=P.r (P.f a)-1 from Function.update_self ..]; exact (Nat.sub_le ..).trans (P.cap _ hx)
    · exact (Function.update_of_ne h _ _).le.trans (P.cap _ hx)
  · intro x hx
    rw [rangeEq,mem_insert,not_or] at hx
    have ne : x≠P.f a := fun eq => hx.2 (eq ▸ usedf a)
    exact (Function.update_of_ne ne _ _).trans (P.fresh x hx.2)
  · intro w
    change d≤r' (f w)+T.degree w
    by_cases wv : w=v
    · subst w; rw [fv,show r' y=P.r y from Function.update_of_ne (show y≠P.f a from fun eq => yn (eq ▸ usedf a)) _ _,P.fresh y yn]; omega
    · let b : W' := ⟨w,wv⟩
      rw [fo b]
      have old := P.credit b
      by_cases ba : b=a
      · have wp : w=p := congrArg Subtype.val ba
        rw [ba,wp,show r' (P.f a)=P.r (P.f a)-1 from Function.update_self ..]
        rw [ba] at old
        omega
      · rw [show r' (P.f b)=P.r (P.f b) from Function.update_of_ne (P.f.injective.ne ba) _ _]
        have lim : (T.induce {v}ᶜ).degree b≤T.degree w := by
          rw [degree_remove,←SimpleGraph.card_neighborFinset_eq_degree]
          exact card_le_card (erase_subset ..)
        omega
  · rw [rangeEq]; exact feas

#print axioms attach
end ExpanderTreeLeaf
