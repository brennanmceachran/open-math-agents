import OMAReductions.R_opg_behzads_conjecture_R1
import Mathlib

/-! Reduction by induction on the number of vertices. The two subgoals concern even and odd degree. Each is confined to graphs with no smaller regular target of the same degree admitting a locally injective homomorphism, and no cyclic labelling that gives the explicit edge-sum certificate. -/
namespace OMA.R_opg_behzads_conjecture_R1_H2_R2
open OMA.S_opg_behzads_conjecture
open scoped Classical Sym2

theorem via {V A : Type} [AddCommGroup A] (l : V → A) {e : Sym2 V} {v : V} (h : v∈e) :
    (Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) e = l v + l (Sym2.Mem.other h) := by
  conv_lhs => rw [←Sym2.other_spec h]
  rfl

theorem adjacentOther {V : Type} {G : SimpleGraph V} (e : G.edgeSet) {v : V} (h : v∈e.val) :
    G.Adj v (Sym2.Mem.other h) := by
  have edge := e.property
  rwa [←Sym2.other_spec h] at edge

theorem total {V A : Type} [AddCommGroup A] (G : SimpleGraph V) (l : V → A)
    (across : ∀ ⦃u v⦄,G.Adj u v → l u+l u≠l v+l v)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) :
    IsTotalColoring G (fun v => l v+l v) (fun e => (Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) e.val) := by
  refine ⟨fun _ _ h => across h,?_,?_⟩
  · rintro e f nef ⟨v,he,hf⟩ same
    change (Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) e.val=(Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) f.val at same
    rw [via l he,via l hf] at same
    have endEq := star (adjacentOther e he) (adjacentOther f hf) (add_left_cancel same)
    apply nef
    apply Subtype.ext
    exact (Sym2.other_spec he).symm.trans ((congrArg (fun x => s(v,x)) endEq).trans (Sym2.other_spec hf))
  · intro e v he eq
    change (Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) e.val=l v+l v at eq
    rw [via l he] at eq
    have same := add_left_cancel eq
    exact across (adjacentOther e he) (by rw [same])

theorem consistent {V A : Type} (G : SimpleGraph V) (a : V → Bool → A)
    (ok : ∀ ⦃v w⦄, G.Adj v w → a v false ≠ a w false) :
    let f := fun (x y : V × Bool) => G.Adj x.1 y.1 ∧ a x.1 x.2=a y.1 (!y.2)
    ∀ v, ¬ (Relation.ReflTransGen f (v,false) (v,true) ∧ Relation.ReflTransGen f (v,true) (v,false)) := by
  intro f v path
  have invariant {z : V × Bool} (h : Relation.ReflTransGen f (v,false) z) : z.2=false := by
    induction h with
    | refl => rfl
    | tail pre step ih =>
      obtain ⟨adj,eq⟩ := step
      rw [ih] at eq
      by_contra! ne
      have tr := Bool.eq_true_of_not_eq_false ne
      rw [tr] at eq
      exact ok adj eq
  exact Bool.noConfusion (invariant path.1)

theorem explicit {V A : Type} [AddCommGroup A] {k : ℕ} (G : SimpleGraph V) (l m : V → A)
    (emb : A ↪ Fin k)
    (across : ∀ ⦃u v⦄,G.Adj u v → l u+l u≠l v+l v)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w)
    (self : ∀ v,l v ≠ m v)
    (absent : ∀ ⦃v u⦄,G.Adj v u → l u ≠ m v) : (∃ (ce : G.edgeSet → Fin k) (a : V → Bool → Fin k),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false)))) := by
  let a (v : V) (b : Bool) := emb (l v + if b then m v else l v)
  have h := total G l across star
  refine ⟨fun e => emb ((Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) e.val),a,?_,?_,?_,?_⟩
  · exact fun e f ne meet eq => h.2.1 e f ne meet (emb.injective eq)
  · intro v eq
    exact self v (add_left_cancel (emb.injective eq))
  · intro e v he b eq
    have same := emb.injective eq
    change (Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩) e.val=l v + (if b then m v else l v) at same
    cases b with
    | false => exact h.2.2 e v he same
    | true =>
      rw [via l he] at same
      exact absent (adjacentOther e he) (add_left_cancel same)
  · exact consistent G a (fun {_ _} adj eq => across adj (emb.injective eq))

theorem palette {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (degree : ∀ v,G.degree v≤d) (l : V → ZMod (d+2))
    (across : ∀ ⦃u v⦄,G.Adj u v → l u+l u≠l v+l v)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) : (∃ (ce : G.edgeSet → Fin (d+2)) (a : V → Bool → Fin (d+2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false)))) := by
  classical
  let blocked (v : V) := insert (l v) ((G.neighborFinset v).image l)
  have available (v : V) : ∃ c, c ∉ blocked v := by
    by_contra! h
    have eq : blocked v=Finset.univ := Finset.eq_univ_of_forall h
    have card := Finset.card_insert_le (l v) ((G.neighborFinset v).image l)
    have img : ((G.neighborFinset v).image l).card ≤ (G.neighborFinset v).card := Finset.card_image_le
    change (blocked v).card ≤ _ at card
    rw [eq,Finset.card_univ,ZMod.card] at card
    have dv := degree v
    rw [G.card_neighborFinset_eq_degree] at img
    omega
  choose m hm using available
  refine explicit G l m ⟨fun c => ⟨c.val,c.val_lt⟩,fun _ _ e => ZMod.val_injective _ (congrArg Fin.val e)⟩
    across star ?_ ?_
  · intro v eq
    apply hm v
    simp [blocked,eq]
  · intro v u adj eq
    apply hm v
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨u,(G.mem_neighborFinset _ _).mpr adj,eq⟩
theorem pullback {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W} (f : G →g K)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → f u=f w → u=w)
    {k : ℕ} (hK : (∃ (ce : K.edgeSet → Fin k) (a : W → Bool → Fin k),
      (∀ (e f : K.edgeSet), e ≠ f → (∃ v : W, v ∈ (e : Sym2 W) ∧ v ∈ (f : Sym2 W)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : K.edgeSet) (v : W), v ∈ (e : Sym2 W) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : W × Bool) ↦ K.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : W, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))))) : (∃ (ce : G.edgeSet → Fin k) (a : V → Bool → Fin k),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false)))) := by
  obtain ⟨ce,a,proper,apart,missing,consistent⟩ := hK
  have mem {v : V} {e : G.edgeSet} (h : v∈e.val) : f v∈(f.mapEdgeSet e).val :=
    Sym2.mem_map.mpr ⟨v,h,rfl⟩
  refine ⟨fun e => ce (f.mapEdgeSet e),fun v => a (f v),?_,fun v => apart (f v),?_,?_⟩
  · rintro e d ne ⟨v,he,hd⟩
    apply proper _ _ _ ⟨f v,mem he,mem hd⟩
    intro eq
    apply ne
    apply Subtype.ext
    have imageEq := congrArg Subtype.val eq
    change Sym2.map f e.val=Sym2.map f d.val at imageEq
    rw [←Sym2.other_spec he,←Sym2.other_spec hd,Sym2.map_mk,Sym2.map_mk] at imageEq
    have same := star (adjacentOther e he) (adjacentOther d hd) (Sym2.congr_right.mp imageEq)
    exact (Sym2.other_spec he).symm.trans ((congrArg (fun t => s(v,t)) same).trans (Sym2.other_spec hd))
  · exact fun e v hv b => missing _ _ (mem hv) b
  · dsimp only
    intro v bad
    apply consistent (f v)
    let F (x : V × Bool) : W × Bool := (f x.1,x.2)
    have liftPath {x y : V × Bool} (h : Relation.ReflTransGen
        (fun x y : V × Bool => G.Adj x.1 y.1 ∧ a (f x.1) x.2=a (f y.1) (!y.2)) x y) :
        Relation.ReflTransGen (fun x y : W × Bool => K.Adj x.1 y.1 ∧ a x.1 x.2=a y.1 (!y.2)) (F x) (F y) :=
      by
        induction h with
        | refl => exact .refl
        | tail _ step ih => exact ih.tail ⟨f.map_adj step.1,step.2⟩
    exact ⟨liftPath bad.1,liftPath bad.2⟩
theorem reduce
    (remaining : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), G.IsRegularOfDegree d → ¬G.IsBipartite → ¬(∃ (m : ℕ) (K : SimpleGraph (Fin m)) (f : G →g K),
    m < Fintype.card V ∧ K.IsRegularOfDegree d ∧ ¬ K.IsBipartite ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → f u=f w → u=w)) → ¬(∃ l : V → ZMod (d+2), (∀ ⦃u v⦄, G.Adj u v → l u+l u≠l v+l v) ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w)) → (∃ (ce : G.edgeSet → Fin (d+2)) (a : V → Bool → Fin (d+2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))))) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), G.IsRegularOfDegree d → ¬G.IsBipartite → (∃ (ce : G.edgeSet → Fin (d+2)) (a : V → Bool → Fin (d+2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false)))) := by
  classical
  suffices all : ∀ n (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), Fintype.card V=n → G.IsRegularOfDegree d → ¬G.IsBipartite → (∃ (ce : G.edgeSet → Fin (d+2)) (a : V → Bool → Fin (d+2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false)))) by
    intro V _ _ G _ d reg nonb
    exact all _ V G d rfl reg nonb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ d card reg nonb
    by_cases lab : (∃ l : V → ZMod (d+2), (∀ ⦃u v⦄, G.Adj u v → l u+l u≠l v+l v) ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w))
    · obtain ⟨l,across,star⟩ := lab
      exact palette G (fun v => (reg v).le) l across star
    by_cases sm : (∃ (m : ℕ) (K : SimpleGraph (Fin m)) (f : G →g K),
    m < Fintype.card V ∧ K.IsRegularOfDegree d ∧ ¬ K.IsBipartite ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → f u=f w → u=w))
    · obtain ⟨m,K,f,lt,regK,nonbK,star⟩ := sm
      letI : Nonempty (Fin m) := ⟨f (Classical.arbitrary V)⟩
      have done := ih m (by omega) (Fin m) K d (Fintype.card_fin m) regK nonbK
      exact pullback f star done
    exact remaining V G d reg nonb sm lab

def H1 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), G.IsRegularOfDegree d → ¬G.IsBipartite → Even d → ¬(∃ (m : ℕ) (K : SimpleGraph (Fin m)) (f : G →g K),
    m < Fintype.card V ∧ K.IsRegularOfDegree d ∧ ¬ K.IsBipartite ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → f u=f w → u=w)) → ¬(∃ l : V → ZMod (d+2), (∀ ⦃u v⦄, G.Adj u v → l u+l u≠l v+l v) ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w)) → (∃ (ce : G.edgeSet → Fin (d+2)) (a : V → Bool → Fin (d+2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))))

def H2 : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), G.IsRegularOfDegree d → ¬G.IsBipartite → Odd d → ¬(∃ (m : ℕ) (K : SimpleGraph (Fin m)) (f : G →g K),
    m < Fintype.card V ∧ K.IsRegularOfDegree d ∧ ¬ K.IsBipartite ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → f u=f w → u=w)) → ¬(∃ l : V → ZMod (d+2), (∀ ⦃u v⦄, G.Adj u v → l u+l u≠l v+l v) ∧
    (∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w)) → (∃ (ce : G.edgeSet → Fin (d+2)) (a : V → Bool → Fin (d+2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))))

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R1.H2 := by
  intro ev od
  apply reduce
  intro V _ _ G _ d reg nonb sm la
  rcases Nat.even_or_odd d with p|p
  · exact ev V G d reg nonb p sm la
  · exact od V G d reg nonb p sm la

end OMA.R_opg_behzads_conjecture_R1_H2_R2
