import OMAStatements.S_opg_behzads_conjecture
import Mathlib
/-! Total colourings obtained by adding endpoint labels in an abelian group. -/
namespace BehzadLabels
open OMA.S_opg_behzads_conjecture
open scoped Sym2

def edgeSum {V A : Type} [AddCommGroup A] (l : V → A) : Sym2 V → A :=
  Sym2.lift ⟨fun u v => l u+l v,fun _ _ => add_comm _ _⟩

theorem via {V A : Type} [AddCommGroup A] (l : V → A) {e : Sym2 V} {v : V} (h : v∈e) :
    edgeSum l e = l v + l (Sym2.Mem.other h) := by
  conv_lhs => rw [←Sym2.other_spec h]
  rfl

theorem adjacentOther {V : Type} {G : SimpleGraph V} (e : G.edgeSet) {v : V} (h : v∈e.val) :
    G.Adj v (Sym2.Mem.other h) := by
  have edge := e.property
  rwa [←Sym2.other_spec h] at edge

theorem total {V A : Type} [AddCommGroup A] (G : SimpleGraph V) (l : V → A)
    (across : ∀ ⦃u v⦄,G.Adj u v → l u+l u≠l v+l v)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) :
    IsTotalColoring G (fun v => l v+l v) (fun e => edgeSum l e.val) := by
  refine ⟨fun _ _ h => across h,?_,?_⟩
  · rintro e f nef ⟨v,he,hf⟩ same
    change edgeSum l e.val=edgeSum l f.val at same
    rw [via l he,via l hf] at same
    have endEq := star (adjacentOther e he) (adjacentOther f hf) (add_left_cancel same)
    apply nef
    apply Subtype.ext
    exact (Sym2.other_spec he).symm.trans ((congrArg (fun x => s(v,x)) endEq).trans (Sym2.other_spec hf))
  · intro e v he eq
    change edgeSum l e.val=l v+l v at eq
    rw [via l he] at eq
    have same := add_left_cancel eq
    exact across (adjacentOther e he) (by rw [same])

theorem oddTotal {V : Type} {q : ℕ} (odd : Odd q) (G : SimpleGraph V) (l : V → ZMod q)
    (proper : ∀ ⦃u v⦄,G.Adj u v → l u≠l v)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) :
    IsTotalColoring G (fun v => l v+l v) (fun e => edgeSum l e.val) := by
  apply total G l _ star
  intro u v adj eq
  apply proper adj
  apply sub_eq_zero.mp
  apply (ZMod.add_self_eq_zero_iff_eq_zero odd).mp
  abel_nf at eq ⊢
  grind

theorem evenTotal {V : Type} {q : ℕ} (G : SimpleGraph V) (l : V → ZMod q)
    (proper : ∀ ⦃u v⦄,G.Adj u v → l u≠l v)
    (antipodes : ∀ ⦃u v⦄,G.Adj u v → 2*(l u-l v).val≠q)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) :
    IsTotalColoring G (fun v => l v+l v) (fun e => edgeSum l e.val) := by
  apply total G l _ star
  intro u v adj eq
  have zero : (l u-l v)+(l u-l v)=0 := by abel_nf at eq ⊢; grind
  have neg := (neg_eq_iff_add_eq_zero).2 zero
  rcases (ZMod.neg_eq_self_iff _).1 neg with same|half
  · exact proper adj (sub_eq_zero.mp same)
  · exact antipodes adj half

#print axioms total
#print axioms oddTotal
#print axioms evenTotal
end BehzadLabels

/-! Explicit witnesses for the two missing colours and the implication graph. -/
namespace BehzadMissing
open BehzadLabels OMA.S_opg_behzads_conjecture

def feasible {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
    ∃ (ce : G.edgeSet → Fin k) (a : V → Bool → Fin k),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce e ≠ ce f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false)))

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
    (absent : ∀ ⦃v u⦄,G.Adj v u → l u ≠ m v) : feasible G k := by
  let a (v : V) (b : Bool) := emb (l v + if b then m v else l v)
  have h := total G l across star
  refine ⟨fun e => emb (edgeSum l e.val),a,?_,?_,?_,?_⟩
  · exact fun e f ne meet eq => h.2.1 e f ne meet (emb.injective eq)
  · intro v eq
    exact self v (add_left_cancel (emb.injective eq))
  · intro e v he b eq
    have same := emb.injective eq
    change edgeSum l e.val=l v + (if b then m v else l v) at same
    cases b with
    | false => exact h.2.2 e v he same
    | true =>
      rw [via l he] at same
      exact absent (adjacentOther e he) (add_left_cancel same)
  · exact consistent G a (fun {_ _} adj eq => across adj (emb.injective eq))

theorem palette {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (degree : ∀ v,G.degree v≤d) (l : V → ZMod (d+2))
    (across : ∀ ⦃u v⦄,G.Adj u v → l u+l u≠l v+l v)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) : feasible G (d+2) := by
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
#print axioms palette
end BehzadMissing

namespace BehzadAntipodal
open BehzadMissing

theorem half_fiber {n : ℕ} [NeZero n] (x y : ZMod (2*n)) :
    x+x=y+y ↔ x=y ∨ x=y+(n:ℕ) := by
  have nn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro eq
    have z : (x-y)+(x-y)=0 := by abel_nf at eq ⊢; grind
    rcases (ZMod.neg_eq_self_iff _).1 (neg_eq_iff_add_eq_zero.2 z) with zero|half
    · exact Or.inl (sub_eq_zero.mp zero)
    · right
      have hv : (x-y).val=n := by omega
      have e : x-y=(n : ZMod (2*n)) := (ZMod.natCast_zmod_val _).symm.trans (congrArg (fun t : ℕ => (t : ZMod (2*n))) hv)
      exact eq_add_of_sub_eq' e
  · rintro (rfl|e)
    · rfl
    · rw [e]
      have z : (n:ZMod (2*n)) + (n:ZMod (2*n))=0 := by
        rw [←Nat.cast_add,ZMod.natCast_eq_zero_iff,two_mul]
      abel_nf at z ⊢
      grind

theorem cover {V : Type} {n : ℕ} [NeZero n] (G : SimpleGraph V) (l : V → ZMod (2*n))
    (distinct : ∀ ⦃v u⦄,G.Adj v u → l u≠l v)
    (opposite : ∀ ⦃v u⦄,G.Adj v u → l u≠l v+(n:ℕ))
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) :
    feasible G (2*n) := by
  have nn := Nat.pos_of_ne_zero (NeZero.ne n)
  have nz : (n : ZMod (2*n))≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt nn (by omega)
  refine explicit G l (fun v => l v+n)
    ⟨fun a => ⟨a.val,a.val_lt⟩,fun _ _ e => ZMod.val_injective _ (congrArg Fin.val e)⟩
    ?_ star ?_ opposite
  · intro u v adj e
    exact ((half_fiber _ _).mp e).elim (distinct adj.symm) (opposite adj.symm)
  · intro v h
    exact nz (by simpa using h.symm)

#print axioms cover
end BehzadAntipodal

namespace BehzadSpare
open BehzadLabels BehzadMissing

/-- With a spare palette element the second missing colour can be uniform. -/
theorem extra {V : Type} (G : SimpleGraph V) {q k : ℕ} (odd : Odd q) (spare : q<k)
    (l : V → ZMod q) (adjacent : ∀ ⦃v w⦄,G.Adj v w → l v≠l w)
    (star : ∀ ⦃v u w⦄,G.Adj v u → G.Adj v w → l u=l w → u=w) : feasible G k := by
  have positive : 0<q := by obtain ⟨r,hr⟩ := odd; omega
  letI : NeZero q := ⟨positive.ne'⟩
  let i : ZMod q ↪ Fin k := ⟨fun c => ⟨c.val,c.val_lt.trans spare⟩,
    fun _ _ eq => ZMod.val_injective _ (congrArg Fin.val eq)⟩
  let a (v : V) (b : Bool) : Fin k := if b then ⟨q,spare⟩ else i (l v+l v)
  have fresh (x : ZMod q) : i x ≠ ⟨q,spare⟩ := by
    intro h
    have e : x.val=q := congrArg Fin.val h
    exact x.val_lt.ne e
  have h := oddTotal odd G l adjacent star
  refine ⟨fun e => i (edgeSum l e.val),a,?_,?_,?_,?_⟩
  · exact fun e f ne meet eq => h.2.1 e f ne meet (i.injective eq)
  · exact fun v => fresh _
  · intro e v he b
    cases b
    · exact fun eq => h.2.2 e v he (i.injective eq)
    · exact fresh _
  · exact consistent G a (fun {u v} adj eq => h.1 u v adj (i.injective eq))
#print axioms extra
end BehzadSpare

/-! Total-colouring certificates from a partition into independent pairs. -/
namespace BehzadPairs
open BehzadMissing BehzadAntipodal

theorem partition {V : Type} {n : ℕ} [NeZero n] (G : SimpleGraph V)
    (index : V → Fin n) (side : V → Bool)
    (inj : Function.Injective (fun v => (index v,side v)))
    (indep : ∀ ⦃v w⦄, G.Adj v w → index v ≠ index w) :
    feasible G (2*n) := by
  let code (v : V) := (index v).val + (if side v then n else 0)
  let l (v : V) : ZMod (2*n) := code v
  have bound (v : V) : code v<2*n := by
    have := (index v).isLt
    unfold code
    split <;> omega
  have li : Function.Injective l := by
    intro v w eq
    apply inj
    have h := congrArg ZMod.val eq
    change (code v : ZMod (2*n)).val=(code w : ZMod (2*n)).val at h
    rw [ZMod.val_natCast_of_lt (bound v),ZMod.val_natCast_of_lt (bound w)] at h
    have hv := (index v).isLt
    have hw := (index w).isLt
    unfold code at h
    cases x : side v <;> cases y : side w <;> simp [x,y] at h ⊢ <;>
      first | exact Fin.ext (by omega) | omega
  let project := ZMod.castHom (show n∣2*n from dvd_mul_left _ _) (ZMod n)
  have proj (v : V) : project (l v)=((index v).val : ZMod n) := by
    change project (code v : ZMod (2*n))=_
    rw [map_natCast]
    unfold code
    split <;> simp
  apply cover G l
  · intro v w adj eq
    exact (indep adj) (congrArg index (li eq).symm)
  · intro v w adj eq
    have congr := congrArg project eq
    rw [map_add,proj,proj,map_natCast,ZMod.natCast_self,add_zero] at congr
    have e := congrArg ZMod.val congr
    rw [ZMod.val_natCast_of_lt (index w).isLt,ZMod.val_natCast_of_lt (index v).isLt] at e
    exact indep adj (Fin.ext e.symm)
  · exact fun {_ _ _} _ _ eq => li eq

/-- Order each independent matched pair by an arbitrary injection into the naturals. -/
theorem involution {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (t : V → V) (inv : Function.Involutive t) (fixed : ∀ v,t v≠v)
    (nonedge : ∀ v,¬G.Adj v (t v)) : feasible G (Fintype.card V) := by
  classical
  let ord := Fintype.equivFin V
  let R := {v : V // ord v < ord (t v)}
  have neq (v : V) : ord v≠ord (t v) := fun e => fixed v (ord.injective e).symm
  let rep (v : V) : R := if h : ord v<ord (t v) then ⟨v,h⟩ else
    ⟨t v,by change ord (t v)<ord (t (t v)); rw [inv]; exact lt_of_le_of_ne (le_of_not_gt h) (neq v).symm⟩
  let side (v : V) := decide (ord (t v)<ord v)
  let unpack (z : R × Bool) : V := if z.2 then t z.1.val else z.1.val
  have back (v : V) : unpack (rep v,side v)=v := by
    rcases lt_or_gt_of_ne (neq v) with h|h
    · simp [unpack,rep,side,h,h.not_gt]
    · simp [unpack,rep,side,h,h.not_gt,inv v]
  have forth (z : R × Bool) : (rep (unpack z),side (unpack z))=z := by
    rcases z with ⟨⟨v,h⟩,b⟩
    cases b <;> simp [unpack,rep,side,h,h.not_gt,inv v]
  let pair : V ≃ R × Bool := ⟨fun v => (rep v,side v),unpack,back,forth⟩
  let n := Fintype.card R
  letI : Nonempty R := ⟨rep (Classical.arbitrary V)⟩
  letI : NeZero n := ⟨Fintype.card_ne_zero⟩
  have card : Fintype.card V=2*n := by
    rw [Fintype.card_congr pair,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
  rw [card]
  apply partition G (fun v => Fintype.equivFin R (rep v)) side
  · intro v w eq
    apply pair.injective
    change (rep v,side v)=(rep w,side w)
    have bit : side v=side w := congrArg (fun z : Fin n × Bool => z.2) eq
    exact Prod.ext ((Fintype.equivFin R).injective (congrArg Prod.fst eq)) bit
  · intro v w adj eq
    have same := (Fintype.equivFin R).injective eq
    have bv := back v
    have bw := back w
    rw [same] at bv
    cases h : side v <;> cases j : side w <;> simp [unpack,h,j] at bv bw <;>
      first | exact adj.ne (by grind) | exact nonedge _ (by grind [inv])
#print axioms partition
#print axioms involution
end BehzadPairs

namespace BehzadDense
open BehzadPairs BehzadMissing

theorem fromMatching {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (M : Gᶜ.Subgraph) (h : M.IsPerfectMatching) : feasible G (Fintype.card V) := by
  classical
  have each := SimpleGraph.Subgraph.isPerfectMatching_iff.mp h
  let t (v : V) := (each v).choose
  have matched (v : V) : M.Adj v (t v) := (each v).choose_spec.1
  apply involution G t
  · intro v
    exact ((each (t v)).choose_spec.2 v (matched v).symm).symm
  · intro v eq
    exact (G.compl_adj v _ |>.mp (M.adj_sub (matched v))).1 eq.symm
  · intro v
    exact (G.compl_adj v _ |>.mp (M.adj_sub (matched v))).2

theorem oneNonneighbor {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (reg : G.IsRegularOfDegree d) (card : Fintype.card V=d+2) : feasible G (d+2) := by
  classical
  have each (v : V) : ∃! w,Gᶜ.Adj v w := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    rw [G.degree_compl,reg v,card]
    omega
  rw [←card]
  apply fromMatching G ⊤
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  simpa using each

theorem oddLabels {V : Type} [Fintype V] (G : SimpleGraph V) {q : ℕ} [NeZero q]
    (size : Fintype.card V≤q) : ∃ l : V → ZMod q, Function.Injective l := by
  let l (v : V) : ZMod q := (Fintype.equivFin V v).val
  refine ⟨l,fun {v w} eq => (Fintype.equivFin V).injective (Fin.ext ?_)⟩
  simpa [l,ZMod.val_natCast_of_lt ((Fintype.equivFin V v).isLt.trans_le size),
    ZMod.val_natCast_of_lt ((Fintype.equivFin V w).isLt.trans_le size)] using congrArg ZMod.val eq

theorem small {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (reg : G.IsRegularOfDegree d) (order : Fintype.card V≤d+2) : feasible G (d+2) := by
  by_cases full : Fintype.card V=d+2
  · exact oneNonneighbor G reg full
  have size : Fintype.card V≤d+1 := by omega
  rcases Nat.even_or_odd d with ⟨r,hr⟩|⟨r,hr⟩
  · obtain ⟨l,inj⟩ := oddLabels G size
    exact BehzadSpare.extra G (show Odd (d+1) from ⟨r,by omega⟩) (by omega) l
      (fun {u v} adj same => adj.ne (inj same)) (fun {_ _ _} _ _ eq => inj eq)
  · obtain ⟨l,inj⟩ := oddLabels G order
    have across := (BehzadLabels.oddTotal (show Odd (d+2) from ⟨r+1,by omega⟩) G l
      (fun {u v} adj same => adj.ne (inj same)) (fun {_ _ _} _ _ eq => inj eq)).1
    exact palette G (fun v => (reg v).le) l (fun {u v} h => across u v h) (fun {_ _ _} _ _ eq => inj eq)
#print axioms small
end BehzadDense
