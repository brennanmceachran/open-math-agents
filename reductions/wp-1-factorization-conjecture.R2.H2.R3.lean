import OMAReductions.R_wp_1_factorization_conjecture_R2
import Mathlib

/-! A balanced cut whose boundary is a matching admits a round-robin colouring.
The remaining cases distinguish cuts of maximum boundary degree two and graphs
in which every balanced cut has a vertex of boundary degree at least three. -/
namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R3
open SimpleGraph OMA.R_wp_1_factorization_conjecture_R2
open scoped Classical

theorem coordinates {V : Type} [Fintype V] (t : V → V) (inv : Function.Involutive t)
    (fixed : ∀ v,t v≠v) :
    ∃ (n : ℕ) (e : V ≃ Fin n × Bool),∀ v,e (t v)=((e v).1,!(e v).2) := by
  classical
  let ord := Fintype.equivFin V
  let R := {v : V // ord v < ord (t v)}
  have neq (v : V) : ord v≠ord (t v) := fun e => fixed v (ord.injective e).symm
  let rep (v : V) : R := if h : ord v<ord (t v) then ⟨v,h⟩ else
    ⟨t v,by change ord (t v)<ord (t (t v)); rw [inv]; exact lt_of_le_of_ne (le_of_not_gt h) (neq v).symm⟩
  let side (v : V) := decide (ord (t v)<ord v)
  let unpack (z : R × Bool) : V := if z.2 then t z.1.val else z.1.val
  have back (v : V) : unpack (rep v,side v)=v := by
    rcases lt_or_gt_of_ne (neq v) with h|h <;> simp [unpack,rep,side,h,h.not_gt,inv v]
  have forth (z : R × Bool) : (rep (unpack z),side (unpack z))=z := by
    rcases z with ⟨⟨v,h⟩,b⟩
    cases b <;> simp [unpack,rep,side,h,h.not_gt,inv v]
  let pair : V ≃ R × Bool := ⟨fun v => (rep v,side v),unpack,back,forth⟩
  let e := pair.trans ((Fintype.equivFin R).prodCongr (Equiv.refl Bool))
  refine ⟨_,e,?_⟩
  intro v
  change (Fintype.equivFin R (rep (t v)),side (t v))=(Fintype.equivFin R (rep v),!(side v))
  rcases lt_or_gt_of_ne (neq v) with h|h <;> simp [rep,side,inv v,h,h.not_gt]

theorem conjugate {V W : Type} [Fintype V] [Fintype W] (t : V → V) (u : W → W)
    (ht : Function.Involutive t) (hu : Function.Involutive u)
    (ft : ∀ v,t v≠v) (fu : ∀ w,u w≠w) (card : Fintype.card V=Fintype.card W) :
    ∃ e : V ≃ W, ∀ v,e (t v)=u (e v) := by
  obtain ⟨n,a,at'⟩ := coordinates t ht ft
  obtain ⟨m,b,bt⟩ := coordinates u hu fu
  have size := (Fintype.card_congr a).symm.trans (card.trans (Fintype.card_congr b))
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at size
  have same : n=m := by omega
  subst m
  refine ⟨a.trans b.symm,?_⟩
  intro v
  apply b.injective
  simp [bt,at']
theorem evenSwap {V : Type} [Fintype V] (ev : Even (Fintype.card V)) :
    ∃ t : V → V,Function.Involutive t ∧ ∀ v,t v≠v := by
  obtain ⟨n,hn⟩ := ev
  have size : Fintype.card V=Fintype.card (Fin n × Bool) := by simp; omega
  let e := Fintype.equivOfCardEq size
  let t (v : V) := e.symm ((e v).1,!(e v).2)
  refine ⟨t,?_,?_⟩
  · intro v
    simp [t]
  · intro v eq
    have h := congrArg (fun x => (e x).2) eq
    simpa [t] using h


theorem complete {V : Type} [Fintype V] (t : V → V) (inv : Function.Involutive t)
    (ev : Even (Fintype.card V)) :
    ∃ u : V → V,Function.Involutive u ∧ (∀ v,u v≠v) ∧ ∀ v,t v≠v → u v=t v := by
  classical
  let F := {v : V // t v=v}
  let M := {v : V // ¬t v=v}
  let mt (v : M) : M := ⟨t v.val,by rw [inv]; exact Ne.symm v.property⟩
  have mi : Function.Involutive mt := fun v => Subtype.ext (inv v.val)
  have mf (v : M) : mt v≠v := fun eq => v.property (congrArg Subtype.val eq)
  obtain ⟨n,e,_⟩ := coordinates mt mi mf
  have cm := Fintype.card_congr e
  have cs := Fintype.card_congr (Equiv.sumCompl (fun v : V => t v=v))
  change Fintype.card (F ⊕ M)=Fintype.card V at cs
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at cs cm
  have ef : Even (Fintype.card F) := by
    obtain ⟨k,hk⟩ := ev
    exact ⟨k-n,by omega⟩
  obtain ⟨ft,fi,ff⟩ := evenSwap ef
  let u (v : V) := if h : t v=v then (ft ⟨v,h⟩).val else t v
  refine ⟨u,?_,?_,?_⟩
  · intro v
    by_cases h : t v=v
    · have prop := (ft ⟨v,h⟩).property
      simpa [u,h,prop] using congrArg Subtype.val (fi ⟨v,h⟩)
    · have hp : t (t v)≠t v := by rw [inv]; exact Ne.symm h
      have move (w : V) (hw : t w≠w) : u w=t w := dif_neg hw
      rw [move v h,move (t v) hp,inv]
  · intro v
    by_cases h : t v=v
    · exact fun eq => ff ⟨v,h⟩ (Subtype.ext (by simpa [u,h] using eq))
    · simpa [u,h] using h
  · intro v h
    simp [u,h]
theorem independentBoundary {V : Type} [Fintype V] {q : ℕ} [NeZero q] (odd : Odd q)
    (size : Fintype.card V=q+1) (G : SimpleGraph (V × Bool))
    (t : Bool → V → V) (inv : ∀ b,Function.Involutive (t b)) (fixed : ∀ b v,t b v≠v)
    (excluded : ∀ b v,(∃ z,G.Adj (v,b) z ∧ b≠z.2) → ¬G.Adj (v,b) (t b v,b))
    (cross : ∀ ⦃x y z : V × Bool⦄,G.Adj x y → G.Adj x z → x.2≠y.2 → x.2≠z.2 → y=z) :
    Nonempty (G.lineGraph.Coloring (Fin q)) := by
  let color {q : ℕ} : Option (ZMod q) → Option (ZMod q) → ZMod q := fun
    | none, none => 0
    | none, some x | some x, none => x+x
    | some x, some y => x+y

  have symmetric {q : ℕ} (x y : Option (ZMod q)) : color x y=color y x := by
    cases x <;> cases y <;> simp [color,add_comm]

  have row {q : ℕ} (odd : Odd q) (x y z : Option (ZMod q)) (xy : x≠y) (xz : x≠z)
      (eq : color x y=color x z) : y=z := by
    cases x with
    | none =>
      cases y with
      | none => exact (xy rfl).elim
      | some y =>
        cases z with
        | none => exact (xz rfl).elim
        | some z =>
          apply congrArg some
          change y+y=z+z at eq
          apply sub_eq_zero.mp
          apply (ZMod.add_self_eq_zero_iff_eq_zero odd).mp
          abel_nf at eq ⊢
          grind
    | some x =>
      cases y <;> cases z <;> simp_all [color]

  let mate {q : ℕ} : Option (ZMod q) → Option (ZMod q) := fun
    | none => some 0
    | some x => if x=0 then none else some (-x)

  have invol {q : ℕ} : Function.Involutive (@mate q) := by
    rintro (_|x)
    · simp [mate]
    · by_cases z : x=0 <;> simp [mate,z]

  have fixedFree {q : ℕ} (odd : Odd q) (x : Option (ZMod q)) : mate x≠x := by
    cases x with
    | none => simp [mate]
    | some x =>
      by_cases z : x=0
      · simp [mate,z]
      · simpa [mate,z] using (ZMod.ne_neg_self odd z).symm

  have zeroClass {q : ℕ} (odd : Odd q) {x y : Option (ZMod q)} (ne : x≠y) :
      color x y=0 ↔ y=mate x := by
    have matched : color x (mate x)=0 := by
      cases x with
      | none => simp [color,mate]
      | some u => by_cases z : u=0 <;> simp [color,mate,z]
    refine ⟨fun eq => row odd x y (mate x) ne (fixedFree odd x).symm (eq.trans matched.symm),?_⟩
    rintro rfl
    exact matched

  have labelledBoundary {V : Type} {q : ℕ} (odd : Odd q) (G : SimpleGraph V)
      (side : V → Bool) (l : V → Option (ZMod q))
      (inj : ∀ ⦃u v⦄,side u=side v → l u=l v → u=v)
      (excluded : ∀ ⦃u v⦄,G.Adj u v → side u=side v → (∃ z,G.Adj u z ∧ side u≠side z) → l v≠mate (l u))
      (cross : ∀ ⦃x y z⦄,G.Adj x y → G.Adj x z → side x≠side y → side x≠side z → y=z) :
      Nonempty (G.lineGraph.Coloring (ZMod q)) := by
    let c (x y : V) := if side x=side y then color (l x) (l y) else 0
    apply coloring_of_pair G c
    · intro x y
      by_cases h : side x=side y
      · simp [c,h,symmetric (l x) (l y)]
      · simp [c,h,Ne.symm h]
    · intro x y z ay az eq
      change (if side x=side y then color (l x) (l y) else 0)=(if side x=side z then color (l x) (l z) else 0) at eq
      by_cases hy : side x=side y <;> by_cases hz : side x=side z
      · rw [if_pos hy,if_pos hz] at eq
        exact inj (hy.symm.trans hz) (row odd _ _ _ (fun e => ay.ne (inj hy e)) (fun e => az.ne (inj hz e)) eq)
      · rw [if_pos hy,if_neg hz] at eq
        exact (excluded ay hy ⟨z,az,hz⟩ ((zeroClass odd (fun e => ay.ne (inj hy e))).mp eq)).elim
      · rw [if_neg hy,if_pos hz] at eq
        exact (excluded az hz ⟨y,ay,hy⟩ ((zeroClass odd (fun e => az.ne (inj hz e))).mp eq.symm)).elim
      · exact cross ay az hy hz



  classical
  have card : Fintype.card V=Fintype.card (Option (ZMod q)) := by simp [size]
  choose e compat using fun b => conjugate (t b) (@mate q) (inv b) invol (fixed b) (fixedFree odd) card
  obtain ⟨col⟩ := labelledBoundary odd G Prod.snd (fun x => e x.2 x.1)
    (by rintro ⟨u,b⟩ ⟨v,d⟩ h eq; change b=d at h; subst d; exact Prod.ext ((e b).injective eq) rfl)
    (by
      rintro ⟨u,b⟩ ⟨v,d⟩ adj h hit eq
      change b=d at h
      subst d
      have equal : v=t b u := (e b).injective (eq.trans (compat b u).symm)
      subst v
      exact excluded b u hit adj) cross
  refine ⟨SimpleGraph.Coloring.mk (fun edge => ⟨(col edge).val,(col edge).val_lt⟩) ?_⟩
  intro u v adj eq
  exact col.valid adj (ZMod.val_injective q (congrArg Fin.val eq))
theorem degreeSplit {V : Type} [Fintype V] (G : SimpleGraph (V × Bool)) [DecidableRel G.Adj]
    (v : V) (b : Bool) : (G.comap (fun w : V => (w,b))).degree v +
      ((G.neighborFinset (v,b)).filter (fun w => w.2≠b)).card = G.degree (v,b) := by
  classical
  let H := G.comap (fun w : V => (w,b))
  let S := G.neighborFinset (v,b)
  have eq : S.filter (fun w => w.2=b) = (H.neighborFinset v).image (fun w => (w,b)) := by
    ext ⟨w,c⟩
    simp only [Finset.mem_filter,Finset.mem_image,mem_neighborFinset,S,H,comap_adj,Prod.mk.injEq]
    constructor
    · rintro ⟨adj,rfl⟩
      exact ⟨w,adj,rfl,rfl⟩
    · rintro ⟨u,adj,rfl,rfl⟩
      exact ⟨adj,rfl⟩
  have count := Finset.card_filter_add_card_filter_not (s:=S) (fun w => w.2=b)
  rw [eq,Finset.card_image_of_injective _ (fun x y eq => congrArg Prod.fst eq),
    H.card_neighborFinset_eq_degree] at count
  exact count

theorem completeGraphMatching {V : Type} [Fintype V] (H : SimpleGraph V)
    (ev : Even (Fintype.card V)) (one : ∀ ⦃v u w⦄,H.Adj v u → H.Adj v w → u=w) :
    ∃ t : V → V, Function.Involutive t ∧ (∀ v,t v≠v) ∧ ∀ ⦃u v⦄,H.Adj u v → t u=v := by
  classical
  let t (v : V) := if h : ∃ w,H.Adj v w then h.choose else v
  have edge {u v : V} (h : H.Adj u v) : t u=v := by
    have ex : ∃ w,H.Adj u w := ⟨v,h⟩
    exact (dif_pos ex).trans (one ex.choose_spec h)
  have inv : Function.Involutive t := by
    intro v
    by_cases h : ∃ w,H.Adj v w
    · rw [edge h.choose_spec,edge h.choose_spec.symm]
    · have fixed : t v=v := dif_neg h
      rw [fixed,fixed]
  obtain ⟨u,ui,uf,pres⟩ := complete t inv ev
  exact ⟨u,ui,uf,fun {_ _} h => (pres _ (by rw [edge h]; exact h.ne.symm)).trans (edge h)⟩

theorem matchingSeam {V : Type} [Fintype V] (G : SimpleGraph (V × Bool)) [DecidableRel G.Adj]
    (n : ℕ) (size : Fintype.card V=n) (ev : Even n) (four : 4≤n)
    (reg : G.IsRegularOfDegree (n-1))
    (cross : ∀ ⦃x y z : V × Bool⦄,G.Adj x y → G.Adj x z → x.2≠y.2 → x.2≠z.2 → y=z) :
    Nonempty (G.lineGraph.Coloring (Fin (n-1))) := by
  classical
  let H (b : Bool) := G.comap (fun v : V => (v,b))
  let bound (b : Bool) (v : V) := (G.neighborFinset (v,b)).filter (fun w => w.2≠b)
  have small (b : Bool) (v : V) : (bound b v).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨ax,nx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ay,ny⟩ := Finset.mem_filter.mp hy
    exact cross ((G.mem_neighborFinset _ _).mp ax) ((G.mem_neighborFinset _ _).mp ay) nx.symm ny.symm
  have defect (b : Bool) (v : V) : (H b)ᶜ.degree v=(bound b v).card := by
    have split := degreeSplit G v b
    change (H b).degree v + (bound b v).card=G.degree (v,b) at split
    rw [reg] at split
    rw [(H b).degree_compl,size]
    omega
  have one (b : Bool) {v u w : V} (hu : (H b)ᶜ.Adj v u) (hw : (H b)ᶜ.Adj v w) : u=w := by
    have le : ((H b)ᶜ.neighborFinset v).card≤1 := by
      rw [card_neighborFinset_eq_degree,defect]; exact small b v
    exact Finset.card_le_one.mp le u (((H b)ᶜ.mem_neighborFinset _ _).mpr hu)
      w (((H b)ᶜ.mem_neighborFinset _ _).mpr hw)
  choose t ti tf te using fun b => completeGraphMatching (H b)ᶜ (size.symm ▸ ev) (fun {_ _ _} hu hw => one b hu hw)
  letI : NeZero (n-1) := ⟨by omega⟩
  have odd : Odd (n-1) := by obtain ⟨r,hr⟩ := ev; exact ⟨r-1,by omega⟩
  apply independentBoundary odd (by omega) G t ti tf _ cross
  intro b v hit
  obtain ⟨z,az,nz⟩ := hit
  have mem : z ∈ bound b v := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr az,nz.symm⟩
  have pos := Finset.card_pos.mpr ⟨z,mem⟩
  have non : (H b)ᶜ.degree v=1 := by rw [defect]; exact le_antisymm (small b v) pos
  obtain ⟨w,hw,_⟩ := degree_eq_one_iff_existsUnique_adj.mp non
  rw [te b hw]
  exact ((H b).compl_adj _ _ |>.mp hw).2
theorem balancedMatching {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (ev : Even n) (four : 4≤n) (reg : G.IsRegularOfDegree (n-1))
    (side : V → Bool) (sizes : ∀ b,Fintype.card {v // side v=b}=n)
    (cross : ∀ ⦃x y z : V⦄,G.Adj x y → G.Adj x z → side x≠side y → side x≠side z → y=z) :
    Nonempty (G.lineGraph.Coloring (Fin (n-1))) := by
  classical
  let f (b : Bool) := Fintype.equivFinOfCardEq (sizes b)
  let e : V ≃ Fin n × Bool := (Equiv.sigmaFiberEquiv side).symm |>.trans
    ((Equiv.sigmaEquivProdOfEquiv f).trans (Equiv.prodComm _ _))
  have bit (z : Fin n × Bool) : side (e.symm z)=z.2 := congrArg Prod.snd (e.apply_symm_apply z)
  let J := G.comap e.symm
  let gIso : J ≃g G := SimpleGraph.Iso.comap e.symm G
  have rj : J.IsRegularOfDegree (n-1) := fun x => (gIso.degree_eq x).symm.trans (reg _)
  have cj : ∀ ⦃x y z : Fin n × Bool⦄,J.Adj x y → J.Adj x z → x.2≠y.2 → x.2≠z.2 → y=z := by
    intro x y z ay az hy hz
    apply e.symm.injective
    exact cross (show G.Adj (e.symm _) (e.symm _) from ay) (show G.Adj (e.symm _) (e.symm _) from az) (by simpa [bit] using hy) (by simpa [bit] using hz)
  obtain ⟨C⟩ := matchingSeam J n (Fintype.card_fin _) ev four rj cj
  let i := (SimpleGraph.Iso.toCopy gIso.symm).toLineGraphEmbedding
  exact ⟨C.comp i.toRelHom⟩

def H1 : Prop := ∀ (n : ℕ), Even n → 4≤n → ∀ (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n-1) → 
  ∀ (side : Fin (2*n) → Bool), (∀ b : Bool,Fintype.card {v // side v=b}=n) → (∀ v,((G.neighborFinset v).filter (fun w => side v≠side w)).card≤2) → (∃ v,((G.neighborFinset v).filter (fun w => side v≠side w)).card=2) → Nonempty (G.lineGraph.Coloring (Fin (n-1)))

def H2 : Prop := ∀ (n : ℕ), Even n → 4≤n → ∀ (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n-1) → 
  (∀ (side : Fin (2*n) → Bool), (∀ b : Bool,Fintype.card {v // side v=b}=n) → ∃ v, 2<((G.neighborFinset v).filter (fun w => side v≠side w)).card) → Nonempty (G.lineGraph.Coloring (Fin (n-1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2.H2 := by
  classical
  intro h1 h2 n ev four G _ reg
  by_cases cut : ∃ (side : Fin (2*n) → Bool), (∀ b : Bool,Fintype.card {v // side v=b}=n) ∧ ∀ v,((G.neighborFinset v).filter (fun w => side v≠side w)).card≤2
  · obtain ⟨side,sizes,low⟩ := cut
    by_cases two : ∃ v,((G.neighborFinset v).filter (fun w => side v≠side w)).card=2
    · exact h1 n ev four G reg side sizes low two
    apply balancedMatching G n ev four reg side sizes
    intro x y z ay az hy hz
    have le : ((G.neighborFinset x).filter (fun w => side x≠side w)).card≤1 := by
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (low x) (fun eq => two ⟨x,eq⟩))
    exact Finset.card_le_one.mp le y (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ay,hy⟩)
      z (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr az,hz⟩)
  · apply h2 n ev four G reg
    intro side sizes
    by_contra! low
    exact cut ⟨side,sizes,low⟩

end OMA.R_wp_1_factorization_conjecture_R2_H2_R3
