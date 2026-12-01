import contributions.Erdos559.TreeLayerDensifier
import contributions.Erdos559.TreeLayerConstants
import contributions.Erdos559.SteinerRichBlocks

/-! Proposition 6.7 of Draganić and Petrova on a matching layer. The graph
on the blocks is arbitrary, as the proposition is deterministic. -/
namespace SteinerLayerDichotomy
open Finset SteinerRichBlocks TreeBlowupDichotomy
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Replace every block-graph vertex by its independent set of vertices. -/
def blowup (M : Finset (Finset V)) (H : SimpleGraph (Finset V)) : SimpleGraph V where
  Adj x y := x≠y ∧ ∃ B∈M,∃ D∈M,H.Adj B D ∧ x∈B ∧ y∈D
  symm := ⟨fun _ _ ⟨ne,B,hB,D,hD,e,x,y⟩ => ⟨ne.symm,D,hD,B,hB,e.symm,y,x⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem indep (M : Finset (Finset V)) (H : SimpleGraph (Finset V))
    (dis : (M:Set (Finset V)).PairwiseDisjoint id) {A B : Finset V} (bm : B∈M) (ab : A⊆B) :
    ((A:Set V).Pairwise (fun x y => ¬(blowup M H).Adj x y)) := by
  intro x hx y hy _ edge
  obtain ⟨_,C,hc,D,hd,cd,xc,yd⟩ := edge
  have c : B=C := by by_contra ne; exact disjoint_left.mp (dis bm hc ne) (ab hx) xc
  have d : B=D := by by_contra ne; exact disjoint_left.mp (dis bm hd ne) (ab hy) yd
  exact cd.ne (c.symm.trans d)

theorem alternative (G : SimpleGraph V) (M : Finset (Finset V)) (H : SimpleGraph (Finset V))
    (S : Finset V) (C K n ℓ : ℕ) (γ η ρ : ℝ) (lp : 0<ℓ) (kp : 0<K) (np : 0<n)
    (gp : 0≤γ) (rp : 0≤ρ) (padding : 8≤γ*C) (loss : η≤γ/4)
    (dis : (M:Set (Finset V)).PairwiseDisjoint id) (uniform : ∀ B∈M,B.card=C)
    (cover : (1-η)*Fintype.card V≤((SteinerAlmostMatchings.covers M).card:ℝ))
    (test : γ*Fintype.card V=(S.card:ℝ))
    (budget : 10^11*(n:ℝ)*ℓ^2*K≤γ*ρ*Fintype.card V)
    (width : ((400*ℓ)^2+400*ℓ)*(400*ℓ)≤K)
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (sz : Fintype.card W≤n) (tree : T.IsTree) (deg : ∀ w,T.degree w≤400*ℓ)
    (absent : ¬∃ f : (W × Fin (400*ℓ)) ↪ V, (∀ w,f w∈S) ∧
      ∀ a b,a≠b → (a.1=b.1 ∨ T.Adj a.1 b.1) → G.Adj (f a) (f b)) :
    (∃ Z⊆M,S.card≤8*C*Z.card ∧ ∀ B∈Z, γ*C/8≤((B∩S).card:ℝ) ∧
      ∃ D⊆B∩S,(D.card:ℝ)≤ρ*C ∧ ∀ A⊆(B∩S)\D,A.card=K → ¬G.IsClique (A:Set V)) ∨
    ∃ P : Fin 1000 → Finset (Finset V),
      (∀ j,γ*ρ*Fintype.card V≤10^10*(ℓ:ℝ)^2*K*(P j).card) ∧
      ((univ.biUnion P):Set (Finset V)).PairwiseDisjoint id ∧
      (∀ j,∀ A∈P j,A.card=K ∧ (∃ B∈M,A⊆B∩S) ∧
        (A:Set V).Pairwise (fun x y => ¬(blowup M H).Adj x y)) ∧
      ∀ i j,i≠j → Disjoint (P i) (P j) ∧ ∀ A∈P i,∀ B∈P j,
        ¬CompletePair (G ⊓ blowup M H) id (((400*ℓ)^2+400*ℓ)*(400*ℓ)) A B := by
  classical
  let t := ⌈γ*C/8⌉₊
  let R := rich M S t
  have ts : (t:ℝ)≤γ*C/4 := by
    have h := Nat.ceil_lt_add_one (show 0≤γ*C/8 by positivity)
    change (t:ℝ)<_ at h; linarith
  have richCount := many M S C t γ η dis uniform gp loss ts cover test.le
  obtain ⟨room,num,blocks⟩ := TreeLayerConstants.sizes (Fintype.card V) C K R.card ℓ n γ ρ rp richCount budget
  have sub : R⊆M := filter_subset ..
  rcases TreeLayerDensifier.alternative G R S (ρ*C) K n (400*ℓ) (400*ℓ) 1000
    (fun _ ha _ hb ne => dis (sub ha) (sub hb) ne) (by positivity) kp (by positivity) np (by decide)
    width (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using room) T sz tree deg absent with gone|pack
  · obtain ⟨Z,zR,zsize,each⟩ := gone
    left
    refine ⟨Z,zR.trans sub,?_,?_⟩
    · have h := blocks Z.card zsize
      rw [test] at h
      exact_mod_cast h
    · intro B hb
      exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_filter.mp (zR hb)).2),each B hb⟩
  · obtain ⟨P,pn,pd,whereP,cross⟩ := pack
    right
    refine ⟨P,fun i => num _ (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using pn i),pd,?_,?_⟩
    · intro i A h
      obtain ⟨size,_,B,bR,loc⟩ := whereP i A h
      exact ⟨size,⟨B,sub bR,loc⟩,indep M H dis (sub bR) (loc.trans (inter_subset_left ..))⟩
    · intro i j ne
      obtain ⟨sep,no⟩ := cross i j ne
      refine ⟨sep,?_⟩
      intro A ha B hb bic
      obtain ⟨L,la,D,db,ls,ds,ed⟩ := bic
      exact no A ha B hb ⟨L,la,D,db,ls,ds,fun x hx y hy => (ed x hx y hy).1⟩

#print axioms alternative
end SteinerLayerDichotomy
