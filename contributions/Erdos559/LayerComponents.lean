import contributions.Erdos559.ParentTreeGraph
namespace LayerComponents
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V) (height : V → ℕ)

def outer (i : ℕ) : Set V := {v | i ≤ height v}

def Join (i : ℕ) (v w : V) : Prop :=
  ∃ (hv : v∈outer height i) (hw : w∈outer height i),
    (G.induce (outer height i)).Reachable ⟨v,hv⟩ ⟨w,hw⟩

theorem refl (v : V) : Join G height (height v) v v := ⟨show height v ≤ height v from le_rfl,show height v ≤ height v from le_rfl,Reachable.rfl⟩

theorem flip {i : ℕ} {v w : V} (h : Join G height i v w) : Join G height i w v := by
  obtain ⟨hv,hw,path⟩ := h
  exact ⟨hw,hv,path.symm⟩

theorem chain {i : ℕ} {u v w : V} (h : Join G height i u v) (k : Join G height i v w) :
    Join G height i u w := by
  obtain ⟨hu,hv,path⟩ := h
  obtain ⟨_,hw,path'⟩ := k
  exact ⟨hu,hw,path.trans path'⟩

theorem lower {i j : ℕ} {v w : V} (ij : i ≤ j) (h : Join G height j v w) : Join G height i v w := by
  obtain ⟨hv,hw,path⟩ := h
  have sub : outer height j ⊆ outer height i := fun _ hx => ij.trans hx
  exact ⟨sub hv,sub hw,path.map (G.induceHomOfLE sub).toHom⟩

theorem single {i : ℕ} {v w : V} (e : G.Adj v w) (hv : i ≤ height v) (hw : i ≤ height w) :
    Join G height i v w :=
  ⟨hv,hw,(show (G.induce (outer height i)).Adj ⟨v,hv⟩ ⟨w,hw⟩ from e).reachable⟩

def rel : Setoid V where
  r v w := height v=height w ∧ Join G height (height v) v w
  iseqv := ⟨fun v => ⟨rfl,refl G height v⟩,
    fun ⟨eq,h⟩ => ⟨eq.symm,eq ▸ flip G height h⟩,
    fun ⟨eq,h⟩ ⟨eq',k⟩ => ⟨eq.trans eq',chain G height h (eq ▸ k)⟩⟩

abbrev Node := Quotient (rel G height)
def owner (v : V) : Node G height := Quotient.mk _ v

theorem same {v w : V} : owner G height v=owner G height w ↔
    height v=height w ∧ Join G height (height v) v w := Quotient.eq

/-- Every predecessor of every representative of a layer component belongs
to a single component one layer lower. -/
theorem predecessors {v w a b : V} (eq : owner G height v=owner G height w)
    (av : G.Adj a v) (bw : G.Adj b w) (ad : height a+1=height v) (bd : height b+1=height w) :
    owner G height a=owner G height b := by
  obtain ⟨depth,path⟩ := (same G height).mp eq
  apply (same G height).mpr
  exact ⟨by omega,chain G height (single G height av le_rfl (by omega))
    (chain G height (lower G height (by omega) path) (single G height bw.symm (by omega) (by omega)))⟩

end LayerComponents
