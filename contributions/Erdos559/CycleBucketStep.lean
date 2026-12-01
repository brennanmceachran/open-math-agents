import contributions.Erdos559.CycleReserve

namespace CycleBucketStep
open Finset CycleReserve SteinerBinomialCoupling
variable {N : ℕ} {X : Finset (Finset (Fin N))} {W : Type*} [DecidableEq W]

/-- At any prefix, produce a fresh list of the prescribed size for each new
vertex. Every use of the reserve bucket certifies congestion at its anchor,
which persists as the occupied primary set grows. Lists for a batch may overlap. -/
theorem lists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (sub : G≤graph X)
    (p τ : ℝ) (p0 : 0≤p) (cut : Cuts X p) (primary secondary : Finset (Fin N))
    (past batch : Finset W) (anchor : W → Fin N) (k h : ℕ)
    (small : primary.card≤k) (kn : k≤N) (scale : 4*p*k≤τ)
    (enough : 36*(N:ℝ)≤p*τ*k) (sc : secondary.card≤past.card)
    (fiberBound : ∀ a∈past.image anchor,(past.filter (fun v => anchor v=a)).card≤3)
    (busy : ∀ v∈past,τ≤(primary.filter (G.Adj (anchor v))).card)
    (P Q : W → Finset (Fin N))
    (adj : ∀ v∈batch,∀ x∈P v,G.Adj (anchor v) x)
    (lp : ∀ v∈batch,(h:ℝ)+τ≤(P v).card)
    (lq : ∀ v∈batch,(h:ℝ)+τ≤(Q v).card) :
    ∃ reserve : Finset W,reserve⊆batch ∧ ∃ L : W → Finset (Fin N),
      (∀ v∈batch,(L v).card=h ∧
        (if v∈reserve then L v⊆Q v \ secondary else L v⊆P v \ primary)) ∧
      ∀ v∈reserve,τ≤(primary.filter (G.Adj (anchor v))).card := by
  classical
  have few := fallback G sub p τ p0 cut past anchor primary k small kn scale fiberBound busy
  have spare : (secondary.card:ℝ)<τ := by
    by_contra! fail
    have high := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fail.trans (Nat.cast_le.mpr sc)) p0) (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [few,enough,high]
  let R := batch.filter (fun v => (P v \ primary).card<h)
  let free (v : W) := if v∈R then Q v \ secondary else P v \ primary
  have available (v) (hv : v∈batch) : h≤(free v).card := by
    dsimp only [free]
    split_ifs with hr
    · have sum := card_sdiff_add_card_inter (Q v) secondary
      have loss := card_le_card (inter_subset_right (s₁:=Q v) (s₂:=secondary))
      have full := lq v hv
      by_contra! bad
      have lt : (((Q v \ secondary).card:ℕ):ℝ)<h := Nat.cast_lt.mpr bad
      exact (not_lt_of_ge full) (by
        have eq : (((Q v \ secondary).card:ℕ):ℝ)+((Q v∩secondary).card:ℝ)=(Q v).card := by exact_mod_cast sum
        linarith only [eq,lt,spare,(Nat.cast_le.mpr loss : ((Q v∩secondary).card:ℝ)≤ secondary.card)])
    · exact le_of_not_gt (fun bad => hr (mem_filter.mpr ⟨hv,bad⟩))
  have pick (v : W) : ∃ L⊆free v,v∈batch → L.card=h := by
    by_cases hv : v∈batch
    · obtain ⟨L,subL,cardL⟩ := exists_subset_card_eq (available v hv)
      exact ⟨L,subL,fun _ => cardL⟩
    · exact ⟨∅,empty_subset _,fun h => (hv h).elim⟩
  choose L subL cardL using pick
  refine ⟨R,filter_subset ..,L,?_,?_⟩
  · intro v hv
    refine ⟨cardL v hv,?_⟩
    split_ifs with hr <;> simpa [free,hr] using subL v
  · intro v hr
    obtain ⟨hv,low⟩ := mem_filter.mp hr
    have inc : P v ∩ primary ⊆ primary.filter (G.Adj (anchor v)) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2,adj v hv x (mem_inter.mp hx).1⟩
    have sum := card_sdiff_add_card_inter (P v) primary
    have eq : (((P v \ primary).card:ℕ):ℝ)+((P v∩primary).card:ℝ)=(P v).card := by exact_mod_cast sum
    exact (show τ≤((P v∩primary).card:ℝ) by linarith only [eq,lp v hv,
      (Nat.cast_lt.mpr low : (((P v \ primary).card:ℕ):ℝ)<h)]).trans (Nat.cast_le.mpr (card_le_card inc))

#print axioms lists
end CycleBucketStep
