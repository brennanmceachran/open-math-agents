import contributions.Erdos559.CommonArmRoot
import contributions.Erdos559.RootedListArm
import contributions.Erdos559.RegularPathCleaning

namespace TwoRegularArms
open Finset Real SparseRamseySlicing RootedListArm SteinerBinomialCoupling BinomialLargeCuts
theorem reach_ends {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : Finset (Finset (Fin N))) (sub : G≤graph X) (p ε d M : ℝ) (pp : 0<p) (dp : 0<d)
    (e4 : ε≤1/4) (gap : ε*p≤d/4) (four : 4≤M) (k : ℕ)
    (A : Finset (Fin N)) (ap : A.Nonempty) (B : Bool → ℕ → Finset (Fin N))
    (size : ∀ c j,j≤k → M≤(B c j).card)
    (reg0 : ∀ c,RegularPair G p ε A (B c 0)) (den0 : ∀ c,d≤(G.edgeDensity A (B c 0):ℝ))
    (reg : ∀ c j,j<k → RegularPair G p ε (B c j) (B c (j+1)))
    (den : ∀ c j,j<k → d≤(G.edgeDensity (B c j) (B c (j+1)):ℝ))
    (lg : 0<log N) (enough : 56*log N≤d*M/4)
    (cut : ∀ S T : Finset (Fin N),((X∩cross S T).card:ℝ)<
      2*p*S.card*T.card+((S.card:ℝ)+T.card+6)*log N) :
    ∃ a∈A,∃ H : Bool → Finset (Fin N),∀ c,H c⊆B c k ∧
      min ((d*M/4)/(8*p)) (((d*M/4)/(8*log N))^(k+1))≤((H c).card:ℝ) ∧
      ∀ x∈H c,∃ f : ℕ → Fin N,f 0=a ∧ f (k+1)=x ∧
        (∀ j,j≤k → f (j+1)∈B c j) ∧ ∀ j,j<k+1 → G.Adj (f j) (f (j+1)) := by
  classical
  obtain ⟨a0,ha0⟩ := ap
  choose T inside dense using fun c => RegularPathCleaning.clean_path G k (B c) (fun _ => a0)
    p ε d dp e4 gap (fun j hj => by exact_mod_cast four.trans (size c j hj)) (reg c) (den c)
  have big (c) : ε*(B c 0).card≤(T c 0).card := by
    nlinarith only [(inside c 0 (Nat.zero_le _)).2,mul_le_mul_of_nonneg_right e4 (Nat.cast_nonneg (α:=ℝ) (B c 0).card),
      Nat.cast_nonneg (α:=ℝ) (B c 0).card]
  obtain ⟨a,ar,first,second⟩ := CommonArmRoot.choose G A (B false 0) (B true 0) (T false 0) (T true 0)
    ⟨a0,ha0⟩ (inside false 0 (Nat.zero_le _)).1 (inside true 0 (Nat.zero_le _)).1 p ε d dp (by linarith)
    gap (reg0 false) (reg0 true) (den0 false) (den0 true) (big false) (big true)
  let D (c : Bool) : ℕ → Finset (Fin N)
    | 0 => {a}
    | j+1 => T c j
  let H (c : Bool) := reach G (D c) a (k+1)
  have zero (c) : a∈D c 0 := mem_singleton_self _
  refine ⟨a,ar,H,?_⟩
  intro c
  have clean (j) (hj : j<k+1) (u) (hu : u∈D c j) : d*M/4≤((D c (j+1)).filter (G.Adj u)).card := by
    cases j with
    | zero =>
      have eq : u=a := mem_singleton.mp hu
      subst u
      have adj : d/2*(T c 0).card≤((T c 0).filter (G.Adj a)).card := by cases c <;> assumption
      change d*M/4≤((T c 0).filter (G.Adj a)).card
      have h := (size c 0 (Nat.zero_le _)).trans (show ((B c 0).card:ℝ)≤2*(T c 0).card by linarith only [(inside c 0 (Nat.zero_le _)).2])
      nlinarith only [adj,mul_le_mul_of_nonneg_left h dp.le]
    | succ j =>
      have adj := (dense c j (by omega)).2 u hu
      change d*M/4≤((T c (j+1)).filter (G.Adj u)).card
      nlinarith only [adj,mul_le_mul_of_nonneg_left (size c (j+1) (by omega)) dp.le]
  refine ⟨(filter_subset ..).trans (inside c k le_rfl).1,
    many G X sub p _ pp lg enough cut (D c) a (zero c) _ clean,?_⟩
  intro x hx
  obtain ⟨f,root,last,mem,adj⟩ := witnesses G (D c) a (zero c) (k+1) x hx
  exact ⟨f,root,last,fun j hj => (inside c j hj).1 (mem (j+1) (by omega)),adj⟩

#print axioms reach_ends
end TwoRegularArms
