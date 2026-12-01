import contributions.Erdos559.RootedReachability

namespace RootedListArm
open Finset Real SteinerBinomialCoupling BinomialLargeCuts RootedReachability
variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

def reach (D : ℕ → Finset (Fin N)) (a : Fin N) : ℕ → Finset (Fin N)
  | 0 => {a}
  | j+1 => (D (j+1)).filter (fun y => ∃ x∈reach D a j,G.Adj x y)

theorem witnesses (D : ℕ → Finset (Fin N)) (a : Fin N) (start : a∈D 0) (t : ℕ)
    (x : Fin N) (rx : x∈reach G D a t) :
    ∃ f : ℕ → Fin N,f 0=a ∧ f t=x ∧ (∀ i,i≤t → f i∈D i) ∧
      ∀ i,i<t → G.Adj (f i) (f (i+1)) := by
  induction t generalizing x with
  | zero =>
    have eq : x=a := mem_singleton.mp rx
    exact ⟨fun _ => a,rfl,eq.symm,by simpa using start,by simp⟩
  | succ j ih =>
    obtain ⟨xd,y,ry,adj⟩ := mem_filter.mp rx
    obtain ⟨f,root,last,mem,edges⟩ := ih y ry
    let g := Function.update f (j+1) x
    have same (i) (hi : i≤j) : g i=f i := Function.update_of_ne (by omega) ..
    have top : g (j+1)=x := Function.update_self ..
    refine ⟨g,(same 0 (Nat.zero_le _)).trans root,top,?_,?_⟩
    · intro i hi
      rcases lt_or_eq_of_le hi with lt|rfl
      · rw [same i (by omega)]; exact mem _ (by omega)
      · rwa [top]
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [same i lt.le,same (i+1) (by omega)]; exact edges _ lt
      · rwa [same i le_rfl,top,last]

theorem many (X : Finset (Finset (Fin N))) (sub : G≤graph X) (p g : ℝ) (pp : 0<p)
    (lg : 0<log N) (enough : 56*log N≤g)
    (cut : ∀ A B : Finset (Fin N),((X∩cross A B).card:ℝ)<
      2*p*A.card*B.card+((A.card:ℝ)+B.card+6)*log N)
    (D : ℕ → Finset (Fin N)) (a : Fin N) (start : a∈D 0) (t : ℕ)
    (clean : ∀ j,j<t → ∀ x∈D j,g≤((D (j+1)).filter (G.Adj x)).card) :
    min (g/(8*p)) ((g/(8*log N))^t)≤((reach G D a t).card:ℝ) := by
  let R := reach G D a
  have inc (j) : R j⊆D j := by cases j with
    | zero => exact singleton_subset_iff.mpr start
    | succ j => exact filter_subset ..
  have adj (j) (x) (rx : x∈R j) :
      (D (j+1)).filter (G.Adj x)⊆(R (j+1)).filter (G.Adj x) := by
    intro y hy
    obtain ⟨dy,xy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨dy,x,rx,xy⟩,xy⟩
  have non (j) (hj : j≤t) : (R j).Nonempty := by
    induction j with
    | zero => exact singleton_nonempty _
    | succ j ih =>
      obtain ⟨x,rx⟩ := ih (by omega)
      have pos := lt_of_lt_of_le (show 0<g by linarith) (clean j (by omega) x (inc _ rx))
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp pos)
      exact ⟨y,(mem_filter.mp (adj j x rx hy)).1⟩
  apply iterate (fun j => ((R j).card:ℝ)) t _ _ ((le_div_iff₀ (by positivity)).mpr (by linarith))
    (div_nonneg (by linarith) (by positivity)) (by simp [R,reach])
  intro j hj
  exact grow G X sub p g pp lg enough cut _ _ (non j hj.le) (fun x rx =>
    (clean j hj x (inc _ rx)).trans (Nat.cast_le.mpr (card_le_card (adj j x rx))))

#print axioms witnesses
#print axioms many
end RootedListArm
