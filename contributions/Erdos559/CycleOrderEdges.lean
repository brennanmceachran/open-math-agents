import contributions.Erdos559.CycleBatchLift

namespace CycleOrderEdges
open CycleBatchLift LongCycleLists
variable {W : Type*} {l : ℕ}
theorem actual (H : SimpleGraph W) (v : Fin l → W) (edges : ∀ i,H.Adj (v i) (v (next i)))
    (i j : Fin l) (adj : Adjacent l i.val j.val) : H.Adj (v i) (v j) := by
  have direction (a b : Fin l) (step : a.val+1=b.val ∨ (b.val=0 ∧ a.val+1=l)) :
      H.Adj (v a) (v b) := by
    have eq : next a=b := by
      apply Fin.ext
      change (a.val+1)%l=b.val
      rcases step with h|⟨z,last⟩
      · simpa only [h,Nat.mod_eq_of_lt b.isLt]
      · rw [last,Nat.mod_self,z]
    exact eq ▸ edges a
  rcases adj with one|two|three|four
  · exact direction i j (Or.inl one)
  · exact (direction j i (Or.inl two)).symm
  · exact (direction j i (Or.inr three)).symm
  · exact direction i j (Or.inr four)

#print axioms actual
end CycleOrderEdges
