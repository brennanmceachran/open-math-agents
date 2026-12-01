import contributions.Erdos559.PathBucketPartition

namespace PathDegreeBuckets
open Finset Real
theorem prepare {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ → Finset (Fin N)) (n z : ℕ) (h : ℝ) (hp : 0<h)
    (root : h≤(D 0).card)
    (deg : ∀ i,i+1<n → ∀ x∈D i,h≤((D (i+1)).filter (G.Adj x)).card)
    (entropy : (1+(n:ℝ)*N)*(2*exp (-(h/4^(z+1))/32))<1) :
    ∃ U : ℕ → Finset (Fin N),(∀ j≤z,∀ l≤z,j≠l → Disjoint (U j) (U l)) ∧
      (U 0∩D 0).Nonempty ∧
      ∀ i,i+1<n → ∀ x∈D i,∀ j≤z,h/4^(z+1)≤((U j∩D (i+1)).filter (G.Adj x)).card := by
  classical
  let I := range (n-1)
  let A (i : ℕ) (x : Fin N) := (D (i+1)).filter (G.Adj x)
  let F := insert (D 0) (I.biUnion (fun i => (D i).image (A i)))
  have lim : F.card≤1+n*N := by
    have sum : (I.biUnion (fun i => (D i).image (A i))).card≤n*N := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun (i : ℕ) (_ : i∈I) => (card_image_le (f:=A i) (s:=D i)).trans (by simpa using card_le_univ (D i) : (D i).card≤N))).trans
      simpa [I] using Nat.mul_le_mul_right N (Nat.sub_le n 1)
    have add := card_insert_le (D 0) (I.biUnion (fun i => (D i).image (A i)))
    dsimp [F]; omega
  have big (B) (hb : B∈F) : h≤B.card := by
    rcases mem_insert.mp hb with rfl|hb
    · exact root
    · obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hb
      obtain ⟨x,dx,rfl⟩ := mem_image.mp mem
      have lt := mem_range.mp hi
      exact deg i (by omega) x dx
  obtain ⟨L,len,dis,good⟩ := PathBucketPartition.buckets (z+1) univ F h hp.le
    (fun _ _ => subset_univ _) big ((mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤1+n*(N:ℝ) by exact_mod_cast lim) (by positivity)).trans_lt entropy)
  let U (j : ℕ) := if h : j<L.length then L[j] else ∅
  have eq (j : ℕ) (hj : j≤z) : U j=L[j]'(by omega) := by simp [U,show j<L.length by omega]
  have inc (j : ℕ) (hj : j≤z) := List.getElem_mem (l:=L) (n:=j) (by omega)
  refine ⟨U,?_,?_,?_⟩
  · intro j hj l hl ne
    rw [eq j hj,eq l hl]
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact List.pairwise_iff_getElem.mp dis j l (by omega) (by omega) lt
    · exact (List.pairwise_iff_getElem.mp dis l j (by omega) (by omega) lt).symm
  · rw [eq 0 (Nat.zero_le _),←card_pos]
    apply Nat.cast_pos.mp (lt_of_lt_of_le (show (0:ℝ)<h/4^(z+1) by positivity) ((good _ (inc 0 (Nat.zero_le _))).2 _ (mem_insert_self ..)))
  · intro i hi x hx j hj
    have member : A i x∈F := mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image_of_mem _ hx⟩)
    have same : (U j∩D (i+1)).filter (G.Adj x)=U j∩A i x := by ext; simp [A,and_assoc]
    rw [same,eq j hj]
    exact (good _ (inc j hj)).2 _ member

#print axioms prepare
end PathDegreeBuckets
