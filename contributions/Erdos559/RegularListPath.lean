import contributions.Erdos559.ConstrainedPath
import contributions.Erdos559.RegularPathCleaning
import contributions.Erdos559.PathDegreeBuckets

namespace RegularListPath
open Finset Real SparseRamseySlicing CommonNeighborFixed SteinerBinomialCoupling
theorem embed {N : ℕ} [Nonempty (Fin N)] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : Finset (Finset (Fin N))) (sub : G≤graph X) (n z d k : ℕ)
    (L : ℕ → Finset (Fin N)) (s : ℕ → Fin N) (p α γ ε η q : ℝ)
    (pp : 0<p) (ap : 0<α) (gp : 0<γ) (cd : γ*p≤1) (e1 : ε≤1/4) (eg : ε≤γ/4)
    (four : 4≤α*N*p) (size : ∀ i,i≤n → α*N*p≤(L i).card)
    (reg : ∀ i,i<n → RegularPair G p ε (L i) (L (i+1)))
    (den : ∀ i,i<n → γ*p≤(G.edgeDensity (L i) (L (i+1)):ℝ))
    (near : ∀ i,i≤n → ∀ y∈L i,(graph X).Adj (s i) y)
    (multi : ∀ y,((range (n+1)).filter (fun i => s i=y)).card≤d)
    (hit : ∀ P : Finset (Finset (Fin N)),(P:Set (Finset (Fin N))).PairwiseDisjoint id →
      (∀ a∈P,a.card=2) → P.card*p^2≤8*η → Good P X (p^2) η)
    (cap : k*p^2≤8*η) (q0 : 0≤q)
    (entropy : (1+((n+1:ℕ):ℝ)*N)*(2*exp (-(α*γ/4/4^(z+1)*N*p^2)/32))<1)
    (rate : q*((2*(d+1):ℕ):ℝ)≤α*γ/4/4^(z+1)*N*p^2-16*η*(p^2*N))
    (budget : ((2*(d+1):ℕ):ℝ)*(n+1:ℕ)<(α*γ/4/4^(z+1)*N*p^2-16*η*(p^2*N))*k)
    (depth : ((n+1:ℕ):ℝ)<q^z) :
    ∃ f : Fin (n+1) ↪ Fin N,(∀ i,f i∈L i.val) ∧
      ∀ (i : ℕ) (h : i<n),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,by omega⟩) := by
  classical
  have eps : ε*p≤γ*p/4 := by nlinarith only [mul_le_mul_of_nonneg_right eg pp.le]
  obtain ⟨D,inc,edge⟩ := RegularPathCleaning.clean_path G n L s p ε (γ*p) (mul_pos gp pp) e1 eps
    (fun i hi => by exact_mod_cast (four.trans (size i hi))) reg den
  let h := α*γ*N*p^2/4
  have np : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt (Classical.arbitrary (Fin N)).isLt)
  have hp : 0<h := by dsimp [h]; positivity
  have hs : h/4^(z+1)=α*γ/4/4^(z+1)*N*p^2 := by dsimp [h]; ring
  have root : h≤(D 0).card := by
    have a0 := size 0 (Nat.zero_le _)
    have c0 := (inc 0 (Nat.zero_le _)).2
    dsimp [h]
    nlinarith only [a0,c0,mul_le_mul_of_nonneg_right cd (show 0≤α*N*p by positivity),four]
  have room i (hi : i+1<n+1) x (hx : x∈D i) : h≤((D (i+1)).filter (G.Adj x)).card := by
    have fit := (edge i (by omega)).2 x hx
    dsimp [h]
    nlinarith only [fit,mul_le_mul_of_nonneg_left (size (i+1) (by omega)) (mul_pos gp pp).le]
  obtain ⟨U,dis,start,neigh⟩ := PathDegreeBuckets.prepare G D (n+1) z h hp root room (by rwa [hs])
  obtain ⟨f,mem,adj⟩ := ConstrainedPath.embed G X sub (n+1) z d k U D s (p^2) η (h/4^(z+1)) q
    (sq_nonneg _) (by positivity) dis start (fun i hi y hy => near i (by omega) y ((inc i (by omega)).1 hy))
    (fun i hi => (edge i (by omega)).1) neigh multi hit cap q0 (by rwa [hs]) (by rwa [hs]) depth
  exact ⟨f,fun i => (inc i.val (by omega)).1 (mem i),fun i hi => adj i (by omega)⟩

#print axioms embed
end RegularListPath
