import contributions.Erdos559.SteinerDensityBridge
import contributions.Erdos559.SteinerAllReservoir

namespace SteinerDensityBridge
open Finset SparseRamseySlicing SteinerRichBlocks
variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Apply the sampled reservoir to cells selected after seeing the coloring.
The red-density coefficient is independent of the regularity tolerance. -/
theorem sample_cells {t : ℕ} (U R : Finset V) (Y Z : Finset (Finset V)) (B' : Finset V → Finset V)
    (C M m a b s r : ℕ) (β κ p q e : ℝ) (cell : Fin t → Finset V) (bad : Finset (Fin t×Fin t))
    (cp : 0<C) (mp : 0 < m) (up : 0<U.card) (pp : 0<p) (β0 : 0≤β) (βs : β≤1/4)
    (δpos : 0 < κ/2-3*β) (Mpos : 0 < M) (design : (U.card:ℝ)^2 ≤ M*(C:ℝ)^2)
    (reserv : HasReservoir U Y M C t m β p) (zY : Z⊆Y) (many : κ*Y.card ≤ Z.card)
    (rU : R⊆U) (cr : ∀ i, cell i⊆R) (sc : ∀ i, (cell i).card=m)
    (dis : ∀ i j, i≠j → Disjoint (cell i) (cell j)) (bp : 2≤b) (sb : s≤b) (rp : 2≤r)
    (rt : 4*r≤t) (need : (a+b).choose a ≤ r) (sparse : 2^(r+1)*r.choose 2*bad.card ≤ t.choose 2)
    (ord : ∀ z∈bad, z.1<z.2)
    (reg : ∀ i j, i<j → (i,j)∉bad → RegularPair H q e (cell i) (cell j))
    (uniq : ∀ B∈Y, ∀ D∈Y, ∀ x∈B, ∀ y∈B, x≠y → x∈D → y∈D → B=D)
    (bs : ∀ B∈Z, B' B⊆B) (del : ∀ B∈Z, 8*((B\B' B).card:ℝ) ≤ β*t*(C*m/(U.card:ℝ)))
    (hit : ∀ B∈Z, ∀ A⊆R∩B' B, s≤A.card → ∃ x∈A, ∃ y∈A, H.Adj x y)
    (enough : 8 ≤ C*m/(U.card:ℝ)) :
    let τ := (κ/2-3*β)/((2:ℝ)^(r+1)*128*b^2)
    ∃ Q : Finset (Fin t), Q.card=a ∧ ∀ i∈Q, ∀ j∈Q, i<j →
      RegularPair H q e (cell i) (cell j) ∧ τ*p ≤ (H.edgeDensity (cell i) (cell j):ℝ) := by
  classical
  let μ := (C:ℝ)*m/U.card
  let k := ⌊μ/4⌋₊
  have ku : (k:ℝ) ≤ μ/4 := Nat.floor_le (by dsimp [μ]; positivity)
  have kl : μ/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kp : 0 < k := by
    by_contra! fail
    have eq : k=0 := by omega
    rw [eq,Nat.cast_zero] at kl
    dsimp [μ] at kl
    linarith only [kl,enough]
  have cut : (C:ℝ)*m ≤ 8*U.card*k := by
    have pos : (0:ℝ)<U.card := by exact_mod_cast up
    have h : μ ≤ 8*k := by dsimp [μ] at kl ⊢; linarith only [kl,enough]
    exact (div_le_iff₀ pos).mp h |> fun h => by linarith only [h]
  obtain ⟨D,dz,count,good⟩ := reserv cell (fun i => (cr i).trans rU) sc dis Z zY κ (by linarith) many
  have dp : D.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos (mul_pos δpos pp) (Nat.cast_pos.mpr Mpos)).trans_le count))
  obtain ⟨τp,mc⟩ := density_budget p _ U.card C M D.card m k r b pp δpos (by exact_mod_cast up)
    (by omega) (Nat.cast_pos.mpr mp) (Nat.cast_nonneg _) design (Nat.cast_nonneg _) count cut
  let τ := (κ/2-3*β)/((2:ℝ)^(r+1)*128*b^2)
  have increment : (1:ℝ)*((k:ℝ)^2) ≤ (((b+1-s)*k^2:ℕ):ℝ) := by
    push_cast; gcongr; exact_mod_cast (show 1≤b+1-s by omega)
  obtain ⟨Q,sz,clean⟩ := on_cells H cell bad D B' a b s r k β q e (τ*p*m^2) β0 βs (by dsimp [τ] at *; positivity)
    kp bp rp rt need dp sparse ord reg dis (fun B hb D' hd => uniq B (zY (dz hb)) D' (zY (dz hd)))
    (fun B hb => bs B (dz hb)) (fun B hb => by
      apply le_trans _ (good B hb (B' B) (bs B (dz hb)) (del B (dz hb)))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      have lt : (B' B∩cell i).card<k := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (Nat.cast_lt.mpr lt) ku⟩)
    (fun B hb A sub sa => hit B (dz hb) A (fun x hx => by
      obtain ⟨a,bb⟩ := mem_inter.mp (sub hx)
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
      exact mem_inter.mpr ⟨cr i hi,bb⟩) sa)
    (mc.trans_le (mul_le_mul_of_nonneg_left (by simpa using increment) (by positivity)))
  refine ⟨Q,sz,fun i hi j hj lt => ?_⟩
  obtain ⟨reg',edges⟩ := clean i hi j hj lt
  refine ⟨reg',?_⟩
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  rw [sc,sc,le_div_iff₀ (by positivity)]
  linarith only [edges]
#print axioms sample_cells
end SteinerDensityBridge
