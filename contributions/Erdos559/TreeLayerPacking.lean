import contributions.Erdos559.TreeCliquePacking

namespace TreeLayerPacking
open Finset TreeCliquePacking
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

theorem layer (M : Finset (Finset V)) (S : Finset V) (k : ℕ) (kp : 0<k)
    (dis : (M:Set (Finset V)).PairwiseDisjoint id) (r : ℝ) (rp : 0≤r) :
    (∃ Z⊆M,M.card ≤ 2*Z.card ∧ ∀ B∈Z, ∃ D⊆B∩S,(D.card:ℝ)≤r ∧
      ∀ A⊆(B∩S)\D,A.card=k → ¬G.IsClique (A:Set V)) ∨
    ∃ F : Finset (Finset V), (F:Set (Finset V)).PairwiseDisjoint id ∧
      (∀ A∈F,A.card=k ∧ G.IsClique (A:Set V) ∧ ∃ B∈M,A⊆B∩S) ∧
      (M.card:ℝ)*r≤2*F.card*k := by
  classical
  choose P pack rest using fun B : Finset V => pack G (B∩S) k kp
  let Z := M.filter (fun B => ((P B).card:ℝ)*k≤r)
  by_cases many : M.card≤2*Z.card
  · left
    refine ⟨Z,filter_subset ..,many,?_⟩
    intro B hz
    have p := pack B
    have size : ((P B).biUnion id).card=(P B).card*k := by
      rw [card_biUnion p.1]; exact sum_const_nat (fun C hc => (p.2 C hc).2.1)
    exact ⟨(P B).biUnion id,biUnion_subset.mpr (fun C hc => (p.2 C hc).1),
      by rw [size,Nat.cast_mul]; exact (mem_filter.mp hz).2,rest B⟩
  · right
    let H := M\Z
    let F := H.biUnion P
    have strong (B) (hb : B∈H) : r≤((P B).card:ℝ)*k :=
      le_of_not_ge (fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,h⟩))
    have contain {B C} (hc : C∈P B) : C⊆B := ((pack B).2 C hc).1.trans (inter_subset_left ..)
    have across {B D} (hb : B∈H) (hd : D∈H) (bd : B≠D) {C E} (hc : C∈P B) (he : E∈P D) :
        Disjoint C E := (dis (mem_sdiff.mp hb).1 (mem_sdiff.mp hd).1 bd).mono (contain hc) (contain he)
    have pd : (H:Set (Finset V)).PairwiseDisjoint P := by
      intro B hb D hd bd
      apply disjoint_left.mpr
      intro C hc hC
      have sz := ((pack B).2 C hc).2.1
      obtain ⟨x,hx⟩ := card_pos.mp (sz ▸ kp)
      exact disjoint_left.mp (across hb hd bd hc hC) hx hx
    refine ⟨F,?_,?_,?_⟩
    · intro C hc E he ce
      obtain ⟨B,hb,bc⟩ := mem_biUnion.mp hc
      obtain ⟨D,hd,de⟩ := mem_biUnion.mp he
      by_cases eq : B=D
      · subst D; exact (pack B).1 bc de ce
      · exact across hb hd eq bc de
    · intro A hA
      obtain ⟨B,hb,ba⟩ := mem_biUnion.mp hA
      obtain ⟨sub,sz,cl⟩ := (pack B).2 A ba
      exact ⟨sz,cl,B,(mem_sdiff.mp hb).1,sub⟩
    · have cnt : H.card=M.card-Z.card := card_sdiff_of_subset (filter_subset ..)
      have half : M.card≤2*H.card := by omega
      have mass := sum_le_sum (s:=H) strong
      have fin : F.card=∑ B∈H,(P B).card := card_biUnion pd
      simp only [sum_const,nsmul_eq_mul,←sum_mul,←Nat.cast_sum,←fin] at mass
      have h : (M.card:ℝ)≤2*H.card := by exact_mod_cast half
      nlinarith only [mul_le_mul_of_nonneg_right h rp,mass]

#print axioms layer
end TreeLayerPacking
