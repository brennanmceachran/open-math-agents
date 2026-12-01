import contributions.Erdos559.SteinerLayerDegrees
import contributions.Erdos559.SteinerConstructedHost

namespace SteinerPowerHost
open Finset SteinerLayerDegrees SteinerSampledHost
variable {V : Type*} [Fintype V] [DecidableEq V] {z : ℕ}
variable (M : Fin z → Finset (Finset V)) (X : Finset (Tag z (Finset V)))

def layer (i : Fin z) : SimpleGraph (Finset V) where
  Adj a b := a∈M i ∧ b∈M i ∧ a≠b ∧ (i,({a,b}:Finset (Finset V)))∈X
  symm := ⟨fun _ _ ⟨a,b,ne,h⟩ => ⟨b,a,ne.symm,by simpa only [pair_comm] using h⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- The blow-ups of the third powers use independent sets as fibers.
A block-level edge may be witnessed by a walk of one, two, or three steps. -/
def powers : SimpleGraph V where
  Adj x y := x≠y ∧ ∃ i, ∃ a∈M i, ∃ b∈M i, a≠b ∧ x∈a ∧ y∈b ∧
    ∃ w : (layer M X i).Walk a b, w.length≤3
  symm := ⟨fun _ _ ⟨ne,i,a,ai,b,bi,ab,xa,yb,w,len⟩ =>
    ⟨ne.symm,i,b,bi,a,ai,ab.symm,yb,xa,w.reverse,by simpa using len⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (powers M X).Adj := Classical.decRel _

def gamma (Y : Finset (Finset V)) := host Y ⊔ powers M X

noncomputable instance (Y : Finset (Finset V)) : DecidableRel (gamma M X Y).Adj :=
  inferInstanceAs (DecidableRel ((host Y) ⊔ powers M X).Adj)

def reach (i : Fin z) : ℕ → Finset V → Finset (Finset V)
  | 0, a => {a}
  | n+1, a => (insert a (neighbors M X i a)).biUnion (reach i n)

theorem reach_self (i : Fin z) (n : ℕ) (a : Finset V) : a∈reach M X i n a := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih => exact mem_biUnion.mpr ⟨a,mem_insert_self ..,ih⟩

theorem reach_walk (i : Fin z) (n : ℕ) {a b : Finset V} (w : (layer M X i).Walk a b)
    (len : w.length≤n) : b∈reach M X i n a := by
  induction n generalizing a b with
  | zero =>
    cases w with
    | nil => exact mem_singleton_self _
    | cons h w => simp at len
  | succ n ih =>
    cases w with
    | nil => exact reach_self M X i _ _
    | cons h w =>
      obtain ⟨_,bi,ne,inc⟩ := h
      exact mem_biUnion.mpr ⟨_,mem_insert_of_mem (mem_filter.mpr ⟨bi,ne.symm,inc⟩),
        ih w (by change w.length+1≤n+1 at len; omega)⟩

theorem reach_count (i : Fin z) (d n : ℕ)
    (cap : ∀ a∈M i,(neighbors M X i a).card≤d) :
    ∀ a∈M i, (reach M X i n a).card ≤ (d+1)^n := by
  induction n with
  | zero => intro a _; simp [reach]
  | succ n ih =>
    intro a ha
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _b∈insert a (neighbors M X i a), (d+1)^n :=
          sum_le_sum (fun b hb => ih b (by rcases mem_insert.mp hb with rfl|hn; exact ha; exact (mem_filter.mp hn).1))
         _ ≤ (d+1)*(d+1)^n := by
          simp only [sum_const,nsmul_eq_mul]
          apply Nat.mul_le_mul_right
          exact (card_insert_le ..).trans (Nat.add_le_add_right (cap a ha) 1)
         _ = _ := by ring

theorem gamma_edges (Y : Finset (Finset V)) (q d : ℕ)
    (matchp : ∀ i, (M i:Set (Finset V)).PairwiseDisjoint id)
    (size : ∀ i, ∀ a∈M i,a.card=q) (cap : ∀ i, ∀ a∈M i,(neighbors M X i a).card≤d) :
    (gamma M X Y).edgeFinset.card ≤ (host Y).edgeFinset.card + z*Fintype.card V*q*(d+1)^3 := by
  classical
  let image (a b : Finset V) := (a ×ˢ b).image (fun uv => s(uv.1,uv.2))
  let partners (i : Fin z) (a : Finset V) := (reach M X i 3 a) ∩ M i
  let fromBlock (i : Fin z) (a : Finset V) := (partners i a).biUnion (image a)
  let E (i : Fin z) := (M i).biUnion (fromBlock i)
  have sub : (powers M X).edgeFinset⊆univ.biUnion E := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_,i,a,ha,b,hb,_,xa,yb,w,len⟩ := (powers M X).mem_edgeSet.mp ((powers M X).mem_edgeFinset.mp he)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
        ⟨b,mem_inter.mpr ⟨reach_walk M X i 3 w len,hb⟩,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨xa,yb⟩,rfl⟩⟩⟩⟩
  have blockBound (i) (a : Finset V) (ha : a∈M i) :
      (fromBlock i a).card≤(d+1)^3*(q*q) := by
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _b∈partners i a, q*q := sum_le_sum (fun b hb => card_image_le.trans (by
              rw [card_product,size _ _ ha,size _ _ (mem_inter.mp hb).2]))
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           apply Nat.mul_le_mul_right
           exact (card_le_card inter_subset_left).trans (reach_count M X i d 3 (cap i) a ha)
  have layerBound (i : Fin z) : (E i).card≤Fintype.card V*q*(d+1)^3 := by
    have cnt : (M i).card*q≤Fintype.card V := by
      have h := card_le_univ ((M i).biUnion id)
      rw [card_biUnion (matchp i)] at h
      simpa only [id_eq,sum_const_nat (size i)] using h
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _a∈M i,(d+1)^3*(q*q) := sum_le_sum (fun a ha => blockBound i a ha)
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul]
           nlinarith only [Nat.mul_le_mul_right (q*(d+1)^3) cnt]
  have bound : (powers M X).edgeFinset.card ≤ z*(Fintype.card V*q*(d+1)^3) := by
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    calc _ ≤ ∑ _i : Fin z, Fintype.card V*q*(d+1)^3 := sum_le_sum (fun i _ => layerBound i)
         _ = _ := by simp
  have eqv : (gamma M X Y).edgeFinset = (host Y).edgeFinset ∪ (powers M X).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,mem_union]; rfl
  rw [eqv]
  exact (card_union_le ..).trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using bound) _)
#print axioms gamma_edges
end SteinerPowerHost
