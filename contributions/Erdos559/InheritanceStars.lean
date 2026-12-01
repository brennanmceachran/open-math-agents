import contributions.Erdos559.InheritanceObstructions
import contributions.Erdos559.BinomialLargeCuts

namespace InheritanceStars
open Finset SteinerBinomialCoupling InheritanceObstructions BinomialLargeCuts
variable {N : ℕ}
abbrev V (N : ℕ) := Fin N
def center (z : V N × V N) (b : Bool) := if b then z.2 else z.1
def star (v : V N) (L : Finset (V N)) := L.image (fun x => ({v,x}:Finset (V N)))
def bundle (F : Finset (V N × V N)) (L : (V N × V N) → Bool → Finset (V N)) :=
  (F ×ˢ (univ : Finset Bool)).biUnion (fun z => star (center z.1 z.2) (L z.1 z.2))

theorem center_mem (e : V N × V N) (b) : center e b∈ends e := by cases b <;> simp [center,ends]

/-- Disjoint requests use distinct graph edges, even if the two roots of
one request coincide. Leaf classes for its two sides must be disjoint. -/
theorem geometry (F : Finset (V N × V N)) (A : Bool → Finset (V N)) (L : (V N × V N) → Bool → Finset (V N))
    (q : Bool → ℕ) (dis : Disjoint (A false) (A true)) (sep : (F:Set (V N × V N)).PairwiseDisjoint ends)
    (out : ∀ e∈F,∀ b t,center e b∉A t)
    (sub : ∀ e∈F,∀ b,L e b⊆A b) (sz : ∀ e∈F,∀ b,(L e b).card=q b) :
    bundle F L⊆allEdges (V N) ∧ Disjoint (cross (A false) (A true)) (bundle F L) ∧
      (bundle F L).card=F.card*(q false+q true) := by
  classical
  have coord {e f} (he : e∈F) (hf : f∈F) {b t x y} (hx : x∈L e b) (hy : y∈L f t)
      (eq : ({center e b,x}:Finset (V N))={center f t,y}) : center e b=center f t ∧ x=y := by
    have hc : center e b∈({center f t,y}:Finset (V N)) := eq ▸ mem_insert_self ..
    have hl : x∈({center f t,y}:Finset (V N)) := by rw [←eq]; simp
    simp only [mem_insert,mem_singleton] at hc hl
    exact ⟨hc.resolve_right (fun h => out e he b t (h ▸ sub f hf t hy)),
      hl.resolve_left (fun h => out f hf t b (h ▸ sub e he b hx))⟩
  constructor
  · intro edge mem
    obtain ⟨⟨e,b⟩,z,hs⟩ := mem_biUnion.mp mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    have he := (mem_product.mp z).1
    have ne : center e b≠x := fun eq => out e he b b (eq ▸ sub e he b hx)
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩
  constructor
  · apply disjoint_left.mpr
    intro edge hc hs
    obtain ⟨⟨e,b⟩,z,st⟩ := mem_biUnion.mp hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp st
    obtain ⟨⟨a,d⟩,ab,eq⟩ := mem_image.mp (mem_inter.mp hc).2
    have mem : center e b∈({a,d}:Finset (V N)) := eq.symm ▸ mem_insert_self ..
    simp only [mem_insert,mem_singleton] at mem
    exact mem.elim (fun h => out e (mem_product.mp z).1 b false (h ▸ (mem_product.mp ab).1))
      (fun h => out e (mem_product.mp z).1 b true (h ▸ (mem_product.mp ab).2))
  · have disj : (↑(F ×ˢ (univ:Finset Bool)) : Set ((V N × V N) × Bool)).PairwiseDisjoint
        (fun z => star (center z.1 z.2) (L z.1 z.2)) := by
      rintro ⟨e,b⟩ he ⟨f,t⟩ hf ne
      apply disjoint_left.mpr
      intro edge h1 h2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
      obtain ⟨y,hy,eq⟩ := mem_image.mp h2
      have hE := (mem_product.mp he).1
      have hF := (mem_product.mp hf).1
      obtain ⟨cc,xy⟩ := coord hE hF hx hy eq.symm
      have ef : e=f := by
        by_contra no
        exact disjoint_left.mp (sep hE hF no) (center_mem e b) (cc ▸ center_mem f t)
      apply ne
      apply Prod.ext ef
      have xb := sub e hE b hx
      have xt : x∈A t := xy ▸ sub f hF t hy
      cases b <;> cases t
      · rfl
      · exact (disjoint_left.mp dis xb xt).elim
      · exact (disjoint_left.mp dis xt xb).elim
      · rfl
    unfold bundle
    rw [card_biUnion disj]
    calc
      _ = ∑ z∈F ×ˢ (univ:Finset Bool),q z.2 := by
        apply sum_congr rfl
        rintro ⟨e,b⟩ h
        have he := (mem_product.mp h).1
        rw [star,card_image_of_injOn,sz e he b]
        intro x hx y hy eq
        exact (coord he he hx hy eq).2
      _ = _ := by simp [sum_product, Fintype.sum_bool, Nat.add_comm]

end InheritanceStars
