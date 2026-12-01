import Mathlib

/-! Affine lines supply exact Steiner pair designs of arbitrarily large fixed
block size, at an ambient order between n and qn for every positive n. -/
namespace SteinerAffineDesign
open Finset
variable (K : Type*) [Field K] [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
variable [DecidableEq V]

noncomputable def block (x y : V) : Finset V := univ.image (AffineMap.lineMap x y : K → V)

theorem mem_block (x y z : V) : z∈block K x y ↔ z∈affineSpan K ({x,y}:Set V) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp [block]

theorem block_card (x y : V) (ne : x≠y) : (block K x y).card=Fintype.card K := by
  rw [block,card_image_of_injective _ (AffineMap.lineMap_injective K ne),card_univ]

theorem block_eq (x y u v : V) (ne : x≠y) (hx : x∈block K u v) (hy : y∈block K u v) :
    block K x y=block K u v := by
  have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne ((mem_block K _ _ _).mp hx) ((mem_block K _ _ _).mp hy) ne
  ext z
  simp only [mem_block,eq]

variable [Fintype V]

noncomputable def blocks : Finset (Finset V) :=
  (univ : Finset V).offDiag.image (fun z => block K z.1 z.2)

theorem size (B : Finset V) (hB : B∈blocks K) : B.card=Fintype.card K := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hB
  exact block_card K x y (mem_offDiag.mp h).2.2

theorem pair (x y : V) (ne : x≠y) :
    ((blocks K).filter (fun B => x∈B ∧ y∈B)).card=1 := by
  classical
  apply card_eq_one.mpr
  refine ⟨block K x y,?_⟩
  ext B
  constructor
  · intro h
    obtain ⟨bs,hx,hy⟩ := mem_filter.mp h
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp bs
    exact mem_singleton.mpr (block_eq K x y u v ne hx hy).symm
  · intro h
    rw [mem_singleton] at h
    subst B
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne⟩,rfl⟩,?_,?_⟩
    · exact (mem_block K _ _ _).mpr (left_mem_affineSpan_pair ..)
    · exact (mem_block K _ _ _).mpr (right_mem_affineSpan_pair ..)

/-- Supports all sufficiently large n up to an order enlargement by the
same fixed constant q; q can be chosen before n. -/
theorem orders (q n : ℕ) (prime : q.Prime) (np : 0<n) :
    ∃ N : ℕ, n≤N ∧ N≤q*n ∧ ∃ S : Finset (Finset (Fin N)),
      (∀ B∈S, B.card=q) ∧ ∀ x y : Fin N, x≠y →
      (S.filter (fun B => x∈B ∧ y∈B)).card=1 := by
  classical
  letI : Fact q.Prime := ⟨prime⟩
  let d := Nat.log q n + 1
  let V := Fin d → ZMod q
  have cnt : Fintype.card V=q^d := by simp [V,Fintype.card_fun]
  let N := Fintype.card V
  let e := Fintype.equivFin V
  let f (B : Finset V) := B.map e.toEmbedding
  have inj : Function.Injective f := by
    intro A B h
    exact Finset.map_injective e.toEmbedding h
  refine ⟨N,?_,?_,(blocks (V:=V) (ZMod q)).image f,?_,?_⟩
  · change n≤Fintype.card V
    rw [cnt]
    exact (Nat.lt_pow_succ_log_self prime.one_lt n).le
  · change Fintype.card V≤q*n
    rw [cnt,show d=Nat.log q n+1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q np.ne')
  · intro B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
    simpa [f] using (size (ZMod q) A ha)
  · intro x y ne
    let u := e.symm x
    let v := e.symm y
    have uv : u≠v := e.symm.injective.ne ne
    let S := blocks (V:=V) (ZMod q)
    have eqv : (S.image f).filter (fun B => x∈B ∧ y∈B) =
        (S.filter (fun B => u∈B ∧ v∈B)).image f := by
      ext B
      simp only [mem_filter,mem_image]
      constructor
      · rintro ⟨⟨A,ha,rfl⟩,hx,hy⟩
        exact ⟨A,⟨ha,by simpa [f,u] using hx,by simpa [f,v] using hy⟩,rfl⟩
      · rintro ⟨A,⟨ha,hx,hy⟩,rfl⟩
        exact ⟨⟨A,ha,rfl⟩,by simpa [f,u] using hx,by simpa [f,v] using hy⟩
    rw [eqv,card_image_of_injective _ inj]
    exact pair (ZMod q) u v uv
#print axioms orders
end SteinerAffineDesign
