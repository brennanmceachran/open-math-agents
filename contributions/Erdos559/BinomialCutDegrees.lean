import contributions.Erdos559.BinomialLargeCuts

namespace BinomialCutDegrees
open Finset SteinerBinomialCoupling BinomialLargeCuts
theorem count {N : ℕ} (X : Finset (Finset (Fin N))) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (sub : G≤graph X) (A B : Finset (Fin N)) :
    ∑ a∈A,(B.filter (G.Adj a)).card ≤ 2*(X∩cross A B).card := by
  classical
  let T := X∩cross A B
  have inc : G.interedges A B ⊆ T.biUnion (fun e => e.offDiag) := by
    intro z hz
    rw [SimpleGraph.mem_interedges_iff] at hz
    obtain ⟨ha,hb,adj⟩ := hz
    obtain ⟨ne,hx⟩ := sub adj
    have edge : ({z.1,z.2}:Finset (Fin N))∈T := by
      refine mem_inter.mpr ⟨hx,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩,?_⟩⟩
      exact mem_image.mpr ⟨z,mem_product.mpr ⟨ha,hb⟩,rfl⟩
    exact mem_biUnion.mpr ⟨_,edge,mem_offDiag.mpr ⟨by simp,by simp,ne⟩⟩
  have deg : ∑ a∈A,(B.filter (G.Adj a)).card = (G.interedges A B).card := by
    let f (a : Fin N) := (B.filter (G.Adj a)).image (fun b => (a,b))
    have dis : (A:Set (Fin N)).PairwiseDisjoint f := by
      intro a _ c _ ne
      apply disjoint_left.mpr
      intro z ha hc
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,eq⟩ := mem_image.mp hc
      exact ne (congrArg Prod.fst eq).symm
    have eq : A.biUnion f=G.interedges A B := by ext ⟨a,b⟩; simp [f,SimpleGraph.mem_interedges_iff]
    rw [←eq,card_biUnion dis]
    exact sum_congr rfl (fun a _ => (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm)
  rw [deg]
  calc _ ≤ _ := card_le_card inc
       _ ≤ ∑ e∈T,e.offDiag.card := card_biUnion_le
       _ = T.card*2 := sum_const_nat (fun e he => by
         have two := (mem_powersetCard.mp (mem_inter.mp (mem_inter.mp he).2).1).2
         rw [offDiag_card,two])
       _ = _ := Nat.mul_comm ..
#print axioms count
end BinomialCutDegrees
