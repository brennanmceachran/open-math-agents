import contributions.Erdos559.SparseRegularCells
import contributions.Erdos559.SteinerRegularCore

namespace SteinerDensityBridge
open Finset SparseRamseySlicing SteinerRegularCore
variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem density_budget (p δ N C M D m k : ℝ) (r b : ℕ)
    (pp : 0<p) (lp : 0<δ) (np : 0<N) (bp : 0<b) (mp : 0 < m) (kp : 0≤k)
    (den : N^2 ≤ M*C^2) (cp : 0≤C) (count : δ*p*M ≤ D) (cut : C*m ≤ 8*N*k) :
    let τ := δ/((2:ℝ)^(r+1)*128*b^2)
    0 < τ ∧ (b:ℝ)^2*(τ*p*m^2) < D/(2:ℝ)^(r+1)*k^2 := by
  dsimp only
  have m0 : 0≤M := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg C),sq_pos_of_pos np]
  have d0 : 0≤D := le_trans (by positivity) count
  have cut2 := pow_le_pow_left₀ (mul_nonneg cp mp.le) cut 2
  have h1 := mul_le_mul_of_nonneg_right den (sq_nonneg m)
  have h2 := mul_le_mul_of_nonneg_left cut2 m0
  have h3 : m^2 ≤ 64*M*k^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos np)
    linarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos lp pp).le
  have h5 := mul_le_mul_of_nonneg_right count (sq_nonneg k)
  constructor
  · positivity
  · have pb : (0:ℝ)<b := by exact_mod_cast bp
    field_simp
    nlinarith only [mul_lt_mul_of_pos_right (show δ*p*m^2 < 128*D*k^2 by nlinarith only [h4,h5,mul_pos (mul_pos lp pp) (sq_pos_of_pos mp)]) (sq_pos_of_pos pb)]

theorem on_cells {t : ℕ} (V₀ : Fin t → Finset V) (bad : Finset (Fin t×Fin t))
    (D : Finset (Finset V)) (B' : Finset V → Finset V) (a b s r k : ℕ) (β p e w : ℝ)
    (β0 : 0≤β) (βs : β≤1/4) (w0 : 0≤w) (kp : 0 < k) (bp : 2≤b) (rp : 2≤r) (rt : 4*r≤t)
    (need : (a+b).choose a ≤ r) (dn : D.Nonempty)
    (sparse : 2^(r+1)*r.choose 2*bad.card ≤ t.choose 2)
    (ord : ∀ z∈bad, z.1<z.2)
    (reg : ∀ i j, i<j → (i,j)∉bad → RegularPair H p e (V₀ i) (V₀ j))
    (dis : ∀ i j, i≠j → Disjoint (V₀ i) (V₀ j))
    (unique : ∀ B∈D, ∀ Q∈D, ∀ x∈B, ∀ y∈B, x≠y → x∈Q → y∈Q → B=Q)
    (bs : ∀ B∈D, B' B ⊆ B)
    (few : ∀ B∈D, ((univ.filter (fun i => ((B' B∩V₀ i).card)<k)).card:ℝ) ≤ β*t)
    (avoid : ∀ B∈D, ∀ Y⊆(univ.biUnion V₀)∩B' B, s≤Y.card → ∃ x∈Y, ∃ y∈Y, H.Adj x y)
    (weight : (b:ℝ)^2*w < (D.card:ℝ)/(2:ℝ)^(r+1)*(((b+1-s)*k^2:ℕ):ℝ)) :
    ∃ Q : Finset (Fin t), Q.card=a ∧ ∀ i∈Q, ∀ j∈Q, i<j →
      RegularPair H p e (V₀ i) (V₀ j) ∧ w ≤ (H.interedges (V₀ i) (V₀ j)).card := by
  classical
  let F := bad.image (fun z => ({z.1,z.2} : Finset (Fin t)))
  let A (B : Finset V) := univ.filter (fun i => k≤(B' B∩V₀ i).card)
  have rich (B) (hB : B∈D) : t-t/4 ≤ (A B).card := by
    have hcount := card_filter_add_card_filter_not (s := (univ : Finset (Fin t))) (fun i => k≤(B' B∩V₀ i).card)
    simp only [not_le,card_univ,Fintype.card_fin] at hcount
    have lo := (few B hB).trans (mul_le_mul_of_nonneg_right βs (Nat.cast_nonneg (α := ℝ) t))
    have n : 4*((univ.filter (fun i => (B' B∩V₀ i).card<k)).card) ≤ t := by exact_mod_cast (show (4:ℝ)*((univ.filter (fun i => (B' B∩V₀ i).card<k)).card:ℝ) ≤ t by linarith only [lo])
    change (A B).card+_=t at hcount
    omega
  obtain ⟨Q,_,sz,clean,dense⟩ := extract H univ V₀ D F A id (fun B i => B' B∩V₀ i)
    a b s k r (t-t/4) kp bp rp (by omega) (by simp) (by simp; omega) need dn
    (by intro z hz; obtain ⟨u,hu,rfl⟩ := mem_image.mp hz; exact ⟨subset_univ _,by simp [(ord u hu).ne]⟩)
    (fun B hb => ⟨subset_univ _,rich B hb⟩)
    (by simp only [card_univ,Fintype.card_fin]; exact (Nat.mul_le_mul_left _ card_image_le).trans sparse)
    (fun i _ j _ ne => dis i j ne) unique
    (fun B hB i _ x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,bs B hB (mem_inter.mp hx).1⟩)
    (fun B _ i hi => (mem_filter.mp hi).2)
    (fun B hb Y yY sy => avoid B hb Y (fun x hx => by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (yY hx)
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,(mem_inter.mp hi).2⟩,(mem_inter.mp hi).1⟩) sy)
    w w0 weight
  refine ⟨Q,sz,fun i hi j hj lt => ⟨reg i j lt (fun h => ?_),dense i hi j hj lt⟩⟩
  exact clean _ (mem_image.mpr ⟨(i,j),h,rfl⟩) (by simpa using insert_subset hi (singleton_subset_iff.mpr hj))
#print axioms on_cells
end SteinerDensityBridge
