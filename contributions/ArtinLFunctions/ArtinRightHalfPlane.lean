import OMAStatements.S_wp_artin_conjecture_l_functions

/-!
# The two-dimensional Artin Euler product on its initial half-plane

The representation may have ramification and the base may be any number field.
`ArtinEuler.halfPlane` gives absolute convergence and nonvanishing for real part
greater than one. The proof groups integral ideals by norm and uses a finite family
of determinant polynomials to control the local factors.

`ArtinHalfPlane.holomorphic` gives holomorphy on the same open half-plane by
locally uniform convergence of the finite Euler products.
-/

namespace ArtinPencil
open Filter Asymptotics
open scoped Topology
abbrev V := Fin 2 → ℂ

theorem differentiable (A : V →ₗ[ℂ] V) :
    Differentiable ℂ (fun z : ℂ => LinearMap.det (1-z • A)) := by
  intro z
  simp only [←LinearMap.det_toMatrix',map_sub,map_smul,Matrix.det_fin_two,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

theorem increment (A : V →ₗ[ℂ] V) :
    (fun z : ℂ => (LinearMap.det (1-z • A))⁻¹-1) =O[𝓝 0] (fun z : ℂ => z) := by
  have h := ((differentiable A 0).inv (by simp)).isBigO_sub
  simpa using h
#print axioms increment
end ArtinPencil

namespace ArtinAbsolute
open ArtinPencil Finset
/-- The local matrix is allowed to vary arbitrarily over a finite family.
Thus for any fixed finite-image representation only prime-norm summability
is needed to show absolute convergence of its two-dimensional Euler product. -/
theorem absolute {ι J : Type*} [Fintype J] (A : J → V →ₗ[ℂ] V) (pick : ι → J)
    (z : ι → ℂ) (hz : Summable (fun i => ‖z i‖)) :
    Summable (fun i => ‖(LinearMap.det (1-z i • A (pick i)))⁻¹-1‖) := by
  classical
  let w (j : J) (i : ι) := ‖(LinearMap.det (1-z i • A j))⁻¹-1‖
  have each (j : J) : Summable (w j) := (increment (A j)).comp_summable_norm hz
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_sum (s:=univ) (fun j _ => each j))
  intro i
  exact single_le_sum (f:=fun j => w j i) (fun _ _ => norm_nonneg _) (mem_univ (pick i))
#print axioms absolute
end ArtinAbsolute

namespace ArtinPrimeSum
open Filter Ideal NumberField Topology Finset Asymptotics IsDedekindDomain
open scoped nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K]
noncomputable abbrev count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem grouped (s : ℂ) (hs : 1<s.re) : LSeriesSummable (fun n => (count K n : ℂ)) s := by
  have lim : Tendsto (fun n : ℕ => (∑ k∈Icc 1 n,(count K k:ℝ))/(n:ℝ)) atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ←Nat.cast_sum,count]
    congr 1
    congr 1
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  exact_mod_cast LSeriesSummable_of_sum_norm_bigO_and_nonneg (f:=fun n => (count K n:ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using lim)) (fun n => Nat.cast_nonneg _) zero_le_one hs

theorem allIdeals (s : ℂ) (hs : 1<s.re) :
    Summable (fun I : Ideal (𝓞 K) => 1 / (absNorm I:ℝ)^s.re) := by
  classical
  let w (n : ℕ) := 1/(n:ℝ)^s.re
  have ls := (grouped K s hs).norm
  have grp : Summable (fun n => (count K n:ℝ)*w n) := by
    apply ls.congr
    intro n
    rw [LSeries.norm_term_eq]
    by_cases h : n=0
    · simp [h,w,Real.zero_rpow (by linarith : s.re≠0)]
    · simp [h,w,div_eq_mul_inv]
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.summable_iff.mp
  change Summable (fun a : Σ n : ℕ,{I : Ideal (𝓞 K) // absNorm I=n} => w (absNorm a.2.val))
  have hv (a : Σ n : ℕ,{I : Ideal (𝓞 K) // absNorm I=n}) : absNorm a.2.val=a.1 := a.2.property
  simp_rw [hv]
  apply (summable_sigma_of_nonneg (fun a => by dsimp [w]; positivity)).mpr
  letI (n : ℕ) : Fintype {I : Ideal (𝓞 K) // absNorm I=n} := (finite_setOfPred_absNorm_eq n).fintype
  refine ⟨fun n => (hasSum_fintype _).summable,?_⟩
  simpa [tsum_fintype,count,Nat.card_eq_fintype_card] using grp

theorem primes (s : ℂ) (hs : 1<s.re) :
    Summable (fun p : HeightOneSpectrum (𝓞 K) => ‖(absNorm p.asIdeal:ℂ)^(-s)‖) := by
  have h := (allIdeals K s hs).comp_injective (show Function.Injective (fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal) from fun p q eq => by cases p; cases q; congr)
  apply h.congr
  intro p
  have hp := NumberField.HeightOneSpectrum.one_lt_absNorm p
  rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hp)),Complex.neg_re,Real.rpow_neg (by positivity),Function.comp_apply,one_div]
#print axioms primes
end ArtinPrimeSum

namespace ArtinFrobenius
open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
theorem choices (p : HeightOneSpectrum (𝓞 K)) :
    ∃ (q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L),q.IsPrime ∧
    q.comap (algebraMap (𝓞 K) (𝓞 L))=p.asIdeal ∧ IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) := by
  classical
  letI : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨q,hq,above⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) p.asIdeal
  letI := hq
  have heq : q.under (𝓞 K)=p.asIdeal := above.1.symm
  let r := galRestrict (𝓞 K) K L (𝓞 L)
  letI : Finite (𝓞 L ≃ₐ[𝓞 K] 𝓞 L) := Finite.of_surjective r r.surjective
  letI := Algebra.isInvariant_of_isGalois' (𝓞 K) K L (𝓞 L)
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (𝓞 L ≃ₐ[𝓞 K] 𝓞 L) q
  obtain ⟨σ,rfl⟩ := r.surjective τ
  refine ⟨q,σ,hq.isPrime,heq,?_⟩
  intro x
  have mem := hτ x
  change r σ x-x^Nat.card (𝓞 K ⧸ q.under (𝓞 K)) ∈ q at mem
  rw [heq] at mem
  refine ⟨_,mem,?_⟩
  change algebraMap (𝓞 L) L (r σ x-x^_) = _
  rw [map_sub,map_pow]
  exact congrArg (fun a : L => a-(x:L)^Ideal.absNorm p.asIdeal) (algebraMap_galRestrict_apply (𝓞 K) σ x)
#print axioms choices
end ArtinFrobenius

namespace ArtinOrbit
open Finset
variable {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem det_average (ρ : Representation ℂ G V) (S : Finset G) (σ : G) (t : ℂ) (ht : ‖t‖<1) :
    LinearMap.det (1-t • (ρ σ ∘ₗ ((S.card:ℂ)⁻¹ • ∑ a∈S,ρ a))) ≠ 0 := by
  classical
  intro hz
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
  have fixed : x = t • ((S.card:ℂ)⁻¹ • ∑ a∈S,ρ (σ*a) x) := by
    have h := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    simpa [LinearMap.sum_apply,map_sum,Module.End.mul_apply] using h
  obtain ⟨g,_,maximal⟩ := univ.exists_max_image (fun a : G => ‖ρ a x‖) univ_nonempty
  let M := ‖ρ g x‖
  have pos : 0<M := (norm_pos_iff.mpr nx).trans_le (by simpa [M] using maximal 1 (mem_univ _))
  have eq : ρ g x = t • ((S.card:ℂ)⁻¹ • ∑ a∈S,ρ (g*(σ*a)) x) := by
    simpa [map_sum,Module.End.mul_apply] using congrArg (ρ g) fixed
  have lim : ‖∑ a∈S,ρ (g*(σ*a)) x‖ ≤ S.card*M := by
    calc _ ≤ ∑ a∈S,‖ρ (g*(σ*a)) x‖ := norm_sum_le .. 
         _ ≤ ∑ _a∈S,M := sum_le_sum (fun a _ => maximal _ (mem_univ _))
         _ = _ := by simp
  rcases S.eq_empty_or_nonempty with emp|non
  · simp [emp] at fixed
    exact nx fixed
  have cp : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr non
  have ne : ‖ρ g x‖ = ‖t‖*((S.card:ℝ)⁻¹*‖∑ a∈S,ρ (g*(σ*a)) x‖) := by
    conv_lhs => rw [eq]
    simp only [norm_smul,norm_inv,Complex.norm_natCast]
  have bound : (S.card:ℝ)⁻¹*‖∑ a∈S,ρ (g*(σ*a)) x‖ ≤ M := by
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ cp).mpr (by simpa [mul_comm] using lim)
  exact (not_lt_of_ge (show M ≤ ‖t‖*M from ne.le.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))))
    (by simpa using mul_lt_mul_of_pos_right ht pos)

#print axioms det_average
end ArtinOrbit

namespace ArtinLocal
open OMA.S_wp_artin_conjecture_l_functions NumberField IsDedekindDomain
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]

theorem norm_parameter {n : ℕ} (hn : 1<n) {s : ℂ} (hs : 0<s.re) : ‖(n:ℂ)^(-s)‖<1 := by
  have hr : 1<(n:ℝ) := by exact_mod_cast hn
  rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hr)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hr (by simpa using neg_lt_zero.mpr hs)

/-- Every individual Euler factor in the assigned two-dimensional Artin problem
is nonzero throughout the open right half-plane, including at ramified primes. -/
theorem localFactor_ne_zero (ρ : Representation ℂ (L ≃ₐ[K] L) (Fin 2 → ℂ))
    (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L) (s : ℂ) (hs : 0<s.re) :
    localFactor ρ p q σ s ≠ 0 := by
  classical
  unfold localFactor
  apply inv_ne_zero
  unfold inertiaProjection
  apply ArtinOrbit.det_average
  exact norm_parameter (NumberField.HeightOneSpectrum.one_lt_absNorm p) hs
#print axioms localFactor_ne_zero
end ArtinLocal

namespace ArtinEuler
open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- Absolute convergence and nonvanishing of the exact product appearing in H2. -/
theorem halfPlane (ρ : Representation ℂ (L ≃ₐ[K] L) (Fin 2 → ℂ))
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (agrees : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L),q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 L))=p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s,f p s=localFactor ρ p q σ s)
    (s : ℂ) (hs : 1<s.re) :
    Summable (fun p => ‖f p s-1‖) ∧ Multipliable (fun p => f p s) ∧ (∏' p,f p s)≠0 := by
  classical
  choose q σ prime above frob using ArtinFrobenius.choices (K:=K) (L:=L)
  let G := L ≃ₐ[K] L
  let subset (p : HeightOneSpectrum (𝓞 K)) := Finset.univ.filter (fun τ : G => IsInInertia τ (q p))
  let A (j : G × Finset G) := ρ j.1 ∘ₗ ((j.2.card:ℂ)⁻¹ • ∑ τ∈j.2,ρ τ)
  have eq (p) := agrees p (q p) (σ p) (prime p) (above p) (frob p) s
  have total : Summable (fun p => ‖f p s-1‖) := by
    simp_rw [eq]
    exact ArtinAbsolute.absolute A (fun p => (σ p,subset p)) _ (ArtinPrimeSum.primes K s hs)
  have ne (p) : 1+(f p s-1) ≠ 0 := by
    simpa [eq p] using ArtinLocal.localFactor_ne_zero ρ p (q p) (σ p) s (zero_lt_one.trans hs)
  exact ⟨total,by simpa using multipliable_one_add_of_summable total,
    by simpa using tprod_one_add_ne_zero_of_summable ne total⟩
#print axioms halfPlane
end ArtinEuler

namespace ArtinUniform
open ArtinPencil Finset Asymptotics Filter
open scoped Topology
/-- One Lipschitz estimate near zero works for all local matrices of a finite image. -/
theorem pencil_bound {J : Type*} [Fintype J] (A : J → V →ₗ[ℂ] V) :
    ∃ C δ : ℝ,0≤C ∧ 0<δ ∧ ∀ z : ℂ,‖z‖<δ → ∀ j,
      ‖(LinearMap.det (1-z • A j))⁻¹-1‖ ≤ C*‖z‖ := by
  classical
  have each (j : J) := (increment (A j)).exists_pos
  choose c pos lim using each
  let C := ∑ j,c j
  have joint : ∀ᶠ z : ℂ in 𝓝 0,∀ j,‖(LinearMap.det (1-z • A j))⁻¹-1‖ ≤ C*‖z‖ := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [(lim j).bound] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (single_le_sum (fun a _ => (pos a).le) (mem_univ j)) (norm_nonneg _))
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp joint
  exact ⟨C,δ,sum_nonneg (fun j _ => (pos j).le),dp,fun z hz => ball (by simpa using hz)⟩
#print axioms pencil_bound
end ArtinUniform

namespace ArtinUniformProduct
open ArtinPencil Filter
open scoped Topology
theorem analyticProduct {I J : Type*} [Fintype J] (A : J → V →ₗ[ℂ] V) (pick : I → J)
    (U : Set ℂ) (op : IsOpen U) (z : I → ℂ → ℂ) (dz : ∀ i,DifferentiableOn ℂ (z i) U)
    (m : I → ℝ) (sm : Summable m) (bound : ∀ i,∀ s∈U,‖z i s‖ ≤ m i)
    (nz : ∀ i,∀ s∈U,LinearMap.det (1-z i s • A (pick i)) ≠ 0) :
    DifferentiableOn ℂ (fun s => ∏' i,(LinearMap.det (1-z i s • A (pick i)))⁻¹) U := by
  classical
  let F (i : I) (s : ℂ) := (LinearMap.det (1-z i s • A (pick i)))⁻¹
  have hd (i) : DifferentiableOn ℂ (F i) U :=
    ((differentiable (A (pick i))).comp_differentiableOn (dz i)).inv (nz i)
  obtain ⟨C,δ,cp,dp,lim⟩ := ArtinUniform.pencil_bound A
  have major : ∀ᶠ i in cofinite,∀ s∈U,‖F i s-1‖ ≤ C*m i := by
    filter_upwards [sm.tendsto_cofinite_zero.eventually_lt_const dp] with i hi s hs
    exact (lim _ ((bound i s hs).trans_lt hi) (pick i)).trans (mul_le_mul_of_nonneg_left (bound i s hs) cp)
  have conv := Summable.hasProdLocallyUniformlyOn_one_add (f:=fun i s => F i s-1) op
    (sm.mul_left C) major (fun i => (hd i).continuousOn.sub continuousOn_const)
  have cover : HasProdLocallyUniformlyOn F (fun s => ∏' i,F i s) U := by simpa using conv
  apply (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp cover).differentiableOn _ op
  exact Eventually.of_forall (fun T => DifferentiableOn.fun_finsetProd (u:=T) (fun i _ => hd i))
#print axioms analyticProduct
end ArtinUniformProduct

namespace ArtinHalfPlane
open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem holomorphic (ρ : Representation ℂ (L ≃ₐ[K] L) (Fin 2 → ℂ))
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (agrees : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 L))=p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s,f p s=localFactor ρ p q σ s) :
    DifferentiableOn ℂ (fun s => ∏' p,f p s) {s : ℂ | 1<s.re} := by
  classical
  choose q σ prime above frob using ArtinFrobenius.choices (K:=K) (L:=L)
  let G := L ≃ₐ[K] L
  let subset (p : HeightOneSpectrum (𝓞 K)) := Finset.univ.filter (fun τ : G => IsInInertia τ (q p))
  let A (j : G × Finset G) := ρ j.1 ∘ₗ ((j.2.card:ℂ)⁻¹ • ∑ τ∈j.2,ρ τ)
  let pick (p) := (σ p,subset p)
  let z (p : HeightOneSpectrum (𝓞 K)) (s : ℂ) := (Ideal.absNorm p.asIdeal:ℂ)^(-s)
  have eq (p s) : f p s = (LinearMap.det (1-z p s • A (pick p)))⁻¹ := agrees p _ _ (prime p) (above p) (frob p) s
  simp_rw [eq]
  intro s hs
  obtain ⟨a,ha,has⟩ := exists_between (show 1<s.re from hs)
  let U := {w : ℂ | a<w.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have normz (p w) : ‖z p w‖=(Ideal.absNorm p.asIdeal:ℝ)^(-w.re) := by
    dsimp only [z]
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by
      exact_mod_cast Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm p)),Complex.neg_re]
  have dh : DifferentiableOn ℂ (fun w => ∏' p,(LinearMap.det (1-z p w • A (pick p)))⁻¹) U := by
    refine ArtinUniformProduct.analyticProduct A pick U op z ?_ (fun p => ‖z p (a:ℂ)‖) ?_ ?_ ?_
    · intro p
      have hp : (Ideal.absNorm p.asIdeal:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm p)).ne'
      exact (differentiable_id.neg.const_cpow (Or.inl hp)).differentiableOn
    · exact ArtinPrimeSum.primes K a ha
    · intro p w hw
      rw [normz,normz,Complex.ofReal_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le)
        (neg_le_neg (show a≤w.re from le_of_lt hw))
    · intro p w hw
      have good := ArtinLocal.localFactor_ne_zero ρ p (q p) (σ p) w (by exact zero_lt_one.trans (ha.trans hw))
      exact fun h => good (by change (LinearMap.det (1-z p w • A (pick p)))⁻¹=0; rw [h,inv_zero])
  exact (dh.differentiableAt (op.mem_nhds has)).differentiableWithinAt
#print axioms holomorphic
end ArtinHalfPlane
