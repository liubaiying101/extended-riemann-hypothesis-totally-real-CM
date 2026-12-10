module

public import Lib.HilbertModularForms.Silliman.Theta.ThetaGaussian
public import Lib.HilbertModularForms.Silliman.Theta.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.Theta.WeilFinite
public import Lib.HilbertModularForms.Silliman.Theta.WeilFiniteStabilizer

/-!
# Finite Adelic Fourier Transform and `S`-Inversion of `thetaAdelic`

Computes `integral_addChar_finiteAdelicIdeal`, evaluates `weilFinite slSwap (boxIndicator I x₀)`,
and applies lattice Poisson summation on `E8Real F` together with `fourier_thetaGaussian_swap` to
prove `slash_4_thetaAdelic_swap_box`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding
open scoped Classical FourierTransform Matrix nonZeroDivisors NumberField Real
  RealInnerProductSpace SchwartzMap

namespace Lib.HilbertModularForms.Silliman.Theta

section FiniteFourierAndPoisson

variable {F : Type} [Field F] [NumberField F]

/-- 1D finite-adelic Fourier transform of `1_{I Ô}` at `a ∈ F`. -/
theorem integral_addChar_finiteAdelicIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : F) :
    (∫ w : 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (-(w * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) : ℂ) *
          (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) w
        ∂(finiteAdeleHaar F)) =
      if a ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹
      else 0 := by
  let Dinv : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have hDinv_eq : ((Dinv : FractionalIdeal (𝓞 F)⁰ F)) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := rfl
  have hI_meas : (finiteAdeleHaar F).real (finiteAdelicIdeal I) =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)⁻¹ := by
    simpa using TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal I
  by_cases ha : a ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    have htriv : ∀ w ∈ (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]),
        finiteAdeleAddChar F (-(w * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) = 1 := by
      intro w hw
      have ha_inv : a ∈ ((Dinv * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [Units.val_mul, hDinv_eq, Units.val_inv_eq_inv_val,
          ← FractionalIdeal.dual_eq_mul_inv]
        exact ha
      have ha_ad : algebraMap F 𝔸ᶠ[𝓞 F, F] a ∈ finiteAdelicIdeal (Dinv * I⁻¹) :=
        (algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr ha_inv
      have hwa : -(w * algebraMap F 𝔸ᶠ[𝓞 F, F] a) ∈ finiteAdelicIdeal Dinv := by
        refine (finiteAdelicIdeal Dinv).neg_mem ?_
        have hm := mul_mem_finiteAdelicIdeal hw ha_ad
        rwa [mul_comm I (Dinv * I⁻¹), mul_assoc, inv_mul_cancel, mul_one] at hm
      have h1 := (forall_finiteAdeleAddChar_mul_eq_one_iff (K := F) _).mpr hwa 1 (one_mem _)
      simpa using h1
    have hfn : (fun w : 𝔸ᶠ[𝓞 F, F] ↦
          (finiteAdeleAddChar F (-(w * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) w) =
        (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) := by
      ext w
      by_cases hw : w ∈ finiteAdelicIdeal I
      · simp [Set.indicator_of_mem hw, htriv w hw]
      · simp [Set.indicator_of_notMem hw]
    rw [hfn, MeasureTheory.integral_indicator (isOpen_finiteAdelicIdeal I).measurableSet]
    simp_rw [Pi.one_apply]
    rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, hI_meas]
    simp [Complex.ofReal_inv, Complex.ofReal_ratCast]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    rw [FractionalIdeal.mem_dual (Units.ne_zero I)] at ha
    push Not at ha
    obtain ⟨b, hbI, hb_tr⟩ := ha
    let b₀ : 𝔸ᶠ[𝓞 F, F] := algebraMap F 𝔸ᶠ[𝓞 F, F] b
    have hb₀_mem : b₀ ∈ finiteAdelicIdeal I := (algebraMap_mem_finiteAdelicIdeal_iff I b).mpr hbI
    let J := ∫ w : 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (-(w * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) : ℂ) *
        (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) w
      ∂(finiteAdeleHaar F)
    have hshift : J = (finiteAdeleAddChar F (-(b₀ * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) : ℂ) * J := by
      dsimp only [J]
      conv_lhs => rw [← MeasureTheory.integral_add_right_eq_self _ b₀]
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      have hmem_iff : w + b₀ ∈ finiteAdelicIdeal I ↔ w ∈ finiteAdelicIdeal I :=
        (finiteAdelicIdeal I).add_mem_iff_left hb₀_mem
      by_cases hw : w ∈ finiteAdelicIdeal I
      · have hwb : w + b₀ ∈ finiteAdelicIdeal I := hmem_iff.mpr hw
        simp only [Set.indicator_of_mem hwb, Set.indicator_of_mem hw, Pi.one_apply, mul_one]
        rw [add_mul, neg_add, add_comm (-(w * algebraMap F 𝔸ᶠ[𝓞 F, F] a)),
          AddChar.map_add_eq_mul, Circle.coe_mul]
      · have hwb : w + b₀ ∉ finiteAdelicIdeal I := mt hmem_iff.mp hw
        simp [Set.indicator_of_notMem hwb, Set.indicator_of_notMem hw]
    have hchi_ne : (finiteAdeleAddChar F (-(b₀ * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) : ℂ) ≠ 1 := by
      have hba : -(b₀ * algebraMap F 𝔸ᶠ[𝓞 F, F] a) = algebraMap F 𝔸ᶠ[𝓞 F, F] (-(a * b)) := by
        simp [b₀, map_neg, map_mul, mul_comm]
      rw [hba, finiteAdeleAddChar_algebraMap, TauCeti.numberFieldTraceChar_apply, map_neg,
        Rat.cast_neg, AddChar.map_neg_eq_inv, Circle.coe_inv]
      intro hinv
      have h1 : (Real.fourierChar (Algebra.trace ℚ F (a * b) : ℝ) : ℂ) = 1 :=
        inv_eq_one.mp hinv
      rw [Real.fourierChar_apply, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hkR : (Algebra.trace ℚ F (a * b) : ℝ) = k := by
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hkC : ((Algebra.trace ℚ F (a * b) : ℚ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ hpi
          simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ratCast] at hk
          linear_combination hk
        exact_mod_cast hkC
      exact hb_tr ⟨k, by exact_mod_cast hkR.symm⟩
    have hmul : (1 - (finiteAdeleAddChar F (-(b₀ * algebraMap F 𝔸ᶠ[𝓞 F, F] a)) : ℂ)) * J = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hchi_ne.symm)

theorem weilFinite_slSwap_box [NumberField.IsTotallyReal F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ m : Fin 8 → F) :
    weilFinite (slSwap (F := F)) (boxIndicator I x₀) (diag8 m) =
      if ∀ i, (G_E8.map (Int.castRingHom F) *ᵥ m) i ∈
          FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
        ((ZLattice.covolume (latE8 I) : ℂ)⁻¹) *
          Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, toE8 m⟫)
      else 0 := by
  have hΦ := boxIndicator_mem_TestFn (F := F) I x₀
  rw [weilFinite_slSwap hΦ]
  dsimp only
  let u : Fin 8 → F := G_E8.map (Int.castRingHom F) *ᵥ m
  have hB (y : Fin 8 → 𝔸ᶠ[𝓞 F, F]) :
      B_E8 y (diag8 m) = ∑ i : Fin 8, y i * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i) := by
    rw [B_E8_dot_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [u, Matrix.mulVec, dotProduct, diag8, Matrix.map_apply, eq_intCast, map_sum,
      map_mul, map_intCast]
  have h_integrand (y : Fin 8 → 𝔸ᶠ[𝓞 F, F]) :
      (finiteAdeleAddChar F (-(B_E8 y (diag8 m))) : ℂ) * boxIndicator I x₀ y =
        ∏ i : Fin 8,
          ((finiteAdeleAddChar F (-(y i * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
              (y i - algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i))) := by
    rw [hB y, ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, circle_coe_prod, boxIndicator,
      ← Finset.prod_mul_distrib]
  have hfactor :
      (∫ y : Fin 8 → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(B_E8 y (diag8 m))) : ℂ) * boxIndicator I x₀ y ∂(muVec F 8)) =
        ∏ i : Fin 8, ∫ t : 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
              (t - algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i)) ∂(finiteAdeleHaar F) := by
    simp_rw [h_integrand]
    exact integral_muVec_pi_mul _ fun i ↦ integrable_addChar_indicator_sub I (u i) (x₀ i)
  have hshift_1d (i : Fin 8) :
      (∫ t : 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
              (t - algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i)) ∂(finiteAdeleHaar F)) =
        (finiteAdeleAddChar F (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i) * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
          (if u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
            ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹
          else 0) := by
    rw [← MeasureTheory.integral_add_right_eq_self _ (algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i)),
      ← integral_addChar_finiteAdelicIdeal I (u i), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [add_sub_cancel_right]
    rw [add_mul, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  rw [hfactor]
  simp_rw [hshift_1d]
  by_cases hu : ∀ i, u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hprod_eq : (∏ i : Fin 8,
          (finiteAdeleAddChar F (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i) * algebraMap F 𝔸ᶠ[𝓞 F, F] (u i))) : ℂ) *
            (if u i ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
              ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ else 0)) =
        (∏ i : Fin 8, (finiteAdeleAddChar F (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i * u i))) : ℂ)) *
          ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ ^ 8 := by
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hu _) h), map_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin]
    rw [hprod_eq]
    have hcov : ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ ^ 8 =
        ((ZLattice.covolume (latE8 I) : ℂ)⁻¹) := by
      have hcovI : ZLattice.covolume (E := mixedSpace F) (idealLattice F I) =
          ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
            Real.sqrt |(NumberField.discr F : ℝ)| := by
        rw [NumberField.mixedEmbedding.covolume_idealLattice,
          show InfinitePlace.nrComplexPlaces F = 0 from by
            simp [InfinitePlace.nrComplexPlaces, not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal _)]]
        simp [Real.sqrt_eq_rpow]
      rw [covolume_latE8, hcovI, mul_pow, show (Real.sqrt |(NumberField.discr F : ℝ)|) ^ 8 =
          |(NumberField.discr F : ℝ)| ^ 4 by
        rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (abs_nonneg _)]]
      push_cast; ring
    have hphase : (∏ i : Fin 8, (finiteAdeleAddChar F (-(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i * u i))) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, toE8 m⟫) := by
      have hsum_ad : ∑ i : Fin 8, -(algebraMap F 𝔸ᶠ[𝓞 F, F] (x₀ i * u i)) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] (-B_E8 x₀ m) := by
        rw [Finset.sum_neg_distrib, ← map_sum, ← map_neg]
        congr 1; simp only [u, B_E8_dot_mulVec, dotProduct]
      rw [← circle_coe_prod, ← AddChar.map_sum_eq_prod, hsum_ad, finiteAdeleAddChar_algebraMap,
        TauCeti.numberFieldTraceChar_apply, Real.fourierChar_apply]
      congr 1
      have htr : (Algebra.trace ℚ F (-B_E8 x₀ m) : ℝ) = -⟪toE8 x₀, toE8 m⟫ := by
        rw [map_neg, Rat.cast_neg, neg_inj, inner_toE8]
      have htrC := congrArg Complex.ofReal htr
      simp only [Complex.ofReal_ratCast, Complex.ofReal_neg] at htrC
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ratCast]
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * htrC
    rw [← mul_assoc, mul_comm _ (∏ i : Fin 8, _), mul_assoc, hcov, hphase]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    push Not at hu
    obtain ⟨i₀, hi₀⟩ := hu
    rw [mul_eq_zero]
    right
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi₀, mul_zero]

theorem slash_4_thetaAdelic_swap_box [NumberField.IsTotallyReal F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : Fin 8 → F) :
    slash 4 (swapSL_F (F := F) : GL (Fin 2) F) (thetaAdelic (boxIndicator I x₀)) =
      thetaAdelic (weilFinite (slSwap (F := F)) (boxIndicator I x₀)) := by
  ext z
  dsimp only [slash]
  have hauto : automorphyFactor 4 (swapSL_F (F := F) : GL (Fin 2) F) z =
      ∏ w : InfinitePlace F, (z w : ℂ) ^ (-4 : ℤ) := by
    have hdet1 : (swapSL_F (F := F) : GL (Fin 2) F).det = 1 := by
      ext; change (swapSL_F (F := F)).1.det = 1; simp [swapSL_F]
    have hd : ∀ w : InfinitePlace F,
        UpperHalfPlane.denom (toGLReal w (swapSL_F (F := F))) (z w) = (z w : ℂ) := fun w ↦ by
      have h10 : (toGLReal w (swapSL_F (F := F))).1 1 0 = 1 := by
        change realEmb w (swapSL_F.1 1 0) = 1; simp [swapSL_F]
      have h11 : (toGLReal w (swapSL_F (F := F))).1 1 1 = 0 := by
        change realEmb w (swapSL_F.1 1 1) = 0; simp [swapSL_F]
      rw [UpperHalfPlane.denom]
      change ↑((toGLReal w (swapSL_F (F := F))).1 1 0) * (z w : ℂ) +
        ↑((toGLReal w (swapSL_F (F := F))).1 1 1) = (z w : ℂ)
      rw [h10, h11]; simp
    simp only [automorphyFactor, detNormFactor, hdet1, Units.val_one, map_one, Rat.cast_one,
      abs_one, Real.one_rpow, Complex.ofReal_one, one_mul, hd, zpow_neg]
  rw [hauto, thetaAdelic_box_eq]
  have hG : (∑' y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F),
        eF (Q_E8 (x₀ + fun i ↦ (y i : F))) ((swapSL_F (F := F) : GL (Fin 2) F) • z)) =
      ∑' ℓ : latE8 I, thetaGaussian ((swapSL_F (F := F) : GL (Fin 2) F) • z) (toE8 x₀ + ℓ.1) := by
    rw [← (equivLatE8 I).tsum_eq]
    refine tsum_congr fun y ↦ ?_
    rw [← thetaGaussian_toE8, toE8_add]; rfl
  rw [hG, SchwartzMap.tsum_eq_tsum_dual_fourier
    (thetaGaussian ((swapSL_F (F := F) : GL (Fin 2) F) • z)) (latE8 I) (toE8 x₀)]
  have heven_neg :
      (∑' m : ZLattice.dual (latE8 I),
          𝓕 (thetaGaussian ((swapSL_F (F := F) : GL (Fin 2) F) • z) : E8Real F → ℂ) (m : E8Real F) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪toE8 x₀, (m : E8Real F)⟫)) =
        ∑' m : ZLattice.dual (latE8 I),
          Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, (m : E8Real F)⟫) *
            𝓕 (thetaGaussian ((swapSL_F (F := F) : GL (Fin 2) F) • z) : E8Real F → ℂ) (m : E8Real F) := by
    rw [← (Equiv.neg (ZLattice.dual (latE8 I))).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hfour_neg :
        𝓕 (thetaGaussian ((swapSL_F (F := F) : GL (Fin 2) F) • z) : E8Real F → ℂ) (-(m : E8Real F)) =
          𝓕 (thetaGaussian ((swapSL_F (F := F) : GL (Fin 2) F) • z) : E8Real F → ℂ) (m : E8Real F) := by
      simp only [Real.fourier_eq]
      rw [← MeasureTheory.integral_neg_eq_self]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        simp [thetaGaussian_even, inner_neg_left, inner_neg_right])
    simp only [Equiv.neg_apply, Submodule.coe_neg, inner_neg_right, Complex.ofReal_neg,
      hfour_neg]
    rw [mul_comm]; congr 2; ring
  rw [heven_neg]
  simp_rw [fourier_thetaGaussian_swap]
  have hprod_cancel :
      (∏ w : InfinitePlace F, (z w : ℂ) ^ (-4 : ℤ)) *
        (∏ w : InfinitePlace F, (z w : ℂ) ^ (4 : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ ↦ by
      rw [← zpow_add₀ (UpperHalfPlane.ne_zero (z w))]; norm_num
  have hswap :
      (∑' m : ZLattice.dual (latE8 I),
        Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, (m : E8Real F)⟫) *
          ((∏ w : InfinitePlace F, (z w : ℂ) ^ (4 : ℤ)) * thetaGaussian z m.1)) =
      (∏ w : InfinitePlace F, (z w : ℂ) ^ (4 : ℤ)) *
        ∑' m : ZLattice.dual (latE8 I),
          Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, (m : E8Real F)⟫) * thetaGaussian z m.1 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ (mul_left_comm _ _ _).symm
  have h_rearr : ∀ a b c d : ℂ, a * (b * (c * d)) = b * ((a * c) * d) := fun _ _ _ _ ↦ by ring
  rw [hswap, h_rearr, hprod_cancel, one_mul, ← tsum_mul_left]
  have hrearr_tsum :
      (∑' m : ZLattice.dual (latE8 I),
          (ZLattice.covolume (latE8 I) : ℂ)⁻¹ *
            (Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, (m : E8Real F)⟫) * thetaGaussian z m.1)) =
        ∑' m : ZLattice.dual (latE8 I),
          (ZLattice.covolume (latE8 I) : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, (m : E8Real F)⟫) * thetaGaussian z m.1 :=
    tsum_congr fun _ ↦ (mul_assoc _ _ _).symm
  rw [hrearr_tsum]
  symm
  dsimp only [thetaAdelic]
  simp_rw [weilFinite_slSwap_box]
  let P (m : Fin 8 → F) : Prop :=
    ∀ i, (G_E8.map (Int.castRingHom F) *ᵥ m) i ∈
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  let S : Set (Fin 8 → F) := {m | P m}
  have htsum_sub :
      (∑' m : Fin 8 → F, eF (Q_E8 m) z *
          if P m then
            ((ZLattice.covolume (latE8 I) : ℂ)⁻¹) *
              Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, toE8 m⟫)
          else 0) =
        ∑' m : S,
          ((ZLattice.covolume (latE8 I) : ℂ)⁻¹) *
            Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, toE8 m.1⟫) * eF (Q_E8 m.1) z := by
    symm
    rw [tsum_subtype S (fun m ↦
      ((ZLattice.covolume (latE8 I) MeasureTheory.volume : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * ⟪toE8 x₀, toE8 m⟫) * eF (Q_E8 m) z)]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : P m
    · rw [Set.indicator_of_mem (show m ∈ S from hm),
        ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      rw [mul_comm (eF (Q_E8 m) z)]
    · simp [Set.indicator_of_notMem (show m ∉ S from hm),
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  rw [htsum_sub]
  have hmem_dual (m : S) : toE8 m.1 ∈ ZLattice.dual (latE8 I) :=
    (mem_dual_latE8_iff I _).mpr ⟨_, m.2, by
      congr 1
      rw [Matrix.mulVec_mulVec,
        show ((G_E8_GL⁻¹).map (Int.castRingHom F) : Matrix (Fin 8) (Fin 8) F) =
          G_E8_GL.inv.map (Int.castRingHom F) from rfl,
        ← Matrix.map_mul, ← G_E8_GL_val, G_E8_GL.inv_val,
        Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _), Matrix.one_mulVec]⟩
  let eqvDual : S ≃ ZLattice.dual (latE8 I) :=
    { toFun := fun m ↦ ⟨toE8 m.1, hmem_dual m⟩
      invFun := fun y ↦
        let u := Classical.choose ((mem_dual_latE8_iff I y.1).mp y.2)
        ⟨(G_E8_GL⁻¹).map (Int.castRingHom F) *ᵥ u, by
          intro i
          have hspec := Classical.choose_spec ((mem_dual_latE8_iff I y.1).mp y.2)
          rw [Matrix.mulVec_mulVec,
            show ((G_E8_GL⁻¹).map (Int.castRingHom F) : Matrix (Fin 8) (Fin 8) F) =
              G_E8_GL.inv.map (Int.castRingHom F) from rfl,
            ← Matrix.map_mul, ← G_E8_GL_val, G_E8_GL.val_inv,
            Matrix.map_one (Int.castRingHom F) (map_zero _) (map_one _), Matrix.one_mulVec]
          exact hspec.1 i⟩
      left_inv := fun m ↦ Subtype.ext <| toE8_injective <|
        (Classical.choose_spec ((mem_dual_latE8_iff I (toE8 m.1)).mp (hmem_dual m))).2
      right_inv := fun y ↦ Subtype.ext <|
        (Classical.choose_spec ((mem_dual_latE8_iff I y.1).mp y.2)).2 }
  rw [← eqvDual.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  dsimp only [eqvDual, Equiv.coe_fn_mk]
  rw [thetaGaussian_toE8]

end FiniteFourierAndPoisson

end Lib.HilbertModularForms.Silliman.Theta
