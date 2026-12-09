module

public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherTorus
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ModularForms.Hilbert.Koecher

/-!
# Fourier Support and Automatic Boundedness for `[F : ℚ] ≥ 2`

Proves the unit-orbit Koecher support theorem without assuming `=O[atImInfty] 1`, establishes the
convergent Fourier expansion from positive-cone support, and deduces `φ =O[atImInfty] 1`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Module NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem card_infinitePlace_gt_one (hF : 2 ≤ Module.finrank ℚ F) :
    1 < Fintype.card (InfinitePlace F) := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank]
  omega

/-- Koecher support theorem without `=O[atImInfty] 1`: for `2 ≤ [F : ℚ]`, a holomorphic
`I`-periodic function invariant under `z ↦ u² • z` for a finite-index subgroup `U ≤ (𝓞 F)ˣ` has
Fourier coefficients supported on `{0} ∪ {b ≫ 0}`. -/
theorem fourierCoeff_support_totallyPositive_of_unitInv (hF : 2 ≤ Module.finrank ℚ F)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} (hU : U.index ≠ 0)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hunit : ∀ u ∈ U, ∀ z,
      φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) = φ z)
    {b : F} (hb : fourierCoeff I φ b ≠ 0) :
    b = 0 ∨ NumberField.IsTotallyPositive b := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hb0, hbpos⟩
  let y : InfinitePlace F → ℝ := fun _ ↦ 1
  have hy : ∀ w, 0 < y w := fun _ ↦ zero_lt_one
  have hcomp : IsCompact (unitCube I) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨t₁, _, ht₁⟩ := hcomp.exists_isMaxOn ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    (continuous_comp_realLinCombAt hhol y hy).norm.continuousOn
  let C : ℝ := ‖φ (realLinCombAt I y hy t₁)‖
  have hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y hy t)‖ ≤ C := fun t ht ↦ ht₁ ht
  have hCpos : 0 < C + 1 := by positivity
  have hnorm_pos : 0 < ‖fourierCoeff I φ b‖ := norm_pos_iff.mpr hb
  let B : ℝ := Real.log (‖fourierCoeff I φ b‖ / (2 * (C + 1))) / (2 * Real.pi)
  obtain ⟨u, huU, huB⟩ := TauCeti.HilbertCusp.exists_mem_sum_lt_of_not_isTotallyPositive
    hU (card_infinitePlace_gt_one hF) hb0 hbpos hy B
  let u2 : (𝓞 F)ˣ := u ^ 2
  have hu2_pos : u2 ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
    rw [NumberField.mem_totallyPositiveIntegerUnits]
    exact NumberField.isTotallyPositive_iff.mpr fun v hv ↦ by
      change 0 < InfinitePlace.embedding_of_isReal hv (((u : 𝓞 F) : F) ^ 2)
      rw [map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hv)).mpr
        ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))
  have hfc_eq : fourierCoeff I φ (((u2 : 𝓞 F) : F) * b) = fourierCoeff I φ b :=
    fourierCoeff_unit_mul hhol hper hu2_pos (hunit u huU) b
  have hbound := norm_fourierCoeff_le_exp hhol hper y hy hC (((u2 : 𝓞 F) : F) * b)
  rw [hfc_eq] at hbound
  have hsum_eq : ∑ w : InfinitePlace F, realEmb w (((u2 : 𝓞 F) : F) * b) * y w < B := by
    have hmap : ∀ w : InfinitePlace F,
        realEmb w (((u2 : 𝓞 F) : F) * b) =
          InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
            (((u : 𝓞 F) : F) ^ 2 * b) := fun w ↦ by
      simp [u2, realEmb, Units.val_pow_eq_pow_val]
    simpa [hmap] using huB
  have hexp_lt : C * Real.exp (2 * Real.pi * ∑ w, realEmb w (((u2 : 𝓞 F) : F) * b) * y w) <
      ‖fourierCoeff I φ b‖ := by
    have hlt1 : Real.exp (2 * Real.pi * ∑ w, realEmb w (((u2 : 𝓞 F) : F) * b) * y w) <
        Real.exp (2 * Real.pi * B) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hsum_eq (by positivity))
    have h2B : Real.exp (2 * Real.pi * B) = ‖fourierCoeff I φ b‖ / (2 * (C + 1)) := by
      dsimp only [B]
      rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]
    rw [h2B] at hlt1
    have hleC : C * Real.exp (2 * Real.pi * ∑ w, realEmb w (((u2 : 𝓞 F) : F) * b) * y w) ≤
        (C + 1) * Real.exp (2 * Real.pi * ∑ w, realEmb w (((u2 : 𝓞 F) : F) * b) * y w) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hlt2 : (C + 1) * Real.exp (2 * Real.pi * ∑ w, realEmb w (((u2 : 𝓞 F) : F) * b) * y w) <
        (C + 1) * (‖fourierCoeff I φ b‖ / (2 * (C + 1))) :=
      mul_lt_mul_of_pos_left hlt1 hCpos
    have hhalf : (C + 1) * (‖fourierCoeff I φ b‖ / (2 * (C + 1))) = ‖fourierCoeff I φ b‖ / 2 := by
      field_simp [hCpos.ne']
    linarith
  exact (hbound.trans_lt hexp_lt).false

private theorem realLinCombAt_eq_self (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (z : HilbertHalfSpace F) :
    realLinCombAt I (fun w ↦ (z w).im) (fun w ↦ (z w).im_pos)
      ((basisEmbRealEquiv I).symm fun w ↦ (z w).re) = z := by
  ext w; simp only [realLinCombAt_coe]
  have hre := congr_fun ((basisEmbRealEquiv I).apply_symm_apply fun w ↦ (z w).re) w
  simp only [basisEmbRealEquiv_apply] at hre; rw [hre]; exact Complex.re_add_im (z w)

private theorem norm_fourierCoeff_mul_eF_le_of_support {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hsupp : ∀ b : F, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b)
    {y₀ : InfinitePlace F → ℝ} (hy₀ : ∀ w, 0 < y₀ w) {C K δ : ℝ} (hC0 : 0 ≤ C) (hK : 0 < K)
    (hδ : 0 < δ) (hC : ∀ t ∈ unitCube I, ‖φ (realLinCombAt I y₀ hy₀ t)‖ ≤ C)
    (hKb : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) →
      ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w, realEmb w b.1)
    {z : HilbertHalfSpace F} (hz : ∀ w, y₀ w + δ ≤ (z w).im)
    (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤
      C * Real.exp (-(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
  by_cases h0 : fourierCoeff I φ b.1 = 0
  · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hC0 (Real.exp_pos _).le
  have hbpos := hsupp b.1 h0
  have hnn (w) : 0 ≤ realEmb w b.1 :=
    hbpos.elim (fun h ↦ by simp [h])
      fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  rw [norm_mul, show ‖eF b.1 z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im) from by
    rw [← realLinCombAt_eq_self I z, norm_eF_realLinCombAt]; simp [realLinCombAt_im]]
  refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y₀ hy₀ hC b.1)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
  have h1 : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hz w]) (hnn w)
  have hck : 2 * Real.pi * δ / K * K = 2 * Real.pi * δ := div_mul_cancel₀ _ hK.ne'
  calc 2 * Real.pi * ∑ w, realEmb w b.1 * y₀ w + -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im
      = -2 * Real.pi * ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by
          simp only [mul_sub, Finset.sum_sub_distrib]; ring
    _ ≤ -(2 * Real.pi * (δ * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
    _ = -(2 * Real.pi * δ / K * (K * ∑ w, realEmb w b.1)) := by
          rw [← mul_assoc (2 * Real.pi * δ / K), hck]; ring
    _ ≤ -(2 * Real.pi * δ / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by
          rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))

/-- Convergent Fourier series for any holomorphic `I`-periodic function whose Fourier support lies
in `{0} ∪ {b ≫ 0}` (without assuming `=O[atImInfty] 1`). -/
theorem hasSum_fourier_of_support {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hsupp : ∀ b : F, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b)
    (z : HilbertHalfSpace F) :
    HasSum
      (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        fourierCoeff I φ b.1 * eF b.1 z)
      (φ z) := by
  classical
  let y : InfinitePlace F → ℝ := fun w ↦ (z w).im
  have hy : ∀ w, 0 < y w := fun w ↦ (z w).im_pos
  let t₀ := (basisEmbRealEquiv I).symm fun w ↦ (z w).re
  have hz : realLinCombAt I y hy t₀ = z := realLinCombAt_eq_self I z
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let μ : Measure (ι → UnitAddCircle) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let g : (ι → ℝ) → ℂ := fun t ↦ φ (realLinCombAt I y hy t)
  have hg_per (n : ι → ℤ) (t : ι → ℝ) : g (t + fun j ↦ (n j : ℝ)) = g t := by
    dsimp [g]; rw [realLinCombAt_add_int]
    exact hper _ ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (n j) (Submodule.subset_span ⟨j, rfl⟩))) _
  let G : C(ι → UnitAddCircle, ℂ) :=
    ⟨periodicLift g, continuous_periodicLift (continuous_comp_realLinCombAt hhol y hy) hg_per⟩
  let χ (m : ι → ℤ) (x : ι → UnitAddCircle) : ℂ := ∏ j, fourier (m j) (x j)
  let c (m : ι → ℤ) : ℂ := ∫ x, χ (-m) x * G x ∂μ
  have hχ_norm (m x) : ‖χ m x‖ = 1 := by simp [χ, norm_prod]
  have hterm (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
      fourierCoeff I φ b.1 * eF b.1 z =
        c (dualEquiv I b) * χ (dualEquiv I b) (fun j ↦ (t₀ j : UnitAddCircle)) := by
    have hinv (m x) : (χ m x)⁻¹ = χ (-m) x := by
      simp only [χ, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦
        inv_eq_of_mul_eq_one_right (by rw [← fourier_add, Pi.neg_apply, add_neg_cancel, fourier_zero])
    have hcoeff : fourierCoeff I φ b.1 =
        (Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * y w) : ℂ) * c (dualEquiv I b) := by
      rw [fourierCoeff_eq_integral_shift hhol hper b.2 y hy]
      have hint (t : ι → ℝ) :
          φ (realLinCombAt I y hy t) * (eF b.1 (realLinCombAt I y hy t))⁻¹ =
            (Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * y w) : ℂ) *
              (χ (-dualEquiv I b) (fun j ↦ (t j : UnitAddCircle)) *
                G (fun j ↦ (t j : UnitAddCircle))) := by
        rw [eF_realLinCombAt_eq, mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg,
          show -(-2 * Real.pi * ∑ w, realEmb w b.1 * y w) =
            2 * Real.pi * ∑ w, realEmb w b.1 * y w by ring]
        change g t * (_ * (χ (dualEquiv I b) (fun j ↦ (t j : UnitAddCircle)))⁻¹) = _
        rw [hinv, show G (fun j ↦ (t j : UnitAddCircle)) = g t from periodicLift_coe hg_per t]
        ring
      simp_rw [hint, integral_const_mul, unitCube]
      rw [integral_piIcc_eq_torus ((by fun_prop :
        Continuous fun x ↦ χ (-dualEquiv I b) x * G x).measurable)]
    rw [hcoeff, ← hz, eF_realLinCombAt_eq, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add,
      show 2 * Real.pi * ∑ w, realEmb w b.1 * y w + -2 * Real.pi * ∑ w, realEmb w b.1 * y w = 0 by
        ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hc_sum : Summable (fun m : ι → ℤ ↦ ‖c m‖) := by
    let y' : InfinitePlace F → ℝ := fun w ↦ y w / 2
    have hy' (w) : 0 < y' w := half_pos (z w).im_pos
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y' hy').norm.continuousOn
    obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le_of_pos I
    have hδ : 0 < Finset.univ.inf' Finset.univ_nonempty y' :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy' w
    have hy_le : ∀ w, y' w + Finset.univ.inf' Finset.univ_nonempty y' ≤ (z w).im := fun w ↦ by
      have hw := Finset.inf'_le y' (Finset.mem_univ w)
      have hadd : y' w + y' w = (z w).im := add_halves _
      linarith
    have hb : Summable (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        ‖fourierCoeff I φ b.1 * eF b.1 z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun b ↦ norm_fourierCoeff_mul_eF_le_of_support hhol hper hsupp hy' (norm_nonneg _) hK hδ
          (fun _ ht ↦ ht₁ ht) hKb hy_le b)
        (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi_pos
          (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hδ) hK))).mul_left _)
    exact (dualEquiv I).summable_iff.mp (hb.congr fun b ↦ by
      change ‖fourierCoeff I φ b.1 * eF b.1 z‖ = ‖c (dualEquiv I b)‖
      rw [hterm b, norm_mul, hχ_norm, mul_one])
  let S : C(ι → UnitAddCircle, ℂ) :=
    ⟨fun x ↦ ∑' m, c m * χ m x,
     continuous_tsum (fun m ↦ by simp only [χ]; fun_prop) hc_sum
       fun m x ↦ by rw [norm_mul, hχ_norm, mul_one]⟩
  have hS (k : ι → ℤ) : ∫ x, χ k x * (G - S) x ∂μ = 0 := by
    have hint : ∫ x, χ k x * S x ∂μ = c (-k) := by
      have h1 (m : ι → ℤ) (x) : χ k x * (c m * χ m x) = c m * χ (m + k) x := by
        rw [mul_left_comm]; congr 1; simp only [χ, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [← fourier_add, add_comm, Pi.add_apply]
      have hterm_eq (m : ι → ℤ) :
          ∫ x, χ k x * (c m * χ m x) ∂μ = c m * if m + k = 0 then 1 else 0 := by
        simp_rw [h1, integral_const_mul]; dsimp only [χ]
        rw [integral_pi_haarAddCircle_prod_fourier_eq]
      calc ∫ x, χ k x * S x ∂μ
          = ∫ x, ∑' m, χ k x * (c m * χ m x) ∂μ :=
              integral_congr_ae (ae_of_all _ fun x ↦ by
                change χ k x * ∑' m, c m * χ m x = _; rw [← tsum_mul_left])
        _ = ∑' m, c m * if m + k = 0 then 1 else 0 := by
              rw [← integral_tsum_of_summable_integral_norm
                (fun m ↦ Continuous.integrable_of_hasCompactSupport (by simp only [χ]; fun_prop)
                  (HasCompactSupport.of_compactSpace _))
                (hc_sum.congr fun m ↦ by simp [hχ_norm])]
              simp_rw [hterm_eq]
        _ = c (-k) := by
              rw [tsum_eq_single (-k) fun m hm ↦ by simp [add_eq_zero_iff_eq_neg.not.mpr hm]]; simp
    rw [show (fun x ↦ χ k x * (G - S) x) = fun x ↦ χ k x * G x - χ k x * S x from
        funext fun x ↦ by simp [mul_sub],
      integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)), hint]
    simp [c]
  have hval : S (fun j ↦ (t₀ j : UnitAddCircle)) = φ z := by
    have h0 := congr_fun (congrArg DFunLike.coe
      (eq_zero_of_integral_prod_fourier_eq_zero_torus (G - S) hS)) (fun j ↦ (t₀ j : UnitAddCircle))
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_zero, Pi.zero_apply, sub_eq_zero] at h0
    rw [← h0, ← hz]; exact periodicLift_coe hg_per t₀
  have H : HasSum (fun m : ι → ℤ ↦ c m * χ m (fun j ↦ (t₀ j : UnitAddCircle))) (φ z) := by
    rw [← hval]
    exact (Summable.of_norm_bounded hc_sum fun m ↦ by rw [norm_mul, hχ_norm, mul_one]).hasSum
  simpa [Function.comp_def, hterm] using (dualEquiv I).hasSum_iff.mpr H

/-- Automatic boundedness at `∞` (Koecher's principle): for `2 ≤ [F : ℚ]`, every holomorphic
`I`-periodic function invariant under `z ↦ u² • z` (`u ∈ U` finite-index) is `=O[atImInfty] 1`. -/
theorem isBigO_atImInfty_of_unitInv (hF : 2 ≤ Module.finrank ℚ F)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} (hU : U.index ≠ 0)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hunit : ∀ u ∈ U, ∀ z,
      φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) = φ z) :
    φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  classical
  have hsupp : ∀ b : F, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b :=
    fun b hb ↦ fourierCoeff_support_totallyPositive_of_unitInv hF hU hhol hper hunit hb
  let y₀ : InfinitePlace F → ℝ := fun _ ↦ 1
  have hy₀ : ∀ w, 0 < y₀ w := fun _ ↦ zero_lt_one
  obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y₀ hy₀).norm.continuousOn
  let C : ℝ := ‖φ (realLinCombAt I y₀ hy₀ t₁)‖
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le_of_pos I
  let S₀ : ℝ := C * ∑' n : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ,
    Real.exp (-(2 * Real.pi * 1 / K) * ∑ j, |(n j : ℝ)|)
  rw [Asymptotics.isBigO_iff]
  refine ⟨S₀, ?_⟩
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici (2 : ℝ),
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop (2 : ℝ), fun z hz ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left] at hz
  have hsum := hasSum_fourier_of_support hhol hper hsupp z
  have hsum_bd : HasSum
      (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        C * Real.exp (-(2 * Real.pi * 1 / K) * ∑ j, |(dualEquiv I b j : ℝ)|))
      S₀ := by
    have ht := (dualEquiv I).tsum_eq
      (fun n ↦ Real.exp (-(2 * Real.pi * 1 / K) * ∑ j, |(n j : ℝ)|))
    dsimp only [S₀]; rw [← ht]
    exact ((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi_pos (by positivity))).hasSum.mul_left C
  have hbd : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤
        C * Real.exp (-(2 * Real.pi * 1 / K) * ∑ j, |(dualEquiv I b j : ℝ)|) := fun b ↦
    norm_fourierCoeff_mul_eF_le_of_support hhol hper hsupp hy₀ (norm_nonneg _) hK zero_lt_one
      (fun _ ht ↦ ht₁ ht) hKb
      (fun w ↦ by linarith [hz w, show y₀ w = 1 from rfl]) b
  simpa using hsum.norm_le_of_bounded hsum_bd hbd

end Lib.HilbertModularForms.Geometry.Engine
