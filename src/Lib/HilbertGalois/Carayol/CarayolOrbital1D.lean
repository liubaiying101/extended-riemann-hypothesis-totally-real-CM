module

public import Lib.HilbertGalois.Carayol.CarayolHyperbolic1D
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Lib.HilbertGalois.Carayol.CarayolOrbitalAux
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.Speed

/-!
# 1D Elliptic Orbital Integral and Unified 1D Trace-Formula Ingredients

`public import`s `CarayolHyperbolic1D` (which provides `no_noncentral_parabolic_of_indefinite`,
`orbitalIntegrand`, `orbitalIntegrand_conj`, and `hyperbolic_orbital_integral_eq_zero`) and
proves the 1D elliptic orbital integral evaluation for `k ≥ 3`:
for elliptic `γ ∈ GL₂⁺(ℝ)` with unique fixed point `z₀ = UpperHalfPlane.fixedPt γ hell` and
multiplier `ζ = (c z₀ + d) / (c z̄₀ + d)` (`‖ζ‖ = 1`, `ζ ≠ 1`),
`∫ z : ℍ, orbitalIntegrand k γ z = (√(det γ))^k * (c z₀ + d)^{-k} / (1 - ζ⁻¹)`
(plus the `starRingEnd ℂ` conjugate corollary).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane
open scoped ComplexConjugate MatrixGroups UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section EllipticOrbital

/-- Multiplier `ζ = (c z₀ + d) / (c z̄₀ + d)` for an elliptic matrix `γ` fixing `z₀ ∈ ℍ`. -/
def ellipticMultiplier (γ : GL (Fin 2) ℝ) (z₀ : UpperHalfPlane) : ℂ :=
  UpperHalfPlane.denom γ z₀ / starRingEnd ℂ (UpperHalfPlane.denom γ z₀)

lemma norm_ellipticMultiplier (γ : GL (Fin 2) ℝ) (z₀ : UpperHalfPlane) :
    ‖ellipticMultiplier γ z₀‖ = 1 := by
  have hd : UpperHalfPlane.denom γ z₀ ≠ 0 := UpperHalfPlane.denom_ne_zero γ z₀
  rw [ellipticMultiplier, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hd)]

lemma ellipticMultiplier_ne_one {γ : GL (Fin 2) ℝ} (hell : γ.IsElliptic)
    (z₀ : UpperHalfPlane) : ellipticMultiplier γ z₀ ≠ 1 := by
  intro h
  have hd : starRingEnd ℂ (UpperHalfPlane.denom γ z₀) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (UpperHalfPlane.denom_ne_zero γ z₀)
  have heq : UpperHalfPlane.denom γ z₀ = starRingEnd ℂ (UpperHalfPlane.denom γ z₀) :=
    div_eq_one_iff_eq hd |>.mp h
  have him := congrArg Complex.im heq
  simp only [UpperHalfPlane.denom, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im, UpperHalfPlane.coe_im] at him
  have hc0 : γ 1 0 = 0 := by
    by_contra hc
    exact (mul_ne_zero hc z₀.im_ne_zero) (by linarith)
  exact hell.c_ne_zero hc0

private lemma smul_cayleyToUHPMk_fixedPt {γ : GL (Fin 2) ℝ} (hγ : 0 < γ.det.val)
    (hell : γ.IsElliptic) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    let z₀ := UpperHalfPlane.fixedPt γ hell
    let ζ := ellipticMultiplier γ z₀
    have hmem : ζ⁻¹ * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_ellipticMultiplier, inv_one,
        one_mul]
      exact mem_ball_zero_iff.mp hu
    γ • cayleyToUHPMk z₀ u hu = cayleyToUHPMk z₀ (ζ⁻¹ * u) hmem ∧
      UpperHalfPlane.denom γ (cayleyToUHPMk z₀ u hu) =
        UpperHalfPlane.denom γ z₀ * (1 - ζ⁻¹ * u) / (1 - u) := by
  intro z₀ ζ hmem
  set ξ := UpperHalfPlane.denom γ z₀
  have hξ : ξ ≠ 0 := UpperHalfPlane.denom_ne_zero γ z₀
  have hfix : γ • z₀ = z₀ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hγ hell).mpr rfl
  have hnum0 : UpperHalfPlane.num γ z₀ = (z₀ : ℂ) * ξ := by
    have hc := congrArg UpperHalfPlane.coe hfix
    rw [UpperHalfPlane.coe_smul_of_det_pos hγ z₀] at hc
    exact (div_eq_iff hξ).mp hc
  have h1u : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball hu
  have h1v : 1 - ζ⁻¹ * u ≠ 0 := one_sub_ne_zero_of_mem_ball hmem
  have hnum_u : UpperHalfPlane.num γ (cayleyToUHP z₀ u) =
      ((z₀ : ℂ) * ξ - starRingEnd ℂ (z₀ : ℂ) * starRingEnd ℂ ξ * u) / (1 - u) := by
    have hnum_c : UpperHalfPlane.num γ (starRingEnd ℂ (z₀ : ℂ)) =
        starRingEnd ℂ (z₀ : ℂ) * starRingEnd ℂ ξ := by
      have := congrArg (starRingEnd ℂ) hnum0
      simpa [UpperHalfPlane.num, UpperHalfPlane.denom] using this
    rw [cayleyToUHP, UpperHalfPlane.num]
    calc (γ 0 0 : ℂ) * (((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * u) / (1 - u)) + γ 0 1
        = ((UpperHalfPlane.num γ z₀) - UpperHalfPlane.num γ (starRingEnd ℂ (z₀ : ℂ)) * u) /
            (1 - u) := by
            simp only [UpperHalfPlane.num]; field_simp [h1u]; ring
      _ = ((z₀ : ℂ) * ξ - starRingEnd ℂ (z₀ : ℂ) * starRingEnd ℂ ξ * u) / (1 - u) := by
            rw [hnum0, hnum_c]
  have hζ_inv : ζ⁻¹ = starRingEnd ℂ ξ / ξ := by
    dsimp only [ζ, ellipticMultiplier, ξ]; rw [inv_div]
  have hden_u : UpperHalfPlane.denom γ (cayleyToUHP z₀ u) = ξ * (1 - ζ⁻¹ * u) / (1 - u) := by
    have hden_c : UpperHalfPlane.denom γ (starRingEnd ℂ (z₀ : ℂ)) = starRingEnd ℂ ξ := by
      simp [ξ, UpperHalfPlane.denom]
    rw [cayleyToUHP, UpperHalfPlane.denom]
    calc (γ 1 0 : ℂ) * (((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * u) / (1 - u)) + γ 1 1
        = (ξ - starRingEnd ℂ ξ * u) / (1 - u) := by
            rw [← hden_c]; simp only [ξ, UpperHalfPlane.denom]; field_simp [h1u]; ring
      _ = ξ * (1 - ζ⁻¹ * u) / (1 - u) := by rw [hζ_inv]; field_simp [h1u, hξ]
  refine ⟨UpperHalfPlane.ext ?_, ?_⟩
  · rw [UpperHalfPlane.coe_smul_of_det_pos hγ, coe_cayleyToUHPMk, coe_cayleyToUHPMk, hnum_u, hden_u,
      cayleyToUHP, hζ_inv]
    field_simp [h1u, h1v, hξ]
  · simpa [coe_cayleyToUHPMk] using hden_u

private lemma orbitalIntegrand_elliptic_cayley {k : ℕ} (hk : 3 ≤ k) {γ : GL (Fin 2) ℝ}
    (hγ : 0 < γ.det.val) (hell : γ.IsElliptic) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    let z₀ := UpperHalfPlane.fixedPt γ hell
    let ζ := ellipticMultiplier γ z₀
    (4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) • orbitalIntegrand k γ (cayleyToUHPMk z₀ u hu) =
      ((((k : ℂ) - 1) / (Real.pi : ℂ)) * ((Real.sqrt γ.det.val : ℂ) ^ k) *
          (UpperHalfPlane.denom γ z₀) ^ (-(k : ℤ))) *
        (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) / (1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ)) ^ k) := by
  intro z₀ ζ
  set ξ := UpperHalfPlane.denom γ z₀
  obtain ⟨hsmul, hden⟩ := smul_cayleyToUHPMk_fixedPt hγ hell hu
  have hmem : ζ⁻¹ * u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, norm_ellipticMultiplier, inv_one,
      one_mul]
    exact mem_ball_zero_iff.mp hu
  have hdiff : ((cayleyToUHPMk z₀ (ζ⁻¹ * u) hmem : UpperHalfPlane) : ℂ) -
        starRingEnd ℂ ((cayleyToUHPMk z₀ u hu : UpperHalfPlane) : ℂ) =
      (2 * Complex.I * (z₀.im : ℂ) * (1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ))) /
        ((1 - ζ⁻¹ * u) * (1 - starRingEnd ℂ u)) := by
    simp only [coe_cayleyToUHPMk, cayleyToUHP, map_div₀, map_sub, map_one, map_mul,
      Complex.conj_conj]
    have h1v : 1 - ζ⁻¹ * u ≠ 0 := one_sub_ne_zero_of_mem_ball hmem
    have h1u' : 1 - starRingEnd ℂ u ≠ 0 := by
      simpa only [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr
        (one_sub_ne_zero_of_mem_ball hu)
    have hsub : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) = 2 * Complex.I * (z₀.im : ℂ) := by
      apply Complex.ext <;> simp [UpperHalfPlane.coe_im]; ring
    have hnsq : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [div_sub_div _ _ h1v h1u']
    congr 1
    calc ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * (ζ⁻¹ * u)) * (1 - starRingEnd ℂ u) -
          (1 - ζ⁻¹ * u) * (starRingEnd ℂ (z₀ : ℂ) - (z₀ : ℂ) * starRingEnd ℂ u)
        = ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) * (1 - ζ⁻¹ * (u * starRingEnd ℂ u)) := by ring
      _ = 2 * Complex.I * (z₀.im : ℂ) * (1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ)) := by rw [hsub, hnsq]
  have h1u : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball hu
  have h1u' : 1 - starRingEnd ℂ u ≠ 0 := by
    simpa only [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr h1u
  have h1v : 1 - ζ⁻¹ * u ≠ 0 := one_sub_ne_zero_of_mem_ball hmem
  have h1r : 1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0; have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
    have h1 := mem_ball_zero_iff.mp hu
    rw [norm_mul, norm_inv, norm_ellipticMultiplier, inv_one, one_mul,
      Complex.norm_of_nonneg (sq_nonneg _), norm_one] at hnorm
    nlinarith [norm_nonneg u]
  have h1n : (1 - (‖u‖ : ℂ) ^ 2) ≠ 0 := by
    have : (1 - ‖u‖ ^ 2 : ℝ) ≠ 0 :=
      (sub_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])).ne'
    exact_mod_cast this
  have hnorm_eq : (‖1 - u‖ : ℂ) ^ 2 = (1 - u) * (1 - starRingEnd ℂ u) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp
  have hpow_n : (1 - (‖u‖ : ℂ) ^ 2) ^ k =
      (1 - (‖u‖ : ℂ) ^ 2) ^ (k - 2) * (1 - (‖u‖ : ℂ) ^ 2) ^ 2 := by
    rw [← pow_add, show k - 2 + 2 = k by omega]
  have him_val : (cayleyToUHPMk z₀ u hu).im = z₀.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 :=
    im_cayleyToUHP z₀ hu
  have hsmul' : γ • cayleyToUHPMk z₀ u hu = cayleyToUHPMk z₀ (ζ⁻¹ * u) hmem := hsmul
  have hden' : UpperHalfPlane.denom γ (cayleyToUHPMk z₀ u hu) = ξ * (1 - ζ⁻¹ * u) / (1 - u) :=
    hden
  rw [Complex.real_smul, orbitalIntegrand, hsmul', hden', carayolBergman1D, hdiff, him_val]
  push_cast; rw [hnorm_eq]
  simp only [zpow_neg, zpow_natCast, div_pow, mul_pow, inv_eq_one_div]
  rw [hpow_n]
  field_simp [h1u, h1u', h1v, h1r, h1n, UpperHalfPlane.denom_ne_zero γ z₀,
    Complex.ofReal_ne_zero.mpr z₀.im_pos.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hv1 : (1 - u * ζ⁻¹)⁻¹ ^ k * (1 - u * ζ⁻¹) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by rwa [mul_comm]), one_pow]
  linear_combination ((k : ℂ) - 1) * (Real.sqrt γ.det.val : ℂ) ^ k * ξ⁻¹ ^ k *
    (1 - ζ⁻¹ * (‖u‖ : ℂ) ^ 2)⁻¹ ^ k * hv1

private lemma exists_pos_le_norm_one_sub_mul_sq {a : ℂ} (ha1 : ‖a‖ = 1) (ha : a ≠ 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Metric.ball (0 : ℂ) 1, m ≤ ‖1 - a * ((‖u‖ ^ 2 : ℝ) : ℂ)‖ := by
  have hcont : ContinuousOn (fun r : ℝ ↦ ‖1 - a * ((r ^ 2 : ℝ) : ℂ)‖) (Set.Icc 0 1) := by
    fun_prop
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
  have hpos : 0 < ‖1 - a * ((r₀ ^ 2 : ℝ) : ℂ)‖ := by
    rw [norm_pos_iff]; intro h0
    have heq : a * ((r₀ ^ 2 : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg (‖·‖) heq
    rw [norm_mul, ha1, one_mul, Complex.norm_of_nonneg (sq_nonneg _), norm_one] at hnorm
    have hr1 : r₀ = 1 := by nlinarith [hr₀.1, hr₀.2]
    rw [hr1, one_pow, Complex.ofReal_one, mul_one] at heq
    exact ha heq
  refine ⟨‖1 - a * ((r₀ ^ 2 : ℝ) : ℂ)‖, hpos, fun u hu ↦ ?_⟩
  exact hmin ⟨norm_nonneg u, (mem_ball_zero_iff.mp hu).le⟩

/-- **1D Elliptic Orbital Integral** (`k ≥ 3`): for elliptic `γ ∈ GL₂⁺(ℝ)` with fixed point
`z₀ = UpperHalfPlane.fixedPt γ hell` and multiplier `ζ = (c z₀ + d) / (c z̄₀ + d)`,
`∫ z : ℍ, orbitalIntegrand k γ z = (√(det γ))^k * (c z₀ + d)^{-k} / (1 - ζ⁻¹)`. -/
theorem elliptic_orbital_integral_eq {k : ℕ} (hk : 3 ≤ k) {γ : GL (Fin 2) ℝ}
    (hγ : 0 < γ.det.val) (hell : γ.IsElliptic) :
    let z₀ := UpperHalfPlane.fixedPt γ hell
    let ζ := ellipticMultiplier γ z₀
    Integrable (orbitalIntegrand k γ) ∧
      ∫ z : UpperHalfPlane, orbitalIntegrand k γ z =
        ((Real.sqrt γ.det.val : ℂ) ^ k) * (UpperHalfPlane.denom γ z₀) ^ (-(k : ℤ)) /
          (1 - ζ⁻¹) := by
  intro z₀ ζ
  let C₀ : ℂ := ((k : ℂ) - 1) / (Real.pi : ℂ) * ((Real.sqrt γ.det.val : ℂ) ^ k) *
    (UpperHalfPlane.denom γ z₀) ^ (-(k : ℤ))
  have hζ_norm : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, norm_ellipticMultiplier, inv_one]
  have hζ_ne : ζ⁻¹ ≠ 1 := by
    intro h; exact ellipticMultiplier_ne_one hell z₀ (by simpa using congrArg (·⁻¹) h)
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_pos_le_norm_one_sub_mul_sq hζ_norm hζ_ne
  have hint_ball : IntegrableOn (fun u : ℂ ↦
      ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) / (1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ)) ^ k)
      (Metric.ball (0 : ℂ) 1) := by
    have hmeas : AEStronglyMeasurable (fun u : ℂ ↦
        ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) / (1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ)) ^ k)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        measurableSet_ball
      intro u hu; exact pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hm_pos (hm_bd u hu)))
    refine (integrableOn_const (hs := measure_ball_lt_top.ne) :
      IntegrableOn (fun _ : ℂ ↦ (1 / m ^ k : ℝ)) (Metric.ball (0 : ℂ) 1)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [norm_div, norm_pow, Complex.norm_real, norm_pow]
    have h1n : ‖1 - ‖u‖ ^ 2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]))]
      linarith [sq_nonneg ‖u‖]
    exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) h1n) (pow_pos hm_pos k)
      (pow_le_pow_left₀ hm_pos.le (hm_bd u hu) k)
  have hint : Integrable (orbitalIntegrand k γ) := by
    rw [integrable_uhp_iff_ball_cayley z₀]
    refine (hint_ball.const_mul C₀).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    simp only [ofComplex_cayleyToUHP z₀ hu]
    exact (orbitalIntegrand_elliptic_cayley hk hγ hell hu).symm
  refine ⟨hint, ?_⟩
  rw [integral_uhp_eq_ball_cayley z₀]
  have hrew : ∫ u in Metric.ball (0 : ℂ) 1,
        (4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) • orbitalIntegrand k γ (UpperHalfPlane.ofComplex (cayleyToUHP z₀ u)) =
      C₀ * ∫ u in Metric.ball (0 : ℂ) 1,
        ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) / (1 - ζ⁻¹ * ((‖u‖ ^ 2 : ℝ) : ℂ)) ^ k := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    simp only [ofComplex_cayleyToUHP z₀ hu]
    exact orbitalIntegrand_elliptic_cayley hk hγ hell hu
  rw [hrew, integral_ball_eq_polar]
  have hint_p : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 •
      (((1 - ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) /
        (1 - ζ⁻¹ * ((‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ)) ^ k))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 •
        (((1 - ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) /
          (1 - ζ⁻¹ * ((‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ)) ^ k))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hp_cont : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        simp_rw [Complex.polarCoord_symm_apply]; fun_prop
      refine continuous_fst.continuousOn.smul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      intro p hp
      have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos hp.1.1] using hp.1.2
      exact pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hm_pos (hm_bd _ hmem)))
    have hvol : (volume : Measure (ℝ × ℝ)) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne
    refine (integrableOn_const (hs := hvol) :
      IntegrableOn (fun _ : ℝ × ℝ ↦ (1 / m ^ k : ℝ))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)).mono'
      (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨r, θ⟩ hp
    have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos hp.1.1] using hp.1.2
    have hnorm_u : ‖Complex.polarCoord.symm (r, θ)‖ = r := by simp [abs_of_pos hp.1.1]
    rw [norm_smul, Real.norm_of_nonneg hp.1.1.le, norm_div, norm_pow, Complex.norm_real, norm_pow,
      hnorm_u]
    have h1n : ‖1 - r ^ 2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (by nlinarith [hp.1.1, hp.1.2]))]; nlinarith [hp.1.1]
    have hnum : r * ‖1 - r ^ 2‖ ^ (k - 2) ≤ 1 := by
      simpa using mul_le_mul hp.1.2.le (pow_le_one₀ (norm_nonneg _) h1n) (by positivity) zero_le_one
    rw [← mul_div_assoc]
    exact div_le_div₀ zero_le_one hnum (pow_pos hm_pos k)
      (pow_le_pow_left₀ hm_pos.le (hnorm_u ▸ hm_bd _ hmem) k)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r •
          (((1 - ‖Complex.polarCoord.symm (r, θ)‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) /
            (1 - ζ⁻¹ * ((‖Complex.polarCoord.symm (r, θ)‖ ^ 2 : ℝ) : ℂ)) ^ k) =
        (2 * Real.pi : ℂ) * ((r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (k - 2) /
          (1 - ζ⁻¹ * ((r ^ 2 : ℝ) : ℂ)) ^ k) := by
    have hcongr (θ : ℝ) : r • (((1 - ‖Complex.polarCoord.symm (r, θ)‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) /
          (1 - ζ⁻¹ * ((‖Complex.polarCoord.symm (r, θ)‖ ^ 2 : ℝ) : ℂ)) ^ k) =
        (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (k - 2) / (1 - ζ⁻¹ * ((r ^ 2 : ℝ) : ℂ)) ^ k := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1, Complex.real_smul]; ring
    simp_rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_elliptic_radial hk hζ_norm hζ_ne]
  have hk1 : (k : ℂ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1ζ : 1 - ζ⁻¹ ≠ 0 := sub_ne_zero.mpr hζ_ne.symm
  dsimp only [C₀]; field_simp [hk1, h1ζ, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Conjugate corollary for `carayolBergman1D k z (γ • z) * (√(det γ))^k * conj(j(γ, z))^{-k}`. -/
theorem elliptic_orbital_integral_conj_eq {k : ℕ} (hk : 3 ≤ k) {γ : GL (Fin 2) ℝ}
    (hγ : 0 < γ.det.val) (hell : γ.IsElliptic) :
    let z₀ := UpperHalfPlane.fixedPt γ hell
    let ζ := ellipticMultiplier γ z₀
    ∫ z : UpperHalfPlane, carayolBergman1D k z (γ • z) * ((Real.sqrt γ.det.val : ℂ) ^ k) *
        (starRingEnd ℂ (UpperHalfPlane.denom γ z)) ^ (-(k : ℤ)) * (z.im : ℂ) ^ k =
      ((Real.sqrt γ.det.val : ℂ) ^ k) *
        (starRingEnd ℂ (UpperHalfPlane.denom γ z₀)) ^ (-(k : ℤ)) / (1 - ζ) := by
  intro z₀ ζ
  simp_rw [← conj_orbitalIntegrand k γ]
  rw [integral_conj, (elliptic_orbital_integral_eq hk hγ hell).2]
  simp only [map_div₀, map_mul, map_sub, map_one, map_pow, map_zpow₀, Complex.conj_ofReal]
  have hζ : starRingEnd ℂ ζ⁻¹ = ζ := by simp [ζ, ellipticMultiplier, map_div₀]
  rw [hζ]

end EllipticOrbital

end Lib.HilbertGalois.Carayol
