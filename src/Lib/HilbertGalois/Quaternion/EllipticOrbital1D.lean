module

public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.HilbertGalois.Quaternion.BergmanBase
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.Speed
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# 1-dimensional archimedean elliptic Bergman orbital integral and `SU(2)` character matching

Round-2 skeleton split from `EllipticMatching.lean`:
* `rotGL2 θ = !![cos θ, -sin θ; sin θ, cos θ] ∈ SL₂(ℝ)` and `ellOrbital1D k θ`.
* `integrable_ellOrbital1D_integrand`, `ellOrbital1D_eq`,
  `ellOrbital1D_add_neg_eq_neg_symTrace` (matching `D_{k-1}` on `SL₂(ℝ)` with `-χ_{Sym^{k-2}}` on
  `SU(2)`), and `prod_ellOrbital1D_even_sign` (`(-1)^{#S} = +1` for even `S.card`).
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane
open scoped ComplexConjugate Matrix NNReal

namespace Lib.HilbertGalois

/-- Rotation matrix `R(θ) = !![cos θ, -sin θ; sin θ, cos θ] ∈ GL₂(ℝ)` with `det = 1`. -/
def rotGL2 (θ : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mk'' !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] <| by
    have h : !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ].det = 1 := by
      simp [Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
    simp [h]

/-- 1D archimedean elliptic Bergman orbital integral at `R(θ) ∈ SO(2)`. -/
def ellOrbital1D (k : ℕ) (θ : ℝ) : ℂ :=
  ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ z : UpperHalfPlane,
      bergmanFactor1D k z (rotGL2 θ • z) *
        conj ((UpperHalfPlane.denom (rotGL2 θ) z) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ)

private lemma one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hw, norm_one (α := ℂ)]

private def cayley (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

private lemma cayley_im {w : ℂ} (hw : ‖w‖ < 1) : (cayley w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have _ := one_sub_ne_zero hw
  rw [cayley, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.mul_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma cayley_bijOn : Set.BijOn cayley (Metric.ball (0 : ℂ) 1) (Set.range UpperHalfPlane.coe) := by
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ h ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hw
    have him : 0 < (cayley w).im := by
      rw [cayley_im hw]; exact div_pos (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero hw)))
    exact ⟨UpperHalfPlane.ofComplex (cayley w), congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him)⟩
  · rw [Metric.mem_ball, dist_zero_right] at hw₁ hw₂
    have h1 := one_sub_ne_zero hw₁; have h2 := one_sub_ne_zero hw₂; simp only [cayley] at h
    have h' : (1 + w₁) * (1 - w₂) = (1 + w₂) * (1 - w₁) := by field_simp [h1, h2, Complex.I_ne_zero] at h; linear_combination h
    linear_combination h' / 2
  · rcases hz with ⟨z, rfl⟩
    have hzI : (z : ℂ) + Complex.I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
    let w := ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr hzI),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
      linarith [z.im_pos]
    have h1w := one_sub_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    exact ⟨w, hw, by simp only [cayley, w]; field_simp [hzI, h1w, Complex.I_ne_zero]; ring⟩

private lemma hasFDerivWithinAt_cayley :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, HasFDerivWithinAt cayley
      ((ContinuousLinearMap.toSpanSingleton ℂ (2 * Complex.I / (1 - w) ^ 2)).restrictScalars ℝ)
      (Metric.ball (0 : ℂ) 1) w := fun w hw ↦ by
  have h1w := one_sub_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hnum : HasDerivAt (fun x : ℂ ↦ Complex.I * (1 + x)) Complex.I w := by
    simpa using ((hasDerivAt_id w).const_add 1).const_mul Complex.I
  have hden : HasDerivAt (fun x : ℂ ↦ (1 : ℂ) - x) (0 - 1) w := (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
  have hd : HasDerivAt cayley (2 * Complex.I / (1 - w) ^ 2) w := by
    convert hnum.div hden h1w using 1
    · ext x; simp [cayley]
    · field_simp [h1w]; ring
  exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

private lemma det_toSpanSingleton_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, Complex.sq_norm, Complex.normSq_apply]

private def integrandUHP (k : ℕ) (θ : ℝ) (z : UpperHalfPlane) : ℂ :=
  bergmanFactor1D k z (rotGL2 θ • z) * conj ((UpperHalfPlane.denom (rotGL2 θ) z) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ)

private def integrandC (k : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  (((Real.sin θ : ℂ) * (z * conj z + 1) + (Real.cos θ : ℂ) * (z - conj z)) / (2 * Complex.I)) ^ (-(k : ℤ)) * (z.im : ℂ) ^ (k - 2)

private lemma integrandUHP_eq {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) (z : UpperHalfPlane) :
    ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • integrandUHP k θ z = integrandC k θ (z : ℂ) := by
  have hg : 0 < ((rotGL2 θ).det : ℝ) := by simp [rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hdzc : conj (UpperHalfPlane.denom (rotGL2 θ) z) ≠ 0 := by simp [UpperHalfPlane.denom_ne_zero _ z]
  have hsmul : ((z : ℂ) - conj (((rotGL2 θ • z : UpperHalfPlane) : ℂ))) * conj (UpperHalfPlane.denom (rotGL2 θ) z) =
      (Real.sin θ : ℂ) * ((z : ℂ) * conj (z : ℂ) + 1) + (Real.cos θ : ℂ) * ((z : ℂ) - conj (z : ℂ)) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, map_div₀]; field_simp [hdzc]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, rotGL2, Matrix.GeneralLinearGroup.val_mk'',
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  have hpow : bergmanFactor1D k z (rotGL2 θ • z) * conj ((UpperHalfPlane.denom (rotGL2 θ) z) ^ (-(k : ℤ))) =
      (((Real.sin θ : ℂ) * ((z : ℂ) * conj (z : ℂ) + 1) + (Real.cos θ : ℂ) * ((z : ℂ) - conj (z : ℂ))) / (2 * Complex.I)) ^ (-(k : ℤ)) := by
    rw [bergmanFactor1D, map_zpow₀, ← mul_zpow]; congr 1; rw [← hsmul]; ring
  have hk2 : (z.im : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr z.im_pos.ne')
  dsimp only [integrandUHP]; rw [hpow, NNReal.smul_def, Complex.real_smul]
  rw [show ((((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) : ℂ) = ((z.im : ℂ) ^ 2)⁻¹ by push_cast; simp,
    mul_comm _ ((z.im : ℂ) ^ k), ← mul_assoc ((z.im : ℂ) ^ 2)⁻¹,
    show ((z.im : ℂ) ^ 2)⁻¹ * (z.im : ℂ) ^ k = ((z.im : ℂ) ^ 2)⁻¹ * ((z.im : ℂ) ^ 2 * (z.im : ℂ) ^ (k - 2)) by
      rw [← pow_add, add_comm 2 (k - 2), Nat.sub_add_cancel (by omega)],
    ← mul_assoc ((z.im : ℂ) ^ 2)⁻¹, inv_mul_cancel₀ hk2, one_mul, mul_comm]; rfl

private lemma exp_mul_I_sub_neg_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I] at him
  simp [Complex.sin_neg] at him; exact hsin him

private lemma one_sub_exp_mul_real_norm_sq {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c ≤ ‖1 - Complex.exp (2 * Complex.I * θ) * (t : ℂ)‖ := by
  let ζ := Complex.exp (2 * Complex.I * θ)
  have hζ_norm : ‖ζ‖ = 1 := by simpa [ζ, show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring] using Complex.norm_exp_ofReal_mul_I (2 * θ)
  have hζ_ne : ζ ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [show ζ = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) from by simp [ζ]; congr 1; ring, Complex.exp_mul_I] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, mul_zero, Real.cos_two_mul] at hre
    exact hsin (by nlinarith [Real.sin_sq_add_cos_sq θ])
  have hpos : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne.symm)
  refine ⟨Real.sqrt (min (1 / 4 : ℝ) (‖1 - ζ‖ ^ 2 / 2)), Real.sqrt_pos.mpr (lt_min (by norm_num) (by positivity)), fun t ht0 ht1 ↦ ?_⟩
  rw [Real.sqrt_le_iff]; refine ⟨norm_nonneg _, ?_⟩
  have hid : ‖1 - ζ * (t : ℂ)‖ ^ 2 = (1 - t) ^ 2 + t * ‖1 - ζ‖ ^ 2 := by
    have hζsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by have := congrArg (· ^ 2) hζ_norm; rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at this
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; nlinarith
  rw [hid]; by_cases ht : t ≤ 1 / 2
  · exact le_trans (min_le_left _ _) (by nlinarith [sq_nonneg (1 - ζ).re, norm_nonneg (1 - ζ)])
  · push Not at ht; exact le_trans (min_le_right _ _) (by nlinarith [sq_nonneg (1 - t), sq_nonneg ‖1 - ζ‖])

private def radialFun (k : ℕ) (θ : ℝ) (r : ℝ) : ℂ :=
  4 * Complex.exp (Complex.I * k * θ) * (1 - (r : ℂ) ^ 2) ^ (k - 2) / (1 - Complex.exp (2 * Complex.I * θ) * (r : ℂ) ^ 2) ^ k

private lemma norm_radialFun_le (k : ℕ) {θ c r : ℝ} (hc : 0 < c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hden : c ≤ ‖1 - Complex.exp (2 * Complex.I * θ) * ((r ^ 2 : ℝ) : ℂ)‖) : ‖radialFun k θ r‖ ≤ 4 / c ^ k := by
  have h1r : ‖1 - (r : ℂ) ^ 2‖ ≤ 1 := by
    rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]; nlinarith
  have hexp_norm : ‖Complex.exp (Complex.I * k * θ)‖ = 1 := by
    rw [show Complex.I * (k : ℂ) * θ = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  rw [Complex.ofReal_pow] at hden; rw [radialFun, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hexp_norm, mul_one, norm_pow, norm_pow]
  calc 4 * ‖1 - (r : ℂ) ^ 2‖ ^ (k - 2) / ‖1 - Complex.exp (2 * Complex.I * θ) * (r : ℂ) ^ 2‖ ^ k ≤ 4 * 1 ^ (k - 2) / c ^ k := by gcongr
    _ = 4 / c ^ k := by simp

private lemma diskIntegrand_eq_fderiv_smul {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖2 * Complex.I / (1 - w) ^ 2‖ ^ 2 • integrandC k θ (cayley w) = radialFun k θ ‖w‖ := by
  have h1w := one_sub_ne_zero hw; have h1wc : 1 - conj w ≠ 0 := by simpa [map_sub, map_one] using star_ne_zero.mpr h1w
  have hw2 : (w * conj w : ℂ) = (‖w‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h1w2 : ((1 - w) * (1 - conj w) : ℂ) = (‖1 - w‖ : ℂ) ^ 2 := by
    rw [show 1 - conj w = conj (1 - w) by simp, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcay_mul : cayley w * conj (cayley w) + 1 = 2 * (1 + w * conj w) / ((1 - w) * (1 - conj w)) := by
    simp only [cayley, map_div₀, map_mul, Complex.conj_I, map_add, map_one, map_sub]; field_simp [h1w, h1wc]; rw [Complex.I_sq]; ring
  have hcay_sub : cayley w - conj (cayley w) = 2 * Complex.I * (1 - w * conj w) / ((1 - w) * (1 - conj w)) := by
    simp only [cayley, map_div₀, map_mul, Complex.conj_I, map_add, map_one, map_sub]; field_simp [h1w, h1wc]; ring
  have h1 : Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - Complex.I * Real.sin θ := by
    rw [show (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h2 : Complex.exp (-Complex.I * θ) * Complex.exp (2 * Complex.I * θ) = (Real.cos θ : ℂ) + Complex.I * Real.sin θ := by
    rw [← Complex.exp_add, show (-Complex.I * (θ : ℂ) + 2 * Complex.I * θ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_mul : ((Real.sin θ : ℂ) * (cayley w * conj (cayley w) + 1) + (Real.cos θ : ℂ) * (cayley w - conj (cayley w))) / (2 * Complex.I) =
      Complex.exp (-Complex.I * θ) * (1 - Complex.exp (2 * Complex.I * θ) * (‖w‖ : ℂ) ^ 2) / (‖1 - w‖ : ℂ) ^ 2 := by
    rw [show Complex.exp (-Complex.I * θ) * (1 - Complex.exp (2 * Complex.I * θ) * (‖w‖ : ℂ) ^ 2) =
        ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) - ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) * (w * conj w) by
      rw [mul_sub, mul_one, ← hw2, ← mul_assoc, ← mul_assoc, h2, h1]; ring, hcay_mul, hcay_sub, ← h1w2]
    field_simp [h1w, h1wc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
  have him : ((cayley w).im : ℂ) = (1 - (‖w‖ : ℂ) ^ 2) / (‖1 - w‖ : ℂ) ^ 2 := by rw [cayley_im hw]; push_cast; rfl
  have hnorm_deriv : (‖2 * Complex.I / (1 - w) ^ 2‖ ^ 2 : ℝ) = 4 / ‖1 - w‖ ^ 4 := by
    rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_I, norm_pow, div_pow, mul_pow]; norm_num; ring
  have h1w_pos : (‖1 - w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1w)
  obtain ⟨c, hc, hbd⟩ := one_sub_exp_mul_real_norm_sq hsin
  have hden_ne : 1 - Complex.exp (2 * Complex.I * θ) * (‖w‖ : ℂ) ^ 2 ≠ 0 := by
    have := hbd (‖w‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg w]); rw [Complex.ofReal_pow] at this; exact norm_pos_iff.mp (lt_of_lt_of_le hc this)
  have hexp_inv : (Complex.exp (-Complex.I * θ) ^ k)⁻¹ = Complex.exp (Complex.I * k * θ) := by rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; ring
  have hden_pow : ((‖1 - w‖ : ℂ) ^ 2) ^ k = ((‖1 - w‖ : ℂ) ^ 2) ^ (k - 2) * (‖1 - w‖ : ℂ) ^ 4 := by
    conv_lhs => rw [show k = (k - 2) + 2 from (Nat.sub_add_cancel (by omega)).symm, pow_add]
    ring
  rw [integrandC, hexp_mul, him, zpow_neg, zpow_natCast, div_pow, mul_pow, inv_div, div_pow]
  change ((‖2 * Complex.I / (1 - w) ^ 2‖ ^ 2 : ℝ) : ℂ) * _ = radialFun k θ ‖w‖
  rw [hnorm_deriv, radialFun]; push_cast; rw [← hexp_inv]; field_simp [h1w_pos, hden_ne, Complex.exp_ne_zero (-Complex.I * θ)]; rw [hden_pow]; ring

private lemma uhp_measurable_density : Measurable fun z : UpperHalfPlane ↦ (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 := by
  refine Measurable.pow_const (Measurable.div measurable_const ?_) 2; exact (UpperHalfPlane.continuous_im.subtype_mk _).measurable

private lemma uhp_measurePreserving : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
    (volume.restrict (Set.range UpperHalfPlane.coe)) := ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩

theorem integrable_ellOrbital1D_integrand {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Integrable (fun z : UpperHalfPlane ↦ bergmanFactor1D k z (rotGL2 θ • z) *
      conj ((UpperHalfPlane.denom (rotGL2 θ) z) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ)) volume := by
  obtain ⟨c, hc, hbd⟩ := one_sub_exp_mul_real_norm_sq hsin
  have hintD : IntegrableOn (fun w : ℂ ↦ radialFun k θ ‖w‖) (Metric.ball (0 : ℂ) 1) volume := by
    have hfin : volume (Metric.ball (0 : ℂ) 1) < ⊤ := (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
    have hcont : ContinuousOn (fun w : ℂ ↦ radialFun k θ ‖w‖) (Metric.ball (0 : ℂ) 1) := ContinuousOn.div
      ((continuous_const.mul ((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_norm).pow 2)).pow _)).continuousOn)
      (((continuous_const.sub (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))).pow _).continuousOn)
      fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hw
        have := hbd (‖w‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg w]); rw [Complex.ofReal_pow] at this; exact pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hc this))
    refine IntegrableOn.of_bound hfin (hcont.aestronglyMeasurable measurableSet_ball) (4 / c ^ k) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; exact norm_radialFun_le k hc (norm_nonneg w) hw.le (hbd (‖w‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg w]))
  have hintC : IntegrableOn (integrandC k θ) (Set.range UpperHalfPlane.coe) volume := by
    rw [← cayley_bijOn.image_eq]
    refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball hasFDerivWithinAt_cayley cayley_bijOn.injOn (integrandC k θ)).mpr (hintD.congr_fun (fun w hw ↦ ?_) measurableSet_ball)
    dsimp only; rw [Metric.mem_ball, dist_zero_right] at hw; rw [det_toSpanSingleton_restrictScalars, abs_of_nonneg (sq_nonneg _), diskIntegrand_eq_fderiv_smul hk hsin hw]
  rw [UpperHalfPlane.volume_def, integrable_withDensity_iff_integrable_coe_smul uhp_measurable_density]
  have heq : (fun z : UpperHalfPlane ↦ (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) • integrandUHP k θ z) = integrandC k θ ∘ UpperHalfPlane.coe :=
    funext fun z ↦ by rw [← NNReal.smul_def]; exact integrandUHP_eq hk θ z
  change Integrable (fun z : UpperHalfPlane ↦ (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) • integrandUHP k θ z) _
  rw [heq]; exact (uhp_measurePreserving.integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe (g := integrandC k θ)).mpr hintC

private lemma radialFun_integral (k : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ∫ w in Metric.ball (0 : ℂ) 1, radialFun k θ ‖w‖ = (2 * Real.pi : ℂ) * ∫ r in (0 : ℝ)..1, (r : ℂ) * radialFun k θ r := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ radialFun k θ ‖w‖) (Complex.polarCoord.symm p))
      (Set.indicator (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) (fun p ↦ p.1 • radialFun k θ p.1)) polarCoord.target := fun p hp ↦ by
    rw [htarget] at hp; have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    dsimp only; by_cases hlt : p.1 < 1
    · have h2 : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hlt⟩, hp.2⟩
      rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt), Set.indicator_of_mem h2, hnorm]
    · rw [Set.indicator_of_notMem (by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt), Set.indicator_of_notMem (fun (h : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) ↦ hlt h.1.2), smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet heq, setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    htarget, Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)]
  obtain ⟨c, hc, hbd⟩ := one_sub_exp_mul_real_norm_sq hsin
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • radialFun k θ p.1) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hfin : volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • radialFun k θ p.1) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      ContinuousOn.smul continuous_fst.continuousOn (ContinuousOn.div
        ((continuous_const.mul ((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).pow 2)).pow _)).continuousOn)
        (((continuous_const.sub (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).pow 2))).pow _).continuousOn)
        fun p hp ↦ by have := hbd (p.1 ^ 2) (sq_nonneg _) (by nlinarith [hp.1.1, hp.1.2]); rw [Complex.ofReal_pow] at this; exact pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hc this)))
    refine IntegrableOn.of_bound hfin (hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) (4 / c ^ k) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [norm_smul, Real.norm_of_nonneg hp.1.1.le]
    calc p.1 * ‖radialFun k θ p.1‖ ≤ 1 * (4 / c ^ k) := mul_le_mul hp.1.2.le (norm_radialFun_le k hc hp.1.1.le hp.1.2.le (hbd (p.1 ^ 2) (sq_nonneg _) (by nlinarith [hp.1.1, hp.1.2]))) (norm_nonneg _) zero_le_one
      _ = 4 / c ^ k := one_mul _
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  simp only [setIntegral_const, Measure.real_def, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ ↦ by rw [Complex.real_smul, Complex.real_smul]; push_cast; ring

theorem ellOrbital1D_eq {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ellOrbital1D k θ = -Complex.exp (Complex.I * ((k : ℂ) - 1) * (θ : ℂ)) /
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) := by
  have hdisk : ∫ z : UpperHalfPlane, integrandUHP k θ z = ∫ w in Metric.ball (0 : ℂ) 1, radialFun k θ ‖w‖ := by
    rw [UpperHalfPlane.volume_def, integral_withDensity_eq_integral_smul uhp_measurable_density]
    have heq : (fun z : UpperHalfPlane ↦ ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • integrandUHP k θ z) = fun z : UpperHalfPlane ↦ integrandC k θ (z : ℂ) := funext (integrandUHP_eq hk θ)
    rw [heq, uhp_measurePreserving.integral_comp UpperHalfPlane.measurableEmbedding_coe]
    show ∫ z in Set.range UpperHalfPlane.coe, integrandC k θ z = _
    rw [← cayley_bijOn.image_eq, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hasFDerivWithinAt_cayley cayley_bijOn.injOn]
    refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw; rw [det_toSpanSingleton_restrictScalars, abs_of_nonneg (sq_nonneg _), diskIntegrand_eq_fderiv_smul hk hsin hw]
  rw [ellOrbital1D, show (fun z : UpperHalfPlane ↦ bergmanFactor1D k z (rotGL2 θ • z) *
      conj ((UpperHalfPlane.denom (rotGL2 θ) z) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ)) = integrandUHP k θ from rfl, hdisk, radialFun_integral k hsin]
  obtain ⟨c, hc, hbd⟩ := one_sub_exp_mul_real_norm_sq hsin
  let ζ := Complex.exp (2 * Complex.I * θ)
  have hexp_diff := exp_mul_I_sub_neg_ne_zero hsin
  have hexp_sq : ζ - 1 = (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) * Complex.exp (Complex.I * θ) := by
    simp only [ζ, sub_mul, ← Complex.exp_add, show -Complex.I * (θ : ℂ) + Complex.I * θ = 0 by ring, Complex.exp_zero]; congr 1; congr 1; ring
  have hζ_ne : ζ - 1 ≠ 0 := hexp_sq ▸ mul_ne_zero hexp_diff (Complex.exp_ne_zero _)
  let F : ℝ → ℂ := fun r ↦ ((1 - (r : ℂ) ^ 2) / (1 - ζ * (r : ℂ) ^ 2)) ^ (k - 1)
  let F' : ℝ → ℂ := fun r ↦ 2 * ((k : ℂ) - 1) * (ζ - 1) * (r : ℂ) * (1 - (r : ℂ) ^ 2) ^ (k - 2) / (1 - ζ * (r : ℂ) ^ 2) ^ k
  have hden_ne : ∀ r ∈ Set.uIcc (0 : ℝ) 1, 1 - ζ * (r : ℂ) ^ 2 ≠ 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hr; have := hbd (r ^ 2) (sq_nonneg _) (by nlinarith [hr.1, hr.2]); rw [Complex.ofReal_pow] at this
    exact norm_pos_iff.mp (lt_of_lt_of_le hc this)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' r) r := fun r hr ↦ by
    have hr_ne := hden_ne r hr
    have hr2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      convert ((Complex.ofRealCLM.hasDerivAt (x := r)).mul (Complex.ofRealCLM.hasDerivAt (x := r))) using 1 <;> [ext x; skip] <;> simp [sq]; ring
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 - (x : ℂ) ^ 2) (-(2 * (r : ℂ))) r := by convert (hasDerivAt_const r (1 : ℂ)).sub hr2 using 1; ring
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - ζ * (x : ℂ) ^ 2) (-(ζ * (2 * (r : ℂ)))) r := by convert (hasDerivAt_const r (1 : ℂ)).sub (hr2.const_mul ζ) using 1; ring
    convert ((hnum.div hden hr_ne).pow (k - 1)) using 1; dsimp only [F', Pi.div_apply]
    rw [Nat.cast_sub (by omega), Nat.cast_one, show k - 1 - 1 = k - 2 by omega, div_pow,
      show (1 - ζ * (r : ℂ) ^ 2) ^ k = (1 - ζ * (r : ℂ) ^ 2) ^ (k - 2) * (1 - ζ * (r : ℂ) ^ 2) ^ 2 by
        conv_lhs => rw [show k = (k - 2) + 2 from (Nat.sub_add_cancel (by omega)).symm, pow_add]]
    field_simp [hr_ne]; ring
  have hint : IntervalIntegrable F' volume 0 1 := ContinuousOn.intervalIntegrable <| ContinuousOn.div
    (((continuous_const.mul Complex.continuous_ofReal).mul ((continuous_const.sub (Complex.continuous_ofReal.pow 2)).pow _)).continuousOn)
    (((continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.pow 2))).pow _).continuousOn) fun r hr ↦ pow_ne_zero k (hden_ne r hr)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [show F 1 = 0 by simp [F, zero_pow (by omega : k - 1 ≠ 0)], show F 0 = 1 by simp [F], zero_sub] at hFTC
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hscale : ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * ∫ r in (0 : ℝ)..1, (r : ℂ) * radialFun k θ r) =
      (Complex.exp (Complex.I * k * θ) / (ζ - 1)) * ∫ r in (0 : ℝ)..1, F' r := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_; have hr_ne := hden_ne r hr
    change ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * ((r : ℂ) *
        (4 * Complex.exp (Complex.I * k * θ) * (1 - (r : ℂ) ^ 2) ^ (k - 2) / (1 - ζ * (r : ℂ) ^ 2) ^ k))) =
      (Complex.exp (Complex.I * k * θ) / (ζ - 1)) * (2 * ((k : ℂ) - 1) * (ζ - 1) * (r : ℂ) * (1 - (r : ℂ) ^ 2) ^ (k - 2) / (1 - ζ * (r : ℂ) ^ 2) ^ k)
    push_cast; field_simp [hζ_ne, hr_ne, hpi]
  have hexp_k : Complex.exp (Complex.I * k * θ) = Complex.exp (Complex.I * ((k : ℂ) - 1) * θ) * Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hscale, hFTC, mul_neg_one, hexp_k, hexp_sq]; field_simp [hexp_diff, Complex.exp_ne_zero]

private lemma trace_symMatrix_diag (n : ℕ) (a b : ℂ) :
    Matrix.trace (symMatrix n !![a, 0; 0, b]) = ∑ i : Fin (n + 1), a ^ (n - i.1) * b ^ i.1 := by
  simp only [Matrix.trace, Matrix.diag, symMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmon : MvPolynomial.monomial (symExp n i) (1 : ℂ) = MvPolynomial.X (0 : Fin 2) ^ (n - i.1) * MvPolynomial.X 1 ^ i.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  rw [hmon, map_mul, map_pow, map_pow,
    show symLinHom !![a, 0; 0, b] (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C a * MvPolynomial.X 0 by simp [symLinHom],
    show symLinHom !![a, 0; 0, b] (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C b * MvPolynomial.X 1 by simp [symLinHom],
    mul_pow, mul_pow,
    show (MvPolynomial.C a ^ (n - i.1) * MvPolynomial.X (0 : Fin 2) ^ (n - i.1)) * (MvPolynomial.C b ^ i.1 * MvPolynomial.X 1 ^ i.1) =
      MvPolynomial.C (a ^ (n - i.1) * b ^ i.1) * (MvPolynomial.X (0 : Fin 2) ^ (n - i.1) * MvPolynomial.X 1 ^ i.1) by simp only [map_mul, map_pow]; ring,
    ← hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]; simp

private lemma sub_mul_sum_pow (n : ℕ) (a b : ℂ) :
    (a - b) * (∑ i : Fin (n + 1), a ^ (n - i.1) * b ^ i.1) = a ^ (n + 1) - b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_succ]
    have hsum : (∑ i : Fin (n + 1), a ^ (n + 1 - (i.1 + 1)) * b ^ (i.1 + 1)) = b * ∑ i : Fin (n + 1), a ^ (n - i.1) * b ^ i.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Nat.succ_sub_succ, pow_succ']; ring
    rw [hsum, mul_add, mul_left_comm (a - b) b, ih]; ring

/-- Exact archimedean character matching of discrete series `D_{k-1}` on `SL₂(ℝ)` (summed over both
`GL₂⁺(ℝ)` orientations `±θ`) with `-χ_{Sym^{k-2}}` on `SU(2)`. -/
theorem ellOrbital1D_add_neg_eq_neg_symTrace {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ellOrbital1D k θ + ellOrbital1D k (-θ) =
      -Matrix.trace (symMatrix (k - 2) !![Complex.exp (Complex.I * (θ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ : ℂ))]) := by
  rw [ellOrbital1D_eq hk hsin, ellOrbital1D_eq hk (by simpa [Real.sin_neg] using hsin), trace_symMatrix_diag]
  set a := Complex.exp (Complex.I * (θ : ℂ)); set b := Complex.exp (-Complex.I * (θ : ℂ))
  have hab : a - b ≠ 0 := exp_mul_I_sub_neg_ne_zero hsin
  have ha : a ^ (k - 1) = Complex.exp (Complex.I * ((k : ℂ) - 1) * (θ : ℂ)) := by
    simp only [a, ← Complex.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; congr 1; ring
  have hb : b ^ (k - 1) = Complex.exp (-(Complex.I * ((k : ℂ) - 1) * (θ : ℂ))) := by
    simp only [b, ← Complex.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; congr 1; ring
  have hsum := sub_mul_sum_pow (k - 2) a b
  rw [show a ^ (k - 2 + 1) - b ^ (k - 2 + 1) = Complex.exp (Complex.I * ((k : ℂ) - 1) * (θ : ℂ)) -
      Complex.exp (-(Complex.I * ((k : ℂ) - 1) * (θ : ℂ))) by rw [show k - 2 + 1 = k - 1 by omega, ha, hb]] at hsum
  have hsum' : ∑ i : Fin (k - 2 + 1), a ^ (k - 2 - i.1) * b ^ i.1 =
      (Complex.exp (Complex.I * ((k : ℂ) - 1) * (θ : ℂ)) - Complex.exp (-(Complex.I * ((k : ℂ) - 1) * (θ : ℂ)))) / (a - b) := by
    have hdiv := congrArg (· / (a - b)) hsum; rw [mul_div_cancel_left₀ _ hab] at hdiv; exact hdiv
  have hneg : Complex.exp (Complex.I * (-θ : ℝ)) - Complex.exp (-Complex.I * (-θ : ℝ)) = -(a - b) := by dsimp only [a, b]; push_cast; ring_nf
  have hexp_neg : Complex.exp (Complex.I * ((k : ℂ) - 1) * (-θ : ℝ)) = Complex.exp (-(Complex.I * ((k : ℂ) - 1) * (θ : ℂ))) := by
    congr 1; push_cast; ring
  rw [hneg, hexp_neg, hsum']; field_simp [hab]; ring

/-- Sign cancellation `(-1)^{#S} = +1` over any even-cardinality set `S` of ramified real places. -/
theorem prod_ellOrbital1D_even_sign {F : Type*} [Field F] [NumberField F]
    {S : Finset (InfinitePlace F)} (hS : Even S.card)
    {k : ℕ} (hk : 3 ≤ k) (θ : InfinitePlace F → ℝ) (hsin : ∀ τ ∈ S, Real.sin (θ τ) ≠ 0) :
    (∏ τ ∈ S, (ellOrbital1D k (θ τ) + ellOrbital1D k (-θ τ))) =
      ∏ τ ∈ S, Matrix.trace (symMatrix (k - 2)
        !![Complex.exp (Complex.I * (θ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ τ : ℂ))]) := by
  calc (∏ τ ∈ S, (ellOrbital1D k (θ τ) + ellOrbital1D k (-θ τ)))
      = ∏ τ ∈ S, -Matrix.trace (symMatrix (k - 2)
          !![Complex.exp (Complex.I * (θ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ τ : ℂ))]) :=
        Finset.prod_congr rfl fun τ hτ ↦ ellOrbital1D_add_neg_eq_neg_symTrace hk (hsin τ hτ)
    _ = (-1 : ℂ) ^ S.card * ∏ τ ∈ S, Matrix.trace (symMatrix (k - 2)
          !![Complex.exp (Complex.I * (θ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ τ : ℂ))]) := by rw [Finset.prod_neg]
    _ = _ := by rw [hS.neg_one_pow, one_mul]

end Lib.HilbertGalois
