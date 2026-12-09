module

public import Lib.HilbertGalois.Carayol.CarayolCayleyMeasure
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.Lemma

/-!
# 1D Weight-`k` Bergman Kernel on `ℍ` and Reproducing Formula

Defines the 1D weight-`k` Bergman kernel `carayolBergman1D` on `UpperHalfPlane` (`ℍ`),
proves its `GL₂⁺(ℝ)` transformation laws, proves global `L¹`-integrability against
`w.im ^ (k / 2)` for `k ≥ 3`, and proves the 1D Bergman reproducing formula for
holomorphic functions `f : ℍ → ℂ` with `sup_w w.im^{k/2} ‖f w‖ < ∞`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane
open scoped ComplexConjugate NNReal ENNReal UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section KernelDef

/-- 1D weight-`k` Bergman kernel on `ℍ`: `((k - 1) / (4π)) * (2i / (z - w̄))^k`. -/
def carayolBergman1D (k : ℕ) (z w : UpperHalfPlane) : ℂ :=
  (((k : ℂ) - 1) / (4 * (Real.pi : ℂ))) *
    ((2 * Complex.I) / ((z : ℂ) - starRingEnd ℂ (w : ℂ))) ^ k

theorem sub_conj_ne_zero (z w : UpperHalfPlane) :
    (z : ℂ) - starRingEnd ℂ (w : ℂ) ≠ 0 := by
  intro h; have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im,
    UpperHalfPlane.coe_im] at him
  linarith [z.im_pos, w.im_pos]

theorem carayolBergman1D_conj (k : ℕ) (z w : UpperHalfPlane) :
    starRingEnd ℂ (carayolBergman1D k z w) = carayolBergman1D k w z := by
  simp only [carayolBergman1D, map_mul, map_div₀, map_sub, map_natCast, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
  congr 1
  rw [show starRingEnd ℂ (z : ℂ) - (w : ℂ) = -((w : ℂ) - starRingEnd ℂ (z : ℂ)) by ring,
    div_neg, ← neg_div]
  congr 1; ring

theorem smul_sub_conj_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z w : UpperHalfPlane) :
    ((g • z : UpperHalfPlane) : ℂ) - starRingEnd ℂ ((g • w : UpperHalfPlane) : ℂ) =
      (g.det.val : ℂ) * ((z : ℂ) - starRingEnd ℂ (w : ℂ)) /
        (UpperHalfPlane.denom g z * starRingEnd ℂ (UpperHalfPlane.denom g w)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos hg z, UpperHalfPlane.coe_smul_of_det_pos hg w, map_div₀]
  have hz := UpperHalfPlane.denom_ne_zero g z
  have hw : starRingEnd ℂ (UpperHalfPlane.denom g w) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (UpperHalfPlane.denom_ne_zero g w)
  rw [div_sub_div _ _ hz hw]
  congr 1
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_fin_two]; ring

theorem carayolBergman1D_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (k : ℕ) (z w : UpperHalfPlane) :
    carayolBergman1D k (g • z) (g • w) =
      ((g.det.val : ℂ) ^ (-(k : ℤ))) * (UpperHalfPlane.denom g z) ^ (k : ℤ) *
        (starRingEnd ℂ (UpperHalfPlane.denom g w)) ^ (k : ℤ) * carayolBergman1D k z w := by
  simp only [carayolBergman1D, smul_sub_conj_smul hg z w]
  have hd : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hzw : (z : ℂ) - starRingEnd ℂ (w : ℂ) ≠ 0 := sub_conj_ne_zero z w
  have hfrac : (2 * Complex.I) / ((g.det.val : ℂ) * ((z : ℂ) - starRingEnd ℂ (w : ℂ)) /
      (UpperHalfPlane.denom g z * starRingEnd ℂ (UpperHalfPlane.denom g w))) =
      (g.det.val : ℂ)⁻¹ * UpperHalfPlane.denom g z * starRingEnd ℂ (UpperHalfPlane.denom g w) *
        ((2 * Complex.I) / ((z : ℂ) - starRingEnd ℂ (w : ℂ))) := by field_simp [hd, hzw]
  rw [hfrac, mul_pow, mul_pow, mul_pow]
  simp only [zpow_natCast, zpow_neg, inv_pow]; ring

theorem carayolBergman1D_smul_im_pow {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (k : ℕ) (z w : UpperHalfPlane) :
    carayolBergman1D k (g • z) (g • w) * ((g • w).im : ℂ) ^ k =
      (UpperHalfPlane.denom g z) ^ k * (UpperHalfPlane.denom g w) ^ (-(k : ℤ)) *
        carayolBergman1D k z w * (w.im : ℂ) ^ k := by
  rw [carayolBergman1D_smul hg k z w, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
  have hnsq : (Complex.normSq (UpperHalfPlane.denom g w) : ℂ) =
      UpperHalfPlane.denom g w * starRingEnd ℂ (UpperHalfPlane.denom g w) := (Complex.mul_conj _).symm
  push_cast; rw [hnsq, div_pow, mul_pow, mul_pow]
  have hd : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hdw := UpperHalfPlane.denom_ne_zero g w
  have hdw' : starRingEnd ℂ (UpperHalfPlane.denom g w) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hdw
  simp only [zpow_natCast, zpow_neg]; field_simp [hd, hdw, hdw']

theorem carayolBergman1D_slash_kernel {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (k : ℕ) (z w : UpperHalfPlane) :
    carayolBergman1D k (g • z) (g • w) * ((Real.sqrt g.det.val : ℂ) ^ k) *
        (UpperHalfPlane.denom g z) ^ (-(k : ℤ)) =
      ((Real.sqrt g.det.val : ℂ) ^ (-(k : ℤ))) *
        (starRingEnd ℂ (UpperHalfPlane.denom g w)) ^ k * carayolBergman1D k z w := by
  rw [carayolBergman1D_smul hg k z w]
  have hs : (Real.sqrt g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hg)
  have hsq : (Real.sqrt g.det.val : ℂ) ^ 2 = (g.det.val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hg.le]
  simp only [zpow_neg, zpow_natCast]; rw [← hsq]
  field_simp [hs, UpperHalfPlane.denom_ne_zero g z]; ring

end KernelDef

section CayleyBergmanIdentities

lemma carayolBergman1D_cayley (k : ℕ) (z₀ : UpperHalfPlane) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    carayolBergman1D k z₀ (cayleyToUHPMk z₀ u hu) =
      (((k : ℂ) - 1) / (4 * (Real.pi : ℂ))) * (z₀.im : ℂ) ^ (-(k : ℤ)) *
        (1 - starRingEnd ℂ u) ^ k := by
  simp only [carayolBergman1D, coe_cayleyToUHPMk, cayleyToUHP_sub_conj_z₀ z₀ hu]
  have hy0 : (z₀.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z₀.im_pos.ne'
  have h1u : 1 - starRingEnd ℂ u ≠ 0 := by
    simpa only [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr (one_sub_ne_zero_of_mem_ball hu)
  have hfrac : (2 * Complex.I) / (2 * Complex.I * (z₀.im : ℂ) / (1 - starRingEnd ℂ u)) =
      (z₀.im : ℂ)⁻¹ * (1 - starRingEnd ℂ u) := by field_simp [(by simp : (2 * Complex.I) ≠ 0), hy0, h1u]
  rw [hfrac, mul_pow]; simp only [zpow_neg, zpow_natCast, inv_pow]; ring

lemma norm_carayolBergman1D_cayley_mul_im_rpow {k : ℕ} (hk : 3 ≤ k)
    (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (1 - ‖u‖ ^ 2) ^ 2) * (‖carayolBergman1D k z₀ (cayleyToUHPMk z₀ u hu)‖ *
        (cayleyToUHPMk z₀ u hu).im ^ ((k : ℝ) / 2)) =
      (((k : ℝ) - 1) / Real.pi) * z₀.im ^ (-(k : ℝ) / 2) *
        (1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2 - 2) := by
  have hk1 : 0 ≤ (k : ℝ) - 1 := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hnorm_k : ‖carayolBergman1D k z₀ (cayleyToUHPMk z₀ u hu)‖ =
      (((k : ℝ) - 1) / (4 * Real.pi)) * z₀.im ^ (-(k : ℝ)) * ‖1 - u‖ ^ k := by
    rw [carayolBergman1D_cayley k z₀ hu]
    have hconj : ‖1 - starRingEnd ℂ u‖ = ‖1 - u‖ := by rw [← Complex.norm_conj]; simp
    have hcoeff : ‖(((k : ℂ) - 1) / (4 * (Real.pi : ℂ)))‖ = ((k : ℝ) - 1) / (4 * Real.pi) := by
      have h1 : ((k : ℂ) - 1) / (4 * (Real.pi : ℂ)) = ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hk1 (by positivity))]
    rw [norm_mul, norm_mul, hcoeff, norm_pow, hconj, zpow_neg, zpow_natCast, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg z₀.im_pos.le, ← Real.rpow_natCast z₀.im k,
      ← Real.rpow_neg z₀.im_pos.le]
  have him_val : (cayleyToUHPMk z₀ u hu).im = z₀.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 :=
    im_cayleyToUHP z₀ hu
  have h1n_pos : 0 < 1 - ‖u‖ ^ 2 := sub_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])
  have h1u_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hu)
  have him_rpow : (cayleyToUHPMk z₀ u hu).im ^ ((k : ℝ) / 2) =
      z₀.im ^ ((k : ℝ) / 2) * (1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2) * ‖1 - u‖ ^ (-(k : ℝ)) := by
    rw [him_val, Real.div_rpow (mul_nonneg z₀.im_pos.le h1n_pos.le) (sq_nonneg _),
      Real.mul_rpow z₀.im_pos.le h1n_pos.le, ← Real.rpow_natCast ‖1 - u‖ 2,
      ← Real.rpow_mul h1u_pos.le, show (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) by norm_cast; ring,
      div_eq_mul_inv, Real.rpow_neg h1u_pos.le]
  rw [hnorm_k, him_rpow]
  have hcancel_u : ‖1 - u‖ ^ k * ‖1 - u‖ ^ (-(k : ℝ)) = 1 := by
    rw [← Real.rpow_natCast ‖1 - u‖ k, ← Real.rpow_add h1u_pos, add_neg_cancel, Real.rpow_zero]
  have hcancel_y : z₀.im ^ (-(k : ℝ)) * z₀.im ^ ((k : ℝ) / 2) = z₀.im ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_add z₀.im_pos]; congr 1; ring
  have hcancel_n : (1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2) / (1 - ‖u‖ ^ 2) ^ 2 =
      (1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2 - 2) := by
    rw [← Real.rpow_natCast (1 - ‖u‖ ^ 2) 2, ← Real.rpow_sub h1n_pos, Nat.cast_ofNat]
  calc (4 / (1 - ‖u‖ ^ 2) ^ 2) * ((((k : ℝ) - 1) / (4 * Real.pi) * z₀.im ^ (-(k : ℝ)) *
          ‖1 - u‖ ^ k) * (z₀.im ^ ((k : ℝ) / 2) * (1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2) * ‖1 - u‖ ^ (-(k : ℝ))))
      = (((k : ℝ) - 1) / Real.pi) * (z₀.im ^ (-(k : ℝ)) * z₀.im ^ ((k : ℝ) / 2)) *
          (‖1 - u‖ ^ k * ‖1 - u‖ ^ (-(k : ℝ))) * ((1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2) / (1 - ‖u‖ ^ 2) ^ 2) := by
          field_simp [Real.pi_ne_zero, h1n_pos.ne']
    _ = (((k : ℝ) - 1) / Real.pi) * z₀.im ^ (-(k : ℝ) / 2) * (1 - ‖u‖ ^ 2) ^ ((k : ℝ) / 2 - 2) := by
          rw [hcancel_u, hcancel_y, hcancel_n, mul_one]

lemma carayolBergman1D_cayley_integrand {k : ℕ} (hk : 3 ≤ k) (z₀ : UpperHalfPlane) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) •
        (carayolBergman1D k z₀ (cayleyToUHPMk z₀ u hu) * ((cayleyToUHPMk z₀ u hu).im : ℂ) ^ k) =
      (((k : ℂ) - 1) / (Real.pi : ℂ)) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) * (1 - u) ^ (-(k : ℤ)) := by
  rw [Complex.real_smul, carayolBergman1D_cayley k z₀ hu]
  have him_val : (cayleyToUHPMk z₀ u hu).im = z₀.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 :=
    im_cayleyToUHP z₀ hu
  have h1u : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball hu
  have h1u' : 1 - starRingEnd ℂ u ≠ 0 := by
    simpa only [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr h1u
  have h1n : (1 - (‖u‖ : ℂ) ^ 2) ≠ 0 := by
    have h0 : (1 - ‖u‖ ^ 2 : ℝ) ≠ 0 :=
      (sub_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])).ne'
    exact_mod_cast h0
  have hy0 : (z₀.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z₀.im_pos.ne'
  have hnorm_eq : (‖1 - u‖ : ℂ) ^ 2 = (1 - u) * (1 - starRingEnd ℂ u) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp
  have hpow_n : (1 - (‖u‖ : ℂ) ^ 2) ^ k =
      (1 - (‖u‖ : ℂ) ^ 2) ^ (k - 2) * (1 - (‖u‖ : ℂ) ^ 2) ^ 2 := by
    rw [← pow_add, show k - 2 + 2 = k by omega]
  rw [him_val]; push_cast
  rw [hnorm_eq, div_pow, mul_pow, mul_pow, hpow_n]
  simp only [zpow_neg, zpow_natCast]
  field_simp [h1u, h1u', h1n, hy0, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end CayleyBergmanIdentities

section Integrability

theorem integrable_norm_bergman_mul_im_rpow {k : ℕ} (hk : 3 ≤ k) (z₀ : UpperHalfPlane) :
    Integrable (fun w : UpperHalfPlane ↦ ‖carayolBergman1D k z₀ w‖ * w.im ^ ((k : ℝ) / 2)) := by
  rw [integrable_uhp_iff_ball_cayley z₀]
  have ha : (-1 : ℝ) < (k : ℝ) / 2 - 2 := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine ((integrableOn_ball_one_sub_sq_rpow ha).const_mul
    ((((k : ℝ) - 1) / Real.pi) * z₀.im ^ (-(k : ℝ) / 2))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  simp only [ofComplex_cayleyToUHP z₀ hu, smul_eq_mul]
  exact (norm_carayolBergman1D_cayley_mul_im_rpow hk z₀ hu).symm

theorem integrable_bergman_mul_of_bounded {k : ℕ} (hk : 3 ≤ k) (z₀ : UpperHalfPlane)
    {f : UpperHalfPlane → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} (hf_bd : ∀ w : UpperHalfPlane, w.im ^ ((k : ℝ) / 2) * ‖f w‖ ≤ C) :
    Integrable (fun w : UpperHalfPlane ↦ carayolBergman1D k z₀ w * f w * (w.im : ℂ) ^ k) := by
  have hmeas : AEStronglyMeasurable
      (fun w : UpperHalfPlane ↦ carayolBergman1D k z₀ w * f w * (w.im : ℂ) ^ k) volume := by
    have hc1 : Continuous (fun w : UpperHalfPlane ↦ carayolBergman1D k z₀ w) :=
      continuous_const.mul (Continuous.pow (continuous_const.div
        (continuous_const.sub (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
        (sub_conj_ne_zero z₀)) k)
    exact (hc1.aestronglyMeasurable.mul hf_meas).mul
      ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow k).aestronglyMeasurable
  refine ((integrable_norm_bergman_mul_im_rpow hk z₀).const_mul C).mono' hmeas (ae_of_all _ fun w ↦ ?_)
  have hw_im : ‖(w.im : ℂ) ^ k‖ = w.im ^ ((k : ℝ) / 2) * w.im ^ ((k : ℝ) / 2) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg w.im_pos.le,
      ← Real.rpow_natCast w.im k, ← Real.rpow_add w.im_pos]
    congr 1; ring
  rw [norm_mul, norm_mul, hw_im]
  calc ‖carayolBergman1D k z₀ w‖ * ‖f w‖ * (w.im ^ ((k : ℝ) / 2) * w.im ^ ((k : ℝ) / 2))
      = ‖carayolBergman1D k z₀ w‖ * w.im ^ ((k : ℝ) / 2) * (w.im ^ ((k : ℝ) / 2) * ‖f w‖) := by ring
    _ ≤ ‖carayolBergman1D k z₀ w‖ * w.im ^ ((k : ℝ) / 2) * C :=
          mul_le_mul_of_nonneg_left (hf_bd w) (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg w.im_pos.le _))
    _ = C * (‖carayolBergman1D k z₀ w‖ * w.im ^ ((k : ℝ) / 2)) := mul_comm _ _

theorem integrableOn_bergman_mul_im_pow_of_isCompact (k : ℕ) (z : UpperHalfPlane)
    {Kc : Set UpperHalfPlane} (hKc : IsCompact Kc) :
    IntegrableOn (fun w : UpperHalfPlane ↦ carayolBergman1D k z w * (w.im : ℂ) ^ k) Kc := by
  refine ContinuousOn.integrableOn_compact hKc (Continuous.continuousOn ?_)
  refine (continuous_const.mul (Continuous.pow (continuous_const.div ?_ ?_) k)).mul ?_
  · exact continuous_const.sub (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe)
  · exact fun w ↦ sub_conj_ne_zero z w
  · exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow k

end Integrability

section ReproducingFormula

private lemma polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  simp [circleMap, Complex.exp_mul_I, Complex.polarCoord_symm_apply]

/-- **1D Bergman Reproducing Formula** (`k ≥ 3`): for holomorphic `f : ℍ → ℂ` with
`sup_{w ∈ ℍ} w.im^{k/2} ‖f w‖ ≤ C`, `∫ w : ℍ, carayolBergman1D k z₀ w * f w * w.im^k = f z₀`. -/
theorem bergman_reproducing {k : ℕ} (hk : 3 ≤ k) (z₀ : UpperHalfPlane)
    {f : UpperHalfPlane → ℂ}
    (hf_hol : DifferentiableOn ℂ (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z)) {z : ℂ | 0 < z.im})
    {C : ℝ} (hf_bd : ∀ w : UpperHalfPlane, w.im ^ ((k : ℝ) / 2) * ‖f w‖ ≤ C) :
    ∫ w : UpperHalfPlane, carayolBergman1D k z₀ w * f w * (w.im : ℂ) ^ k = f z₀ := by
  let g : ℂ → ℂ := fun u ↦ (1 - u) ^ (-(k : ℤ)) * f (UpperHalfPlane.ofComplex (cayleyToUHP z₀ u))
  have hg_hol : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    intro u hu
    have hpow : DifferentiableAt ℂ (fun x : ℂ ↦ (1 - x) ^ (-(k : ℤ))) u :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).zpow (Or.inl (one_sub_ne_zero_of_mem_ball hu))
    have hfc : DifferentiableAt ℂ (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z)) (cayleyToUHP z₀ u) :=
      hf_hol.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (cayleyToUHP_im_pos z₀ hu))
    exact (hpow.mul (hfc.comp u (hasDerivAt_cayleyToUHP z₀ hu).differentiableAt)).differentiableWithinAt
  have hg0 : g 0 = f z₀ := by
    have hc0 : cayleyToUHP z₀ 0 = (z₀ : ℂ) := by simp [cayleyToUHP]
    dsimp only [g]; rw [hc0, UpperHalfPlane.ofComplex_apply]; simp
  have hpull : ∫ w : UpperHalfPlane, carayolBergman1D k z₀ w * f w * (w.im : ℂ) ^ k =
      (((k : ℂ) - 1) / (Real.pi : ℂ)) * ∫ u in Metric.ball (0 : ℂ) 1,
        ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) * g u := by
    rw [integral_uhp_eq_ball_cayley z₀, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    simp only [ofComplex_cayleyToUHP z₀ hu]
    calc (4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) •
          (carayolBergman1D k z₀ (cayleyToUHPMk z₀ u hu) * f (cayleyToUHPMk z₀ u hu) *
            ((cayleyToUHPMk z₀ u hu).im : ℂ) ^ k)
        = ((4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) •
            (carayolBergman1D k z₀ (cayleyToUHPMk z₀ u hu) *
              ((cayleyToUHPMk z₀ u hu).im : ℂ) ^ k)) * f (cayleyToUHPMk z₀ u hu) := by
            rw [Complex.real_smul, Complex.real_smul]; ring
      _ = (((k : ℂ) - 1) / (Real.pi : ℂ)) * (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) * g u) := by
            rw [carayolBergman1D_cayley_integrand hk z₀ hu]; simp [g, ofComplex_cayleyToUHP z₀ hu]; ring
  rw [hpull, integral_ball_eq_polar]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • (((1 - ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) *
        g (Complex.polarCoord.symm p))) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hr_int : IntegrableOn (fun r : ℝ ↦ r * (1 - r ^ 2) ^ ((k : ℝ) / 2 - 2)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_mul_one_sub_sq_rpow (by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith)).1.mono_set Set.Ioo_subset_Ioc_self
    have hprod_r : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * (1 - p.1 ^ 2) ^ ((k : ℝ) / 2 - 2))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa using hr_int.integrable.mul_prod
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)).integrable
    have hcont_p : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      simp_rw [Complex.polarCoord_symm_apply]; fun_prop
    have hcont_c : Continuous (fun p : ℝ × ℝ ↦ ((1 - ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (k - 2)) :=
      Continuous.pow (Complex.continuous_ofReal.comp (continuous_const.sub (Continuous.pow hcont_p.norm 2))) (k - 2)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        p.1 • (((1 - ‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) * g (Complex.polarCoord.symm p)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
      refine continuous_fst.continuousOn.smul (hcont_c.continuousOn.mul ?_)
      exact hg_hol.continuousOn.comp hcont_p.continuousOn fun p hp ↦ by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1] using hp.1.2
    refine (hprod_r.const_mul (C * z₀.im ^ (-(k : ℝ) / 2))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨r, θ⟩ hp
    have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1] using hp.1.2
    set u := Complex.polarCoord.symm (r, θ)
    have hnorm_u : ‖u‖ = r := by simp [u, abs_of_pos hp.1.1]
    have h1n_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith [hp.1.1, hp.1.2])
    have h1u_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hmem)
    have hg_bd : ‖g u‖ ≤ C * z₀.im ^ (-(k : ℝ) / 2) * (1 - r ^ 2) ^ (-(k : ℝ) / 2) := by
      have him_pos := (cayleyToUHPMk z₀ u hmem).im_pos
      have hbd_f : ‖f (cayleyToUHPMk z₀ u hmem)‖ ≤
          C * z₀.im ^ (-(k : ℝ) / 2) * (1 - r ^ 2) ^ (-(k : ℝ) / 2) * ‖1 - u‖ ^ k := by
        have hle : ‖f (cayleyToUHPMk z₀ u hmem)‖ ≤ C * (cayleyToUHPMk z₀ u hmem).im ^ (-((k : ℝ) / 2)) := by
          rw [Real.rpow_neg him_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos him_pos _)]
          linarith [hf_bd (cayleyToUHPMk z₀ u hmem),
            mul_comm (‖f (cayleyToUHPMk z₀ u hmem)‖) ((cayleyToUHPMk z₀ u hmem).im ^ ((k : ℝ) / 2))]
        refine hle.trans_eq ?_
        have him_val : (cayleyToUHPMk z₀ u hmem).im = z₀.im * (1 - r ^ 2) / ‖1 - u‖ ^ 2 := by
          rw [← hnorm_u]; exact im_cayleyToUHP z₀ hmem
        rw [show -((k : ℝ) / 2) = -(k : ℝ) / 2 by ring]
        change C * (cayleyToUHPMk z₀ u hmem).im ^ (-(k : ℝ) / 2) = _
        rw [him_val, Real.div_rpow (mul_nonneg z₀.im_pos.le h1n_pos.le) (sq_nonneg _),
          Real.mul_rpow z₀.im_pos.le h1n_pos.le, ← Real.rpow_natCast ‖1 - u‖ 2,
          ← Real.rpow_mul h1u_pos.le, (by push_cast; ring : ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ)),
          div_eq_mul_inv, Real.rpow_neg h1u_pos.le, inv_inv, Real.rpow_natCast]; ring
      simp only [g, ofComplex_cayleyToUHP z₀ hmem, norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow]
      calc (‖1 - u‖ ^ k)⁻¹ * ‖f (cayleyToUHPMk z₀ u hmem)‖
          ≤ (‖1 - u‖ ^ k)⁻¹ * (C * z₀.im ^ (-(k : ℝ) / 2) * (1 - r ^ 2) ^ (-(k : ℝ) / 2) * ‖1 - u‖ ^ k) :=
            mul_le_mul_of_nonneg_left hbd_f (by positivity)
        _ = C * z₀.im ^ (-(k : ℝ) / 2) * (1 - r ^ 2) ^ (-(k : ℝ) / 2) := by field_simp [pow_ne_zero k h1u_pos.ne']
    rw [norm_smul, Real.norm_of_nonneg hp.1.1.le, norm_mul, hnorm_u, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h1n_pos.le]
    have hpow_eq : (1 - r ^ 2) ^ (k - 2) * (1 - r ^ 2) ^ (-(k : ℝ) / 2) = (1 - r ^ 2) ^ ((k : ℝ) / 2 - 2) := by
      rw [← Real.rpow_natCast (1 - r ^ 2) (k - 2), ← Real.rpow_add h1n_pos, Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
    calc r * ((1 - r ^ 2) ^ (k - 2) * ‖g u‖)
        ≤ r * ((1 - r ^ 2) ^ (k - 2) * (C * z₀.im ^ (-(k : ℝ) / 2) * (1 - r ^ 2) ^ (-(k : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_bd (by positivity)) hp.1.1.le
      _ = C * z₀.im ^ (-(k : ℝ) / 2) * (r * (1 - r ^ 2) ^ ((k : ℝ) / 2 - 2)) := by rw [← hpow_eq]; ring
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        r • (((1 - ‖Complex.polarCoord.symm (r, θ)‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) *
          g (Complex.polarCoord.symm (r, θ))) =
        (r * (1 - r ^ 2) ^ (k - 2) : ℂ) * ((2 * Real.pi : ℂ) * f z₀) := by
    have hcongr (θ : ℝ) : r • (((1 - ‖Complex.polarCoord.symm (r, θ)‖ ^ 2 : ℝ) : ℂ) ^ (k - 2) *
          g (Complex.polarCoord.symm (r, θ))) =
        ((r * (1 - r ^ 2) ^ (k - 2) : ℝ) : ℂ) * g (circleMap 0 r θ) := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1, polarCoord_symm_eq_circleMap, Complex.real_smul]
      push_cast; ring
    simp_rw [hcongr, integral_const_mul]
    rw [show ((r * (1 - r ^ 2) ^ (k - 2) : ℝ) : ℂ) = (r * (1 - r ^ 2) ^ (k - 2) : ℂ) by push_cast; rfl]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) := fun θ ↦ by
      simp [circleMap, add_mul, Complex.exp_add]
    have hshift : ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
      simpa [two_mul] using hper.intervalIntegral_add_eq (-Real.pi) 0
    have hdiff : DiffContOnCl ℂ g (Metric.ball 0 |r|) := ⟨hg_hol.mono (by rw [abs_of_pos hr.1]; exact Metric.ball_subset_ball hr.2.le),
      hg_hol.continuousOn.mono (by rw [abs_of_pos hr.1]; exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2))⟩
    have havg := hdiff.circleAverage
    rw [Real.circleAverage_def, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr (by positivity))] at havg
    rw [hshift]; simpa [hg0, mul_comm] using havg
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have houter : ∫ r in Set.Ioo (0 : ℝ) 1,
      (r * (1 - r ^ 2) ^ (k - 2) : ℂ) * ((2 * Real.pi : ℂ) * f z₀) =
      (((1 / (2 * ((k : ℝ) - 1)) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * f z₀)) := by
    rw [integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hreal : ∫ r in (0 : ℝ)..1, ((r * (1 - r ^ 2) ^ (k - 2) : ℝ) : ℂ) =
        ((∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) ^ ((k - 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; congr 1; ext r; simp [Real.rpow_natCast]
    have hbeta := integral_mul_one_sub_sq_rpow (a := ((k - 2 : ℕ) : ℝ)) (by
      rw [Nat.cast_sub (by omega)]; have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      norm_num; linarith)
    rw [show ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num; ring] at hbeta
    rw [show (fun r : ℝ ↦ (r : ℂ) * (1 - (r : ℂ) ^ 2) ^ (k - 2)) =
        (fun r : ℝ ↦ ((r * (1 - r ^ 2) ^ (k - 2) : ℝ) : ℂ)) from by ext r; push_cast; rfl, hreal, hbeta]
  rw [houter]
  have hk1 : (k : ℂ) - 1 ≠ 0 := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    intro h; have := congrArg Complex.re h; simp at this; linarith
  push_cast; field_simp [hk1, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end ReproducingFormula

end Lib.HilbertGalois.Carayol
