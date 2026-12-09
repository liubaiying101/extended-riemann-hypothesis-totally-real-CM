module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Lemma

/-!
# Evaluation of the 1D archimedean Fourier integral `xiIntegral`

Defines the analytically continued integrals `xiPlusCont`, `xiMinusCont`, `xiZeroCont`, and
`xiContinued`, and proves `xiIntegral_eq_xiContinued` via Fourier inversion / Schwinger
parametrization (`Shimura 1978 §3`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Lib.HilbertModularForms

/-- Analytic continuation of `xiIntegral k s y t` for `y > 0, t > 0` to `Re(s) > -1/2` via
one integration by parts of the confluent hypergeometric Laplace integral. -/
def xiPlusCont (k : ℤ) (s : ℂ) (y t : ℝ) : ℂ :=
  let lam : ℝ := 4 * Real.pi * t * y
  (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) / Complex.Gamma ((k : ℂ) + s) *
    ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
    Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) *
    (-(Complex.Gamma (s + 1))⁻¹ *
      ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ s *
          (((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) -
            ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) *
          Complex.exp (-(v : ℂ)))

/-- Analytic continuation of `xiIntegral k s y t` for `y > 0, t < 0` to `Re(s) > -1/2`. -/
def xiMinusCont (k : ℤ) (s : ℂ) (y t : ℝ) : ℂ :=
  let lam : ℝ := 4 * Real.pi * (-t) * y
  (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) /
    (Complex.Gamma ((k : ℂ) + s) * Complex.Gamma s) *
    ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
    Complex.exp ((-2 * Real.pi * (-t) * y : ℝ) : ℂ) *
    ∫ v in Ioi (0 : ℝ),
      (v : ℂ) ^ ((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(v : ℂ))

/-- Analytic continuation of `xiIntegral k s y 0` for `y > 0`, including the `k = 1` Hecke limit
`Γ(2s) / (Γ(1 + s) Γ(s)) → 1/2` at `s = 0`. -/
def xiZeroCont (k : ℤ) (s : ℂ) (y : ℝ) : ℂ :=
  open Classical in
  if k = 1 then
    (-2 * (Real.pi : ℂ) * Complex.I) * ((2 * y : ℝ) : ℂ) ^ (-2 * s) *
      if s = 0 then (1 / 2 : ℂ)
      else Complex.Gamma (2 * s) / (Complex.Gamma (1 + s) * Complex.Gamma s)
  else
    (-Complex.I) ^ k * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
      Complex.Gamma ((k : ℂ) + 2 * s - 1) / (Complex.Gamma ((k : ℂ) + s) * Complex.Gamma s)

/-- Full continuation of `xiIntegral k s y t` to `Re(s) > -1/2` for all `y ≠ 0` and `t ∈ ℝ`. -/
def xiContinued (k : ℤ) (s : ℂ) (y t : ℝ) : ℂ :=
  open Classical in
  if y = 0 then 0
  else if 0 < y then
    if t = 0 then xiZeroCont k s y
    else if 0 < t then xiPlusCont k s y t
    else xiMinusCont k s y t
  else
    (-1 : ℂ) ^ k *
      if t = 0 then xiZeroCont k s (-y)
      else if 0 < -t then xiPlusCont k s (-y) (-t)
      else xiMinusCont k s (-y) (-t)

section
open scoped FourierTransform RealInnerProductSpace

private lemma integrableOn_rpow_mul_exp_neg_mul {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-c * u)) (Ioi 0) := by
  have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hr)).comp_mul_left' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (h1.const_mul (c ^ (1 - r))).congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp only [Set.indicator_of_mem (mem_Ioi.mpr hu), Set.indicator_of_mem (mem_Ioi.mpr (mul_pos hc hu)), Real.mul_rpow hc.le hu.le, ← neg_mul]
    rw [show c ^ (1 - r) * (Real.exp (-c * u) * (c ^ (r - 1) * u ^ (r - 1))) = (c ^ (1 - r) * c ^ (r - 1)) * (u ^ (r - 1) * Real.exp (-c * u)) by ring,
      ← Real.rpow_add hc, show (1 - r) + (r - 1) = 0 by ring, Real.rpow_zero, one_mul]
  · simp [Set.indicator_of_notMem, hu, show ¬ (0 < c * u) from fun h ↦ hu (pos_of_mul_pos_right h hc.le)]
private lemma gamma_eq_int {w : ℂ} (hw : 0 < w.re) :
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (w - 1) * Complex.exp (-(v : ℂ)) = Complex.Gamma w := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [← Complex.ofReal_neg, Complex.ofReal_exp, mul_comm]
private lemma scale_kummer {c r : ℝ} (hc : 0 < c) (p q : ℂ) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (p - 1) * ((r + u : ℝ) : ℂ) ^ (q - 1) * Complex.exp (-(c : ℂ) * (u : ℂ)) =
      (c : ℂ) ^ (1 - p - q) * ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (p - 1) * ((c * r + v : ℝ) : ℂ) ^ (q - 1) * Complex.exp (-(v : ℂ)) := by
  have hsc := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (v : ℂ) ^ (p - 1) * ((c * r + v : ℝ) : ℂ) ^ (q - 1) * Complex.exp (-(v : ℂ))) 0 hc
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [mul_zero, real_smul, show ∫ u in Ioi (0 : ℝ), ((c * u : ℝ) : ℂ) ^ (p - 1) * ((c * r + c * u : ℝ) : ℂ) ^ (q - 1) *
      Complex.exp (-((c * u : ℝ) : ℂ)) = (c : ℂ) ^ (p + q - 2) * ∫ u in Ioi (0 : ℝ),
      (u : ℂ) ^ (p - 1) * ((r + u : ℝ) : ℂ) ^ (q - 1) * Complex.exp (-(c : ℂ) * (u : ℂ)) by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show ((c * r + c * u : ℝ) : ℂ) = (c : ℂ) * ((r + u : ℝ) : ℂ) by push_cast; ring,
      show ((c * u : ℝ) : ℂ) = (c : ℂ) * (u : ℂ) by push_cast; ring, ← neg_mul, Complex.ofReal_mul_cpow hc.le, Complex.ofReal_mul_cpow hc.le,
      show (c : ℂ) ^ (p + q - 2) = (c : ℂ) ^ (p - 1) * (c : ℂ) ^ (q - 1) by rw [← Complex.cpow_add _ _ hc0]; congr 1; ring]; ring] at hsc
  have h := congr_arg ((c : ℂ) ^ (-(p + q - 2)) * ·) hsc
  rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hc0, neg_add_cancel, Complex.cpow_zero, one_mul,
    Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hc0, show -(p + q - 2) + -1 = 1 - p - q by ring] at h; exact h

private lemma laplace_gamma_integral {w a : ℂ} (hw : 0 < w.re) (ha : 0 < a.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * Complex.exp (-a * (u : ℂ)) = Complex.Gamma w * a ^ (-w) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF1 : DifferentiableOn ℂ (fun z : ℂ ↦ ∫ u : ℝ, (u : ℂ) ^ (w - 1) * Complex.exp (-z * (u : ℂ)) ∂μ) {z : ℂ | 0 < z.re} := fun z₀ hz₀ ↦ by
    have hz₀' : 0 < z₀.re := hz₀; set δ : ℝ := z₀.re / 2; have hδ : 0 < δ := half_pos hz₀'
    have hbnd : ∀ᵐ (u : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ δ,
        ‖(u : ℂ) ^ (w - 1) * (Complex.exp (-z * (u : ℂ)) * -(u : ℂ))‖ ≤ u ^ ((w.re + 1) - 1) * Real.exp (-δ * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
      have hu' : 0 < u := mem_Ioi.mp hu
      have hre : δ < z.re := by linarith [(abs_lt.mp (lt_of_le_of_lt (by simpa [sub_re, dist_eq_norm] using Complex.abs_re_le_norm (z - z₀))
        (Metric.mem_ball.mp hz))).1, show z₀.re = 2 * δ by dsimp [δ]; ring]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu'.le, Complex.norm_cpow_eq_rpow_re_of_pos hu', Complex.norm_exp]
      simp only [sub_re, one_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, add_sub_cancel_right]
      rw [show u ^ (w.re - 1) * (Real.exp (-z.re * u) * u) = (u ^ (w.re - 1) * u) * Real.exp (-z.re * u) by ring, ← Real.rpow_add_one hu'.ne', sub_add_cancel]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg hu'.le _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z (u : ℝ) ↦ (u : ℂ) ^ (w - 1) * (Complex.exp (-z * (u : ℂ)) * -(u : ℂ)))
      (Metric.ball_mem_nhds z₀ hδ) (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      ((integrableOn_rpow_mul_exp_neg_mul hw hz₀').mono' (Measurable.aestronglyMeasurable (by fun_prop)) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]; simp [mul_re, sub_re])
      (Measurable.aestronglyMeasurable (by fun_prop)) hbnd (integrableOn_rpow_mul_exp_neg_mul (by linarith) hδ)
      (ae_of_all _ fun u z _ ↦ (by simpa using ((hasDerivAt_id z).neg.mul_const (u : ℂ)).cexp :
        HasDerivAt (fun z ↦ Complex.exp (-z * (u : ℂ))) (Complex.exp (-z * (u : ℂ)) * -(u : ℂ)) z).const_mul _)).2.differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (∫ u : ℝ, (u : ℂ) ^ (w - 1) * Complex.exp (-z * (u : ℂ)) ∂μ) = Complex.Gamma w * z ^ (-w) := by
    refine (tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hr ↦ ofReal_ne_one.mpr hr)⟩ :
      Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ))).frequently ((Eventually.filter_mono nhdsWithin_le_nhds ?_).frequently)
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    have hsc := scale_kummer (r := 0) hr w 1; simp only [sub_self, Complex.cpow_zero, mul_one, mul_zero, zero_add] at hsc
    rw [gamma_eq_int hw, show (1 : ℂ) - w - 1 = -w by ring, mul_comm] at hsc; exact hsc
  exact (hF1.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd (f := fun z : ℂ ↦ Complex.Gamma w * z ^ (-w))
      (fun z hz ↦ (((hasDerivAt_id z).cpow_const (Or.inl hz)).differentiableAt.const_mul _).differentiableWithinAt) hU)
    (convex_halfSpace_re_gt 0).isPreconnected (by show (0 : ℝ) < (1 : ℂ).re; simp) hfreq ha

private def gammaKern (w : ℂ) (y u : ℝ) : ℂ := if 0 < u then (u : ℂ) ^ (w - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * (u : ℂ)) else 0
private lemma integrable_gammaKern {w : ℂ} (hw : 0 < w.re) {y : ℝ} (hy : 0 < y) : Integrable (gammaKern w y) := by
  rw [show gammaKern w y = Set.indicator (Ioi 0) (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * (u : ℂ))) by
    ext u; simp [gammaKern, Set.indicator], integrable_indicator_iff measurableSet_Ioi]
  refine (integrableOn_rpow_mul_exp_neg_mul hw (mul_pos Real.two_pi_pos hy)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]; simp [mul_re, sub_re]
private lemma fourierInv_gammaKern {w : ℂ} (hw : 0 < w.re) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (gammaKern w y) x = Complex.Gamma w * ((2 * Real.pi : ℝ) : ℂ) ^ (-w) * ((y : ℂ) - Complex.I * (x : ℂ)) ^ (-w) := by
  rw [Real.fourierInv_eq', show (fun u : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪u, x⟫) * Complex.I) • gammaKern w y u) =
      Set.indicator (Ioi 0) (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) * Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * ((y : ℂ) - Complex.I * (x : ℂ))) * (u : ℂ))) by
    ext u; by_cases hu : 0 < u
    · simp only [Set.indicator_of_mem (mem_Ioi.mpr hu), gammaKern, hu, ↓reduceIte, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    · simp [gammaKern, Set.indicator_of_notMem, hu], integral_indicator measurableSet_Ioi,
    laplace_gamma_integral hw (by rw [show (((2 * Real.pi : ℝ) : ℂ) * ((y : ℂ) - Complex.I * (x : ℂ))).re = 2 * Real.pi * y by simp]; positivity),
    Complex.ofReal_mul_cpow Real.two_pi_pos.le, mul_assoc]
private def convKern (α β : ℂ) (y t : ℝ) : ℂ := ∫ u : ℝ, gammaKern α y u * gammaKern β y (u - t)
private lemma integrable_convKern_prod {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {y : ℝ} (hy : 0 < y) :
    Integrable (fun p : ℝ × ℝ ↦ gammaKern α y p.1 * gammaKern β y (p.1 - p.2)) (volume.prod volume) := by
  have hmg (w : ℂ) : Measurable (gammaKern w y) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ gammaKern α y p.1 * gammaKern β y (p.1 - p.2)) (volume.prod volume) :=
    (((hmg α).comp measurable_fst).mul ((hmg β).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun u ↦ by dsimp only; exact ((integrable_gammaKern hβ hy).comp_sub_left u).const_mul _, ?_⟩
  dsimp only; rw [show (fun u : ℝ ↦ ∫ t : ℝ, ‖gammaKern α y u * gammaKern β y (u - t)‖) = fun u : ℝ ↦ ‖gammaKern α y u‖ * ∫ w : ℝ, ‖gammaKern β y w‖ by
    ext u; simp_rw [norm_mul, integral_const_mul]; rw [integral_sub_left_eq_self (fun w : ℝ ↦ ‖gammaKern β y w‖) volume u]]
  exact (integrable_gammaKern hα hy).norm.mul_const _
private lemma continuous_convKern {α β : ℂ} (hα : 1 < α.re) (hβ : 0 < β.re) {y : ℝ} (hy : 0 < y) : Continuous (convKern α β y) := by
  have hcont : Continuous (gammaKern α y) := by
    rw [show gammaKern α y = fun u : ℝ ↦ ((max u 0 : ℝ) : ℂ) ^ (α - 1) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * (u : ℂ)) by
      ext u; by_cases hu : 0 < u
      · simp [gammaKern, hu, max_eq_left hu.le]
      · simp [gammaKern, hu, max_eq_right (le_of_not_gt hu), Complex.zero_cpow (fun h : α - 1 = 0 ↦ by have := congr_arg Complex.re h; simp at this; linarith)]]
    exact ((Complex.continuous_ofReal_cpow_const (by simp; linarith)).comp (continuous_id.max continuous_const)).mul (by fun_prop)
  set r := α.re - 1; set c := 2 * Real.pi * y; have hr : 0 < r := sub_pos.mpr hα; have hc : 0 < c := mul_pos Real.two_pi_pos hy
  have hM : ∀ u : ℝ, ‖gammaKern α y u‖ ≤ (r / c) ^ r := fun u ↦ by
    by_cases hu : 0 < u
    · have h0 : c * u / r ≤ Real.exp (c * u / r) := by linarith [Real.add_one_le_exp (c * u / r)]
      have h1 : (c * u / r) ^ r ≤ Real.exp (c * u) :=
        (Real.rpow_le_rpow (by positivity) h0 hr.le).trans_eq (by rw [← Real.exp_mul, div_mul_cancel₀ _ hr.ne'])
      rw [Real.div_rpow (by positivity) hr.le, Real.mul_rpow hc.le hu.le, div_le_iff₀ (by positivity)] at h1
      simp only [gammaKern, hu, ↓reduceIte, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp, sub_re, one_re, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      rw [Real.div_rpow hr.le hc.le, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
    · simp only [gammaKern, hu, ↓reduceIte, norm_zero]; positivity
  rw [show convKern α β y = fun t : ℝ ↦ ∫ w : ℝ, gammaKern α y (w + t) * gammaKern β y w by
    ext t; simpa [convKern] using (integral_add_right_eq_self (fun u : ℝ ↦ gammaKern α y u * gammaKern β y (u - t)) t).symm]
  exact continuous_of_dominated
    (fun t ↦ (hcont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul (integrable_gammaKern hβ hy).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun w ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    ((integrable_gammaKern hβ hy).norm.const_mul ((r / c) ^ r)) (ae_of_all _ fun w ↦ (hcont.comp (continuous_const.add continuous_id)).mul continuous_const)
private lemma fourierInv_convKern {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (convKern α β y) x = 𝓕⁻ (gammaKern α y) x * 𝓕⁻ (gammaKern β y) (-x) := by
  set e : ℝ → ℂ := fun t ↦ Complex.exp (↑(2 * Real.pi * ⟪t, x⟫) * Complex.I)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ e p.2 * (gammaKern α y p.1 * gammaKern β y (p.1 - p.2))) (volume.prod volume) :=
    (integrable_convKern_prod hα hβ hy).norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (integrable_convKern_prod hα hβ hy).aestronglyMeasurable) (ae_of_all _ fun p ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [Real.fourierInv_eq']
  calc ∫ t : ℝ, e t • convKern α β y t
      = ∫ t : ℝ, ∫ u : ℝ, e t * (gammaKern α y u * gammaKern β y (u - t)) := by simp_rw [smul_eq_mul, convKern, ← integral_const_mul]
    _ = ∫ u : ℝ, ∫ t : ℝ, e t * (gammaKern α y u * gammaKern β y (u - t)) := (integral_integral_swap hprod).symm
    _ = ∫ u : ℝ, e u * gammaKern α y u * 𝓕⁻ (gammaKern β y) (-x) := by
        congr 1; ext u; rw [← integral_sub_left_eq_self (fun t : ℝ ↦ e t * (gammaKern α y u * gammaKern β y (u - t))) volume u]
        simp_rw [sub_sub_cancel]; rw [Real.fourierInv_eq', ← integral_const_mul]; congr 1; ext w
        rw [show e (u - w) = e u * Complex.exp (↑(2 * Real.pi * ⟪w, -x⟫) * Complex.I) by
          simp only [e, RCLike.inner_apply, conj_trivial, ← Complex.exp_add]; congr 1; push_cast; ring, smul_eq_mul]; ring
    _ = 𝓕⁻ (gammaKern α y) x * 𝓕⁻ (gammaKern β y) (-x) := by rw [integral_mul_const, Real.fourierInv_eq' (gammaKern α y)]; simp_rw [smul_eq_mul, e]

private lemma xiIntegral_eq_convKern {k : ℤ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (t : ℝ)
    {s : ℂ} (hs : 0 < s.re) (hks : 1 < (k : ℝ) + 2 * s.re) :
    xiIntegral k s y t = (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) /
        (Complex.Gamma ((k : ℂ) + s) * Complex.Gamma s) * convKern ((k : ℂ) + s) s y t := by
  set α : ℂ := (k : ℂ) + s; set P : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hα : 1 < α.re := by simp only [α, add_re, intCast_re]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hα0 : 0 < α.re := by linarith
  set C : ℂ := (-Complex.I) ^ k * P ^ ((k : ℂ) + 2 * s) / (Complex.Gamma α * Complex.Gamma s)
  have hΓα := Complex.Gamma_ne_zero_of_re_pos hα0; have hΓs := Complex.Gamma_ne_zero_of_re_pos hs; have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have hF_eq : ∀ x : ℝ, C * 𝓕⁻ (convKern α s y) x = ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-k) * (((x ^ (2 : ℕ) + y ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) := fun x ↦ by
    set z₁ : ℂ := (y : ℂ) - Complex.I * (x : ℂ); set z₂ : ℂ := (y : ℂ) + Complex.I * (x : ℂ)
    have hz₁_re : 0 < z₁.re := by simp [z₁, hy]
    have harg : z₁.arg + z₂.arg ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₁_re))).1, (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < z₂.re by simp [z₂, hy])))).1],
       by linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₁_re))).2, (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < z₂.re by simp [z₂, hy])))).2]⟩
    rw [fourierInv_convKern hα0 hs hy x, fourierInv_gammaKern hα0 hy x, fourierInv_gammaKern hs hy (-x),
      show (x : ℂ) + (y : ℂ) * Complex.I = Complex.I * z₁ by linear_combination (x : ℂ) * Complex.I_sq, mul_zpow,
      show Complex.I ^ (-k) = (-Complex.I) ^ k by rw [zpow_neg, ← inv_zpow, Complex.inv_I],
      show ((x ^ (2 : ℕ) + y ^ (2 : ℕ) : ℝ) : ℂ) = z₁ * z₂ by push_cast; linear_combination (x : ℂ) ^ 2 * Complex.I_sq, Complex.mul_cpow harg (-s),
      show (-Complex.I) ^ k * z₁ ^ (-k) * (z₁ ^ (-s) * z₂ ^ (-s)) = (-Complex.I) ^ k * (z₁ ^ (-k) * z₁ ^ (-s)) * z₂ ^ (-s) by ring,
      ← Complex.cpow_intCast z₁, ← Complex.cpow_add _ _ (fun h ↦ by rw [h, zero_re] at hz₁_re; exact lt_irrefl 0 hz₁_re),
      show ((-k : ℤ) : ℂ) + -s = -α by simp only [α]; push_cast; ring]
    simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, C, P]
    have hP1 : ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * (((2 * Real.pi : ℝ) : ℂ) ^ (-α) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s)) = 1 := by
      rw [← Complex.cpow_add _ _ hP, ← Complex.cpow_add _ _ hP, show (k : ℂ) + 2 * s + (-α + -s) = 0 by simp only [α]; ring, Complex.cpow_zero]
    field_simp [hΓα, hΓs]; linear_combination z₁ ^ (-α) * z₂ ^ (-s) * hP1
  have hIntX : Integrable (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-k) * (((x ^ (2 : ℕ) + y ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s))) := by
    set p : ℝ := (k : ℝ) + 2 * s.re
    refine (((integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := p) (by simpa [p] using hks)).comp_mul_left' (inv_ne_zero hy.ne')).const_mul (y ^ (-p))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (2 : ℕ) = x ^ (2 : ℕ) + y ^ (2 : ℕ) := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
    rw [← hsq, norm_eisTerm_factor_eq (fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith)]; refine le_of_eq ?_
    rw [show -(2 * s.re + (k : ℝ)) = -p by simp [p]; ring,
      show ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (-p) = (‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (2 : ℕ)) ^ (-p / 2) by rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring,
      hsq, show y ^ (-p) = (y ^ (2 : ℕ)) ^ (-p / 2) by rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; ring, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; simp only [Real.norm_eq_abs, sq_abs]; field_simp; ring
  have hCne : C ≠ 0 := div_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) (by rw [Complex.cpow_def_of_ne_zero hP]; exact Complex.exp_ne_zero _)) (mul_ne_zero hΓα hΓs)
  have hIntInv : Integrable (𝓕⁻ (convKern α s y)) := (hIntX.const_mul C⁻¹).congr (ae_of_all _ fun x ↦ by dsimp only; rw [← hF_eq x, inv_mul_cancel_left₀ hCne])
  rw [← congr_fun ((continuous_convKern hα hs hy).fourier_fourierInv_eq (integrable_convKern_prod hα0 hs hy).swap.integral_prod_left
    (by simpa [Real.fourierInv_eq_fourier_neg] using hIntInv.comp_neg)) t, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, xiIntegral]
  congr 1; ext x; simp only [smul_eq_mul]; rw [mul_left_comm, hF_eq x, mul_comm]; congr 2; push_cast; ring

private lemma ibp_kummer_integral {lam : ℝ} (hlam : 0 < lam) {α β : ℂ} (hβ : 0 < β.re) :
    (Complex.Gamma β)⁻¹ * ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (β - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 1) * Complex.exp (-(v : ℂ)) =
    -(Complex.Gamma (β + 1))⁻¹ * ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ β * ((α - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 2) - ((lam + v : ℝ) : ℂ) ^ (α - 1)) * Complex.exp (-(v : ℂ)) := by
  have hlv : ∀ (r : ℝ) {v : ℝ}, 1 ≤ v → (lam + v) ^ r ≤ (lam + 1) ^ max r 0 * v ^ max r 0 := fun r {v} hv1 ↦ by
    have h2 := Real.rpow_le_rpow (z := max r 0) (by linarith) (show lam + v ≤ (lam + 1) * v by nlinarith) (le_max_right _ _)
    rw [Real.mul_rpow (by linarith) (by linarith)] at h2; exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans h2
  have hint : ∀ {p : ℂ}, 0 < p.re → ∀ q : ℂ, IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (p - 1) * ((lam + v : ℝ) : ℂ) ^ q * Complex.exp (-(v : ℂ))) (Ioi 0) := fun {p} hp q ↦ by
    set C₁ := max (lam ^ q.re) ((lam + 1) ^ q.re); set C₂ := (lam + 1) ^ max q.re 0
    refine (((Real.GammaIntegral_convergent hp).const_mul C₁).add
      ((Real.GammaIntegral_convergent (s := p.re + max q.re 0) (by linarith [le_max_right q.re 0])).const_mul C₂)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := mem_Ioi.mp hv
    have hbd : (lam + v) ^ q.re ≤ C₁ + C₂ * v ^ max q.re 0 := by
      rcases le_or_gt v 1 with h1 | h1
      · rcases le_or_gt q.re 0 with hq | hq
        · linarith [(Real.rpow_le_rpow_of_nonpos hlam (show lam ≤ lam + v by linarith) hq).trans (le_max_left (lam ^ q.re) ((lam + 1) ^ q.re)), mul_nonneg (show 0 ≤ C₂ by positivity) (Real.rpow_nonneg hv'.le (max q.re 0))]
        · linarith [(Real.rpow_le_rpow (by linarith) (show lam + v ≤ lam + 1 by linarith) hq.le).trans (le_max_right (lam ^ q.re) ((lam + 1) ^ q.re)), mul_nonneg (show 0 ≤ C₂ by positivity) (Real.rpow_nonneg hv'.le (max q.re 0))]
      · linarith [hlv q.re h1.le, (Real.rpow_nonneg hlam.le q.re).trans (le_max_left (lam ^ q.re) ((lam + 1) ^ q.re))]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv', Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < lam + v), Complex.norm_exp]; simp only [sub_re, one_re, neg_re, ofReal_re]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hv'.le _)) (Real.exp_pos _).le).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [show p.re + max q.re 0 - 1 = (p.re - 1) + max q.re 0 by ring, Real.rpow_add hv']; ring
  let G : ℝ → ℂ := fun v ↦ (v : ℂ) ^ β * ((lam + v : ℝ) : ℂ) ^ (α - 1) * Complex.exp (-(v : ℂ))
  let G₁ : ℝ → ℂ := fun v ↦ β * ((v : ℂ) ^ (β - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 1) * Complex.exp (-(v : ℂ)))
  let G₂ : ℝ → ℂ := fun v ↦ (v : ℂ) ^ β * ((α - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 2) - ((lam + v : ℝ) : ℂ) ^ (α - 1)) * Complex.exp (-(v : ℂ))
  have hG_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt G (G₁ v + G₂ v) v := fun v hv ↦ by
    have hv' : 0 < v := mem_Ioi.mp hv
    have d1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ β) (β * (v : ℂ) ^ (β - 1)) v := by simpa using ((hasDerivAt_id (v : ℂ)).cpow_const (ofReal_mem_slitPlane.2 hv')).comp_ofReal
    have d2 : HasDerivAt (fun x : ℝ ↦ ((lam + x : ℝ) : ℂ) ^ (α - 1)) ((α - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 2)) v := by
      simpa [Function.comp_def, sub_sub, one_add_one_eq_two] using
        (((hasDerivAt_id ((lam + v : ℝ) : ℂ)).cpow_const (c := α - 1) (ofReal_mem_slitPlane.2 (by linarith : 0 < lam + v))).comp_ofReal).scomp v (show HasDerivAt (fun x : ℝ ↦ lam + x) 1 v from (hasDerivAt_id v).const_add lam)
    have d3 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) (-Complex.exp (-(v : ℂ))) v := by simpa using ((hasDerivAt_id v).ofReal_comp.neg).cexp
    convert ((d1.mul d2).mul d3) using 1; simp only [Pi.mul_apply, G₁, G₂]; ring
  have hG1_int : IntegrableOn G₁ (Ioi 0) := (hint hβ (α - 1)).const_mul β
  have hG2_int : IntegrableOn G₂ (Ioi 0) := by
    have hβ1 : 0 < (β + 1).re := by simp; linarith
    rw [show G₂ = fun v : ℝ ↦ (α - 1) * ((v : ℂ) ^ ((β + 1) - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 2) * Complex.exp (-(v : ℂ))) - ((v : ℂ) ^ ((β + 1) - 1) * ((lam + v : ℝ) : ℂ) ^ (α - 1) * Complex.exp (-(v : ℂ))) by ext v; simp only [G₂, add_sub_cancel_right]; ring]
    exact ((hint hβ1 (α - 2)).const_mul (α - 1)).sub (hint hβ1 (α - 1))
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    set r := max (α.re - 1) 0; rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa [neg_one_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β.re + r) 1 zero_lt_one).const_mul ((lam + 1) ^ r))
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with v hv
    have hv1 : 1 < v := mem_Ioi.mp hv; have hv0 : 0 < v := zero_lt_one.trans hv1
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < lam + v), Complex.norm_exp]; simp only [sub_re, one_re, neg_re, ofReal_re]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlv (α.re - 1) hv1.le) (Real.rpow_nonneg hv0.le _)) (Real.exp_pos _).le).trans_eq ?_; rw [Real.rpow_add hv0]; ring
  have hftc : ∫ v in Ioi (0 : ℝ), (G₁ v + G₂ v) = 0 - G 0 := integral_Ioi_of_hasDerivAt_of_tendsto
    ((((Complex.continuous_ofReal_cpow_const hβ).continuousAt.mul ((continuousAt_cpow_const (by simpa using ofReal_mem_slitPlane.2 hlam)).comp
      (by fun_prop : ContinuousAt (fun v : ℝ ↦ ((lam + v : ℝ) : ℂ)) 0))).mul (by fun_prop)).continuousWithinAt) hG_deriv (hG1_int.add hG2_int) hG_lim
  rw [show G 0 = 0 by simp [G, Complex.zero_cpow (fun h : β = 0 ↦ by rw [h, zero_re] at hβ; exact lt_irrefl 0 hβ)], sub_zero, integral_add hG1_int hG2_int] at hftc
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, mul_comm β _, mul_assoc, ← integral_const_mul]
  change (Complex.Gamma (β + 1))⁻¹ * ∫ v in Ioi (0 : ℝ), G₁ v = _; rw [eq_neg_of_add_eq_zero_left hftc]; simp only [G₂]; ring

private lemma convKern_neg_eq {p q : ℂ} {y r : ℝ} (hy : 0 < y) (hr : 0 ≤ r) :
    convKern p q y (-r) = ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - p - q) * Complex.exp ((-2 * Real.pi * r * y : ℝ) : ℂ) *
      ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (p - 1) * ((4 * Real.pi * r * y + v : ℝ) : ℂ) ^ (q - 1) * Complex.exp (-(v : ℂ)) := by
  rw [convKern, show (fun u : ℝ ↦ gammaKern p y u * gammaKern q y (u - -r)) = Set.indicator (Ioi 0) (fun u : ℝ ↦
      Complex.exp ((-2 * Real.pi * r * y : ℝ) : ℂ) * ((u : ℂ) ^ (p - 1) * ((r + u : ℝ) : ℂ) ^ (q - 1) * Complex.exp (-((4 * Real.pi * y : ℝ) : ℂ) * (u : ℂ)))) by
    ext u; by_cases hu : 0 < u
    · have hur : 0 < r + u := by linarith
      simp only [Set.indicator_of_mem (mem_Ioi.mpr hu), gammaKern, hu, sub_neg_eq_add, add_comm u r, hur, ↓reduceIte]
      have hexp : Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * (u : ℂ)) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * ((r + u : ℝ) : ℂ)) =
          Complex.exp ((-2 * Real.pi * r * y : ℝ) : ℂ) * Complex.exp (-((4 * Real.pi * y : ℝ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (u : ℂ) ^ (p - 1) * ((r + u : ℝ) : ℂ) ^ (q - 1) * hexp
    · simp [gammaKern, Set.indicator_of_notMem, hu], integral_indicator measurableSet_Ioi, integral_const_mul,
    scale_kummer (c := 4 * Real.pi * y) (r := r) (by positivity) p q, show 4 * Real.pi * y * r = 4 * Real.pi * r * y by ring]; ring

private lemma xiIntegral_eq_xiContinued_pos {k : ℤ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (t : ℝ)
    {s : ℂ} (hs : 0 < s.re) (hks : 1 < (k : ℝ) + 2 * s.re) : xiIntegral k s y t = xiContinued k s y t := by
  rw [xiIntegral_eq_convKern hk hy t hs hks]; simp only [xiContinued, hy.ne', hy, ↓reduceIte]
  set α : ℂ := (k : ℂ) + s; set P : ℂ := ((2 * Real.pi : ℝ) : ℂ); set A : ℂ := ((4 * Real.pi * y : ℝ) : ℂ)
  by_cases ht0 : t = 0
  · subst ht0; simp only [↓reduceIte, xiZeroCont]
    have hconv0 : convKern α s y 0 = Complex.Gamma ((k : ℂ) + 2 * s - 1) * A ^ (1 - (k : ℂ) - 2 * s) := by
      have h := convKern_neg_eq (p := α) (q := s) hy (le_refl (0 : ℝ)); simp only [neg_zero, mul_zero, zero_mul, zero_add, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
      rw [h, show ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (α - 1) * (v : ℂ) ^ (s - 1) * Complex.exp (-(v : ℂ)) = Complex.Gamma ((k : ℂ) + 2 * s - 1) by
          rw [← gamma_eq_int (w := (k : ℂ) + 2 * s - 1) (by simp; linarith)]
          exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hv).ne')]; congr 2; simp only [α]; ring,
        show 1 - α - s = 1 - (k : ℂ) - 2 * s by simp only [α]; ring]; ring
    have hPA : P ^ ((k : ℂ) + 2 * s) * A ^ (1 - (k : ℂ) - 2 * s) = (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) := by
      rw [show A = P * ((2 * y : ℝ) : ℂ) by simp only [A, P]; push_cast; ring, Complex.ofReal_mul_cpow Real.two_pi_pos.le,
        ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'), show (k : ℂ) + 2 * s + (1 - (k : ℂ) - 2 * s) = 1 by ring, Complex.cpow_one]; push_cast; rfl
    rw [show (-Complex.I) ^ k * P ^ ((k : ℂ) + 2 * s) / (Complex.Gamma α * Complex.Gamma s) * convKern α s y 0 =
        (-Complex.I) ^ k * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) * Complex.Gamma ((k : ℂ) + 2 * s - 1) / (Complex.Gamma α * Complex.Gamma s) by
      rw [hconv0]; linear_combination (-Complex.I) ^ k * Complex.Gamma ((k : ℂ) + 2 * s - 1) / (Complex.Gamma α * Complex.Gamma s) * hPA]
    split_ifs with hk1 hs0
    · exact absurd (hs0 ▸ hs) (by simp)
    · subst hk1; simp only [α, Int.cast_one, zpow_one, add_sub_cancel_left]; rw [show (1 : ℂ) - 1 - 2 * s = -2 * s by ring]; ring
    · rfl
  · by_cases htpos : 0 < t
    · simp only [ht0, htpos, ↓reduceIte, xiPlusCont]
      rw [show convKern α s y t = convKern s α y (-t) by simpa [convKern, sub_neg_eq_add, mul_comm] using
          (integral_add_right_eq_self (fun u : ℝ ↦ gammaKern α y u * gammaKern s y (u - t)) t).symm,
        convKern_neg_eq hy htpos.le, show 1 - s - α = 1 - (k : ℂ) - 2 * s by simp only [α]; ring]
      linear_combination (-Complex.I) ^ k * P ^ ((k : ℂ) + 2 * s) / Complex.Gamma α * A ^ (1 - (k : ℂ) - 2 * s) *
        Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) * ibp_kummer_integral (lam := 4 * Real.pi * t * y) (by positivity) (α := α) hs
    · simp only [ht0, htpos, ↓reduceIte, xiMinusCont]
      have h := convKern_neg_eq (p := α) (q := s) hy (neg_nonneg.mpr (le_of_not_gt htpos))
      rw [neg_neg, show 1 - α - s = 1 - (k : ℂ) - 2 * s by simp only [α]; ring] at h; rw [h]; ring
end

/-- Agreement of `xiIntegral` with its continued confluent hypergeometric form for `Re(s) > 0`
and `Re(2s + k) > 1`. -/
theorem xiIntegral_eq_xiContinued {k : ℤ} (hk : 1 ≤ k) {y : ℝ} (hy : y ≠ 0) (t : ℝ)
    {s : ℂ} (hs : 0 < s.re) (hks : 1 < (k : ℝ) + 2 * s.re) :
    xiIntegral k s y t = xiContinued k s y t := by
  rcases lt_or_gt_of_ne hy with hyneg | hypos
  · have hpos : 0 < -y := neg_pos.mpr hyneg
    rw [show xiIntegral k s y t = (-1 : ℂ) ^ k * xiIntegral k s (-y) (-t) by
        rw [xiIntegral, xiIntegral, ← integral_const_mul, ← integral_neg_eq_self]; congr 1; ext x
        rw [show ((-x : ℝ) : ℂ) + (y : ℂ) * Complex.I = -((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          neg_eq_neg_one_mul, mul_zpow, show (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one],
          neg_sq, show y ^ (2 : ℕ) = (-y) ^ (2 : ℕ) by ring,
          show -2 * Real.pi * Complex.I * (t : ℂ) * ((-x : ℝ) : ℂ) = -2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]; ring,
      xiIntegral_eq_xiContinued_pos hk hpos (-t) hs hks]
    simp only [xiContinued, hy, not_lt.mpr hyneg.le, hpos, neg_eq_zero, ↓reduceIte]
  · exact xiIntegral_eq_xiContinued_pos hk hypos t hs hks

end Lib.HilbertModularForms
