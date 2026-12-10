module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cayley Transform, Upper Half-Plane Measure Bridge, and Unit-Ball Polar Integrals

Provides the measure-theoretic infrastructure for 1D Bergman kernels and orbital integrals on `ℍ`:
* `integrable_uhp_iff_integrableOn`, `integral_uhp_eq_setIntegral`: translating between the
  invariant measure `dx dy / y²` on `UpperHalfPlane` and Lebesgue measure on `{z : ℂ | 0 < z.im}`.
* `cayleyToUHP`, `uhpToCayley`: Cayley transform `𝔻 ≃ ℍ` centered at `z₀ : ℍ`, with Jacobian
  and integral bridges `integrable_uhp_iff_ball_cayley`, `integral_uhp_eq_ball_cayley`.
* Polar-coordinate integration on `Metric.ball (0 : ℂ) 1` and exact radial Beta integrals
  `∫ r in 0..1, r * (1 - r^2)^a = 1 / (2 * (a + 1))` for `a > -1`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane
open scoped ComplexConjugate NNReal ENNReal UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section MeasureBridge

private def uhpDensity (z : UpperHalfPlane) : ℝ≥0 :=
  ⟨z.im⁻¹ ^ 2, by positivity⟩

private lemma measurable_uhpDensity : Measurable uhpDensity :=
  ((UpperHalfPlane.continuous_im.inv₀ UpperHalfPlane.im_ne_zero).pow 2).subtype_mk _ |>.measurable

private lemma uhp_volume_eq :
    (volume : Measure UpperHalfPlane) =
      (volume.comap UpperHalfPlane.coe).withDensity (fun z ↦ (uhpDensity z : ℝ≥0∞)) := by
  rw [UpperHalfPlane.volume_def]
  exact congrArg (Measure.withDensity _)
    (funext fun z ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (by simp [uhpDensity, one_div])))

private lemma range_uhp_coe : Set.range UpperHalfPlane.coe = {z : ℂ | 0 < z.im} := by
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.im_pos, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

private lemma measurePreserving_uhp_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict {z : ℂ | 0 < z.im}) := by
  rw [← range_uhp_coe]
  exact ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩

lemma integrable_uhp_iff_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : UpperHalfPlane → E} :
    Integrable h ↔
      IntegrableOn (fun z : ℂ ↦ (z.im⁻¹ ^ 2 : ℝ) • h (UpperHalfPlane.ofComplex z))
        {z : ℂ | 0 < z.im} := by
  rw [uhp_volume_eq, integrable_withDensity_iff_integrable_smul measurable_uhpDensity]
  simp only [IntegrableOn]
  rw [← (measurePreserving_uhp_coe.integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe
    (g := fun z : ℂ ↦ (z.im⁻¹ ^ 2 : ℝ) • h (UpperHalfPlane.ofComplex z)))]
  refine integrable_congr (ae_of_all _ fun w ↦ ?_)
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, uhpDensity]; rfl

lemma integral_uhp_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : UpperHalfPlane → E} :
    ∫ w : UpperHalfPlane, h w =
      ∫ z in {z : ℂ | 0 < z.im}, (z.im⁻¹ ^ 2 : ℝ) • h (UpperHalfPlane.ofComplex z) := by
  rw [uhp_volume_eq, integral_withDensity_eq_integral_smul measurable_uhpDensity,
    ← measurePreserving_uhp_coe.integral_comp UpperHalfPlane.measurableEmbedding_coe
      (fun z : ℂ ↦ (z.im⁻¹ ^ 2 : ℝ) • h (UpperHalfPlane.ofComplex z))]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [UpperHalfPlane.ofComplex_apply, uhpDensity]; rfl

end MeasureBridge

section CayleyTransform

/-- Cayley transform `𝔻 → ℍ` centered at `z₀ : ℍ`, mapping `0 ↦ z₀`. -/
def cayleyToUHP (z₀ : UpperHalfPlane) (u : ℂ) : ℂ :=
  ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * u) / (1 - u)

/-- Inverse Cayley transform `ℍ → 𝔻` centered at `z₀ : ℍ`, mapping `z₀ ↦ 0`. -/
def uhpToCayley (z₀ : UpperHalfPlane) (z : ℂ) : ℂ :=
  (z - (z₀ : ℂ)) / (z - starRingEnd ℂ (z₀ : ℂ))

lemma one_sub_ne_zero_of_mem_ball {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (1 : ℂ) - u ≠ 0 := by
  intro h; rw [← sub_eq_zero.mp h, Metric.mem_ball, dist_zero_right, norm_one] at hu
  exact lt_irrefl 1 hu

private lemma sub_conj_self_eq (w : ℂ) : w - starRingEnd ℂ w = 2 * Complex.I * w.im := by
  apply Complex.ext <;> simp; ring

private lemma z₀_sub_conj_ne_zero (z₀ : UpperHalfPlane) :
    (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := by
  rw [sub_conj_self_eq]; exact mul_ne_zero (by simp) (Complex.ofReal_ne_zero.mpr z₀.im_pos.ne')

lemma im_cayleyToUHP (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (cayleyToUHP z₀ u).im = z₀.im * (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  have h1u : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball hu
  have h1u' : 1 - starRingEnd ℂ u ≠ 0 := by
    simpa only [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr h1u
  have hkey : cayleyToUHP z₀ u - starRingEnd ℂ (cayleyToUHP z₀ u) =
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) * (1 - u * starRingEnd ℂ u) /
        ((1 - u) * (1 - starRingEnd ℂ u)) := by
    simp only [cayleyToUHP, map_div₀, map_sub, map_mul, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    field_simp [h1u, h1u']; ring
  have hmul_conj (w : ℂ) : w * starRingEnd ℂ w = (‖w‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have him_eq : 2 * Complex.I * ((cayleyToUHP z₀ u).im : ℂ) =
      2 * Complex.I * (z₀.im : ℂ) * (1 - (‖u‖ ^ 2 : ℝ)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sub_conj_self_eq, hkey, sub_conj_self_eq (z₀ : ℂ), UpperHalfPlane.coe_im, hmul_conj u]
    have h1uc : (1 - u) * (1 - starRingEnd ℂ u) = (‖1 - u‖ ^ 2 : ℝ) := by
      rw [← hmul_conj (1 - u)]; simp
    rw [h1uc]
  exact Complex.ofReal_injective <| mul_left_cancel₀ (by simp : (2 * Complex.I) ≠ 0) <| by
    convert him_eq using 1; push_cast; ring

lemma cayleyToUHP_im_pos (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cayleyToUHP z₀ u).im := by
  rw [im_cayleyToUHP z₀ hu]
  have hnorm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  exact div_pos (mul_pos z₀.im_pos (sub_pos.mpr (by nlinarith [norm_nonneg u])))
    (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hu)))

def cayleyToUHPMk (z₀ : UpperHalfPlane) (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    UpperHalfPlane := ⟨cayleyToUHP z₀ u, cayleyToUHP_im_pos z₀ hu⟩

@[simp]
lemma coe_cayleyToUHPMk (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (cayleyToUHPMk z₀ u hu : ℂ) = cayleyToUHP z₀ u := rfl

@[simp]
lemma ofComplex_cayleyToUHP (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    UpperHalfPlane.ofComplex (cayleyToUHP z₀ u) = cayleyToUHPMk z₀ u hu :=
  UpperHalfPlane.ofComplex_apply_of_im_pos (cayleyToUHP_im_pos z₀ hu)

lemma cayleyToUHP_sub_conj_z₀ (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    (z₀ : ℂ) - starRingEnd ℂ (cayleyToUHP z₀ u) =
      (2 * Complex.I * z₀.im) / (1 - starRingEnd ℂ u) := by
  have h1u : 1 - starRingEnd ℂ u ≠ 0 := by
    simpa only [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr (one_sub_ne_zero_of_mem_ball hu)
  simp only [cayleyToUHP, map_div₀, map_sub, map_mul, map_one,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h2im : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) = 2 * Complex.I * z₀.im := by
    rw [sub_conj_self_eq, UpperHalfPlane.coe_im]
  field_simp [h1u]; rw [← h2im]; ring

lemma cayleyToUHP_uhpToCayley (z₀ : UpperHalfPlane) {z : ℂ} (_ : 0 < z.im) :
    uhpToCayley z₀ z ∈ Metric.ball (0 : ℂ) 1 ∧ cayleyToUHP z₀ (uhpToCayley z₀ z) = z := by
  have hz_ne : z - starRingEnd ℂ (z₀ : ℂ) ≠ 0 := by
    intro h; have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im,
      UpperHalfPlane.coe_im] at him
    linarith [z₀.im_pos]
  have hnorm_lt : ‖z - (z₀ : ℂ)‖ < ‖z - starRingEnd ℂ (z₀ : ℂ)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [z₀.im_pos]
  have hball : uhpToCayley z₀ z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, uhpToCayley, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hz_ne)).mpr hnorm_lt
  refine ⟨hball, ?_⟩
  have h1u_eq : 1 - uhpToCayley z₀ z =
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (z - starRingEnd ℂ (z₀ : ℂ)) := by
    rw [uhpToCayley]; field_simp [hz_ne]; ring
  rw [cayleyToUHP, h1u_eq, uhpToCayley]; field_simp [hz_ne, z₀_sub_conj_ne_zero z₀]; ring

lemma uhpToCayley_cayleyToUHP (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    uhpToCayley z₀ (cayleyToUHP z₀ u) = u := by
  have h1u := one_sub_ne_zero_of_mem_ball hu
  have hden : cayleyToUHP z₀ u - starRingEnd ℂ (z₀ : ℂ) =
      ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ)) / (1 - u) := by
    rw [cayleyToUHP]; field_simp [h1u]; ring
  rw [uhpToCayley, hden, cayleyToUHP]; field_simp [h1u, z₀_sub_conj_ne_zero z₀]; ring

lemma cayleyToUHP_injOn (z₀ : UpperHalfPlane) :
    Set.InjOn (cayleyToUHP z₀) (Metric.ball (0 : ℂ) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
  calc u₁ = uhpToCayley z₀ (cayleyToUHP z₀ u₁) := (uhpToCayley_cayleyToUHP z₀ hu₁).symm
    _ = uhpToCayley z₀ (cayleyToUHP z₀ u₂) := by rw [h]
    _ = u₂ := uhpToCayley_cayleyToUHP z₀ hu₂

lemma cayleyToUHP_image_ball (z₀ : UpperHalfPlane) :
    cayleyToUHP z₀ '' Metric.ball (0 : ℂ) 1 = {z : ℂ | 0 < z.im} := by
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu, hz⟩ ↦ hz ▸ cayleyToUHP_im_pos z₀ hu, fun hz ↦ ?_⟩
  obtain ⟨hball, heq⟩ := cayleyToUHP_uhpToCayley z₀ hz
  exact ⟨uhpToCayley z₀ z, hball, heq⟩

lemma hasDerivAt_cayleyToUHP (z₀ : UpperHalfPlane) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (cayleyToUHP z₀) ((2 * Complex.I * z₀.im) / (1 - u) ^ 2) u := by
  have h1u : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball hu
  have hnum : HasDerivAt (fun x ↦ (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * x)
      (-starRingEnd ℂ (z₀ : ℂ)) u := by
    simpa using (hasDerivAt_const u (z₀ : ℂ)).fun_sub ((hasDerivAt_id u).const_mul _)
  have hden : HasDerivAt (fun x ↦ (1 : ℂ) - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℂ)).fun_sub (hasDerivAt_id u)
  have hfun : cayleyToUHP z₀ = fun x ↦ ((z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) * x) / (1 - x) := rfl
  rw [hfun]
  convert hnum.fun_div hden h1u using 1
  have h2im : (z₀ : ℂ) - starRingEnd ℂ (z₀ : ℂ) = 2 * Complex.I * z₀.im := by
    rw [sub_conj_self_eq, UpperHalfPlane.coe_im]
  rw [← h2im]; ring

private noncomputable def cayleyFDeriv (z₀ : UpperHalfPlane) (u : ℂ) : ℂ →L[ℝ] ℂ :=
  (((2 * Complex.I * z₀.im) / (1 - u) ^ 2) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ

private lemma hasFDerivWithinAt_cayleyToUHP (z₀ : UpperHalfPlane) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivWithinAt (cayleyToUHP z₀) (cayleyFDeriv z₀ u) (Metric.ball (0 : ℂ) 1) u := by
  have h := (hasDerivAt_cayleyToUHP z₀ hu).hasFDerivAt.restrictScalars ℝ
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_) |>.hasFDerivWithinAt
  simp [cayleyFDeriv, smul_eq_mul, mul_comm]

private lemma abs_det_cayleyFDeriv (z₀ : UpperHalfPlane) (u : ℂ) :
    |(cayleyFDeriv z₀ u).det| = 4 * z₀.im ^ 2 / ‖1 - u‖ ^ 4 := by
  have hdet : (cayleyFDeriv z₀ u).det = ‖(2 * Complex.I * z₀.im) / (1 - u) ^ 2‖ ^ 2 := by
    change LinearMap.det ((((2 * Complex.I * z₀.im) / (1 - u) ^ 2) •
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, LinearMap.det_smul, Module.finrank_self, pow_one,
      LinearMap.det_id, mul_one, Algebra.norm_complex_eq]
    simp [Complex.normSq_eq_norm_sq, norm_pow, ← div_pow]
  have hnorm : ‖(2 * Complex.I * z₀.im) / (1 - u) ^ 2‖ ^ 2 = 4 * z₀.im ^ 2 / ‖1 - u‖ ^ 4 := by
    simp [norm_pow, abs_of_pos z₀.im_pos]; ring
  rw [hdet, hnorm, abs_of_nonneg (by positivity)]

lemma integrable_uhp_iff_ball_cayley (z₀ : UpperHalfPlane)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : UpperHalfPlane → E} :
    Integrable h ↔
      IntegrableOn (fun u : ℂ ↦
          (4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) • h (UpperHalfPlane.ofComplex (cayleyToUHP z₀ u)))
        (Metric.ball (0 : ℂ) 1) := by
  rw [integrable_uhp_iff_integrableOn, ← cayleyToUHP_image_ball z₀,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
      (fun u hu ↦ hasFDerivWithinAt_cayleyToUHP z₀ hu) (cayleyToUHP_injOn z₀)]
  refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_ball
  rw [abs_det_cayleyFDeriv z₀ u, im_cayleyToUHP z₀ hu, smul_smul]
  have h1n : 1 - ‖u‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])).ne'
  have h1u : ‖1 - u‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_ne_zero_of_mem_ball hu)
  congr 1; field_simp [h1n, h1u, z₀.im_pos.ne']

lemma integral_uhp_eq_ball_cayley (z₀ : UpperHalfPlane)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : UpperHalfPlane → E} :
    ∫ w : UpperHalfPlane, h w =
      ∫ u in Metric.ball (0 : ℂ) 1,
        (4 / (1 - ‖u‖ ^ 2) ^ 2 : ℝ) • h (UpperHalfPlane.ofComplex (cayleyToUHP z₀ u)) := by
  rw [integral_uhp_eq_setIntegral, ← cayleyToUHP_image_ball z₀,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun u hu ↦ hasFDerivWithinAt_cayleyToUHP z₀ hu) (cayleyToUHP_injOn z₀)]
  refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  rw [abs_det_cayleyFDeriv z₀ u, im_cayleyToUHP z₀ hu, smul_smul]
  have h1n : 1 - ‖u‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])).ne'
  have h1u : ‖1 - u‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_ne_zero_of_mem_ball hu)
  congr 1; field_simp [h1n, h1u, z₀.im_pos.ne']

end CayleyTransform

section RadialAndPolar

lemma intervalIntegrable_mul_one_sub_sq_rpow {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun r : ℝ ↦ r * (1 - r ^ 2) ^ a) volume 0 1 := by
  have hint_sub : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ a) volume 0 1 := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' ha (a := 0) (b := 1)).comp_sub_left 1
    simpa [sub_zero, sub_self] using h0.symm
  have hcont : ContinuousOn (fun r : ℝ ↦ r * (1 + r) ^ a) (Set.uIcc 0 1) := by
    refine continuousOn_id.mul (ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl ?_)
    rw [Set.uIcc_of_le zero_le_one] at hr; linarith [hr.1]
  have heq : Set.EqOn (fun r : ℝ ↦ (1 - r) ^ a * (r * (1 + r) ^ a))
      (fun r : ℝ ↦ r * (1 - r ^ 2) ^ a) (Set.Ioo 0 1) := by
    intro r hr; dsimp only
    rw [mul_left_comm, ← Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1])]
    congr 1; ring_nf
  have hint_prod : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ a * (r * (1 + r) ^ a)) volume 0 1 :=
    hint_sub.mul_continuousOn hcont
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint_prod ⊢
  exact hint_prod.congr_fun heq measurableSet_Ioo

lemma integral_mul_one_sub_sq_rpow {a : ℝ} (ha : -1 < a) :
    ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) ^ a = 1 / (2 * (a + 1)) := by
  have ha1 : 0 < a + 1 := by linarith
  let F : ℝ → ℝ := fun r ↦ -(1 - r ^ 2) ^ (a + 1) / (2 * (a + 1))
  have hcont : Continuous F :=
    (Continuous.neg (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ha1.le)).div_const _
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (r * (1 - r ^ 2) ^ a) r := by
    intro r hr
    have hpos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith [hr.1, hr.2])
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id r).fun_pow 2)
    have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (a + 1))
        ((a + 1) * (1 - r ^ 2) ^ ((a + 1) - 1) * (-2 * r)) r := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        hbase.rpow_const (p := a + 1) (Or.inl hpos.ne')
    convert (hrpow.neg.div_const (2 * (a + 1))) using 1
    rw [add_sub_cancel_right]; field_simp [ha1.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (intervalIntegrable_mul_one_sub_sq_rpow ha)
    (tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt.tendsto)
    (tendsto_nhdsWithin_of_tendsto_nhds hcont.continuousAt.tendsto)]
  simp only [F, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.one_rpow,
    one_pow, sub_self, Real.zero_rpow ha1.ne', neg_zero, zero_div, zero_sub, neg_div, neg_neg]

lemma integrableOn_ball_one_sub_sq_rpow {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun u : ℂ ↦ (1 - ‖u‖ ^ 2) ^ a) (Metric.ball (0 : ℂ) 1) := by
  have hmeas : AEStronglyMeasurable (fun u : ℂ ↦ (1 - ‖u‖ ^ 2) ^ a)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
    exact (sub_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])).ne'
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  change ∫⁻ p in Complex.polarCoord.target, _ < ⊤
  rw [Complex.polarCoord_target]
  have hset : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) ∪
      (Set.Ici (1 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    ext ⟨r, θ⟩; simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_union, Set.mem_Ici]
    exact ⟨fun ⟨hr, hθ⟩ ↦ (lt_or_ge r 1).imp (fun h ↦ ⟨⟨hr, h⟩, hθ⟩) (fun h ↦ ⟨h, hθ⟩),
      fun h ↦ h.elim (fun ⟨⟨hr, _⟩, hθ⟩ ↦ ⟨hr, hθ⟩)
        (fun ⟨hr, hθ⟩ ↦ ⟨lt_of_lt_of_le zero_lt_one hr, hθ⟩)⟩
  rw [hset]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) ?_
  have hzero : ∫⁻ p in Set.Ici (1 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • Set.indicator (Metric.ball (0 : ℂ) 1)
        (fun u ↦ ENNReal.ofReal ‖(1 - ‖u‖ ^ 2) ^ a‖) (Complex.polarCoord.symm p) = 0 := by
    refine setLIntegral_eq_zero (measurableSet_Ici.prod measurableSet_Ioo) fun ⟨r, θ⟩ ⟨hr, _⟩ ↦ ?_
    have hnot : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, dist_zero_right, abs_of_nonneg (le_trans zero_le_one hr), Set.mem_Ici.mp hr]
    rw [Set.indicator_of_notMem hnot, smul_zero]; rfl
  rw [hzero, add_zero]
  have hle : ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • Set.indicator (Metric.ball (0 : ℂ) 1)
        (fun u ↦ ENNReal.ofReal ‖(1 - ‖u‖ ^ 2) ^ a‖) (Complex.polarCoord.symm p) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * (1 - p.1 ^ 2) ^ a) := by
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨r, θ⟩ hp ↦ ?_
    have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos hp.1.1] using hp.1.2
    rw [Set.indicator_of_mem hmem, smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
    have hnonneg : 0 ≤ (1 - r ^ 2) ^ a :=
      Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hp.1.1, hp.1.2])) a
    rw [Real.norm_of_nonneg hnonneg, ENNReal.ofReal_mul hp.1.1.le]
  rw [hle, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, Real.volume_Ioo]
    have hint_r : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r * (1 - r ^ 2) ^ a) < ⊤ := by
      have hi := (intervalIntegrable_mul_one_sub_sq_rpow ha).1.mono_set Set.Ioo_subset_Ioc_self
      have hf := hi.hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hf
      refine hf.trans_eq' (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).symm
      rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hr.1, hr.2])) a))]
    rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_lt_top hint_r ENNReal.ofReal_lt_top
  · exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable

lemma integral_ball_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    ∫ u in Metric.ball (0 : ℂ) 1, f u =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in Complex.polarCoord.target, _ = _
  rw [Complex.polarCoord_target, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 1; ext ⟨r, θ⟩
  by_cases h1 : (r, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  · have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos h1.1.1] using h1.1.2
    have h2 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨h1.1.1, h1.2⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hnot : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) 1 := by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos h2.1, not_lt]
        exact not_lt.mp fun hlt ↦ h1 ⟨⟨h2.1, hlt⟩, h2.2⟩
      rw [Set.indicator_of_mem h2, Set.indicator_of_notMem hnot, smul_zero]
    · rw [Set.indicator_of_notMem h2]

end RadialAndPolar

end Lib.HilbertGalois.Carayol
