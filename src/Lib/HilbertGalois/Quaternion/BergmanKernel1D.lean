module

public import Lib.HilbertGalois.Quaternion.BergmanBase
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# 1-dimensional Bergman kernel `L¹`-integrability and reproducing formula on `ℍ`

Round-2 skeleton split from `BergmanKernel.lean` (with `PolarCoord`, `CauchyIntegral`,
`MeanValue`, and `CircleIntegral` imported for the Cayley-transform disk computation):
* `integrable_bergmanFactor1D_norm` and `integral_bergmanFactor1D_norm` (`k ≥ 3`).
* `bergman_reproducing_1D` (`k ≥ 3`).
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped ComplexConjugate

namespace Lib.HilbertGalois

private def cayley (ζ : ℂ) : ℂ := Complex.I * (1 + ζ) / (1 - ζ)
private lemma cayley_sub_one_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 1 - ζ ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by linarith [h ▸ norm_one (α := ℂ)]
private lemma cayley_im (ζ : ℂ) : (cayley ζ).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
  simp only [cayley, Complex.div_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re, Complex.sub_im,
    Complex.normSq_eq_norm_sq]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]; ring
private lemma cayley_im_pos {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : 0 < (cayley ζ).im := by
  rw [Metric.mem_ball, dist_zero_right] at hζ; rw [cayley_im]
  exact div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (cayley_sub_one_ne_zero hζ)))
private lemma cayley_image_ball : cayley '' Metric.ball (0 : ℂ) 1 = {w : ℂ | 0 < w.im} := by
  ext w; constructor
  · rintro ⟨ζ, hζ, rfl⟩; exact cayley_im_pos hζ
  · intro (hw : 0 < w.im)
    have hadd : w + Complex.I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
    refine ⟨(w - Complex.I) / (w + Complex.I), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr hadd),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; nlinarith
    · rw [cayley, show 1 - (w - Complex.I) / (w + Complex.I) = 2 * Complex.I / (w + Complex.I) by field_simp [hadd]; ring]
      field_simp [hadd, Complex.I_ne_zero]; ring
private lemma cayley_injOn : Set.InjOn cayley (Metric.ball (0 : ℂ) 1) := by
  intro ζ₁ h₁ ζ₂ h₂ h; rw [Metric.mem_ball, dist_zero_right] at h₁ h₂; simp only [cayley] at h
  rw [div_eq_div_iff (cayley_sub_one_ne_zero h₁) (cayley_sub_one_ne_zero h₂)] at h
  rcases mul_eq_zero.mp (by linear_combination h : 2 * Complex.I * (ζ₁ - ζ₂) = 0) with h0 | h0
  · simp [Complex.I_ne_zero] at h0
  · exact sub_eq_zero.mp h0
private noncomputable def cayleyFDeriv (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (2 * Complex.I / (1 - ζ) ^ 2)).restrictScalars ℝ
private lemma hasFDerivWithinAt_cayley {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivWithinAt cayley (cayleyFDeriv ζ) (Metric.ball (0 : ℂ) 1) ζ := by
  rw [Metric.mem_ball, dist_zero_right] at hζ; have h1 : 1 - ζ ≠ 0 := cayley_sub_one_ne_zero hζ
  have hd : HasDerivAt cayley (2 * Complex.I / (1 - ζ) ^ 2) ζ :=
    (((((hasDerivAt_id' ζ).const_add 1).const_mul Complex.I).congr_deriv (by ring)).div
      ((hasDerivAt_id' ζ).const_sub 1) h1).congr_deriv (by field_simp [h1]; ring)
  exact (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext x; simp [cayleyFDeriv, mul_comm]) |>.hasFDerivWithinAt
private lemma abs_det_cayleyFDeriv {ζ : ℂ} : |(cayleyFDeriv ζ).det| = 4 / ‖1 - ζ‖ ^ 4 := by
  let c : ℂ := 2 * Complex.I / (1 - ζ) ^ 2
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (cayleyFDeriv ζ).toLinearMap = !![c.re, -c.im; c.im, c.re] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, cayleyFDeriv, c, Complex.basisOneI]
  rw [show (cayleyFDeriv ζ).det = ‖c‖ ^ 2 by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of, Complex.sq_norm, Complex.normSq_apply]; ring,
    abs_of_nonneg (sq_nonneg _)]
  simp only [c, norm_div, norm_mul, norm_ofNat, Complex.norm_I, mul_one, norm_pow, div_pow]; norm_num; rw [← pow_mul]
private noncomputable def uhpDensity (z : ℍ) : NNReal := (1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2
private lemma measurable_uhpDensity : Measurable uhpDensity := by
  rw [show uhpDensity = fun z : ℍ ↦ ⟨(1 / z.im) ^ 2, by positivity⟩ from funext fun z ↦ Subtype.ext (by simp [uhpDensity])]
  exact (((continuous_const.div UpperHalfPlane.continuous_im fun z ↦ z.im_ne_zero).pow 2).measurable).subtype_mk
private lemma uhp_mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe) (volume.restrict {w : ℂ | 0 < w.im}) :=
  ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]⟩
private lemma cayley_density_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℍ → E) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    |(cayleyFDeriv ζ).det| • ((cayley ζ).im⁻¹ ^ 2 • f (UpperHalfPlane.ofComplex (cayley ζ))) =
      (4 / (1 - ‖ζ‖ ^ 2) ^ 2) • f (UpperHalfPlane.ofComplex (cayley ζ)) := by
  rw [Metric.mem_ball, dist_zero_right] at hζ
  have hne1 : 1 - ‖ζ‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ζ]
  have hne2 : ‖1 - ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (cayley_sub_one_ne_zero hζ)
  rw [abs_det_cayleyFDeriv, cayley_im, smul_smul]; congr 1; field_simp [hne1, hne2]
private lemma integrable_uhp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℍ → E) :
    Integrable f volume ↔ IntegrableOn (fun ζ : ℂ ↦ (4 / (1 - ‖ζ‖ ^ 2) ^ 2) • f (UpperHalfPlane.ofComplex (cayley ζ))) (Metric.ball (0 : ℂ) 1) volume := by
  have hvol : (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity (fun z ↦ uhpDensity z) := rfl
  let f_ext : ℂ → E := fun w ↦ (w.im⁻¹ ^ 2) • f (UpperHalfPlane.ofComplex w)
  have hcomp : (fun z : ℍ ↦ (uhpDensity z : ℝ) • f z) = f_ext ∘ UpperHalfPlane.coe := by ext z; simp [f_ext, uhpDensity, UpperHalfPlane.ofComplex_apply]
  rw [hvol, integrable_withDensity_iff_integrable_coe_smul measurable_uhpDensity, hcomp, uhp_mp.integrable_comp_emb measurableEmbedding_coe,
    ← IntegrableOn, ← cayley_image_ball, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
      (fun ζ hζ ↦ hasFDerivWithinAt_cayley hζ) cayley_injOn f_ext]
  exact integrableOn_congr_fun (fun ζ hζ ↦ cayley_density_smul f hζ) measurableSet_ball
private lemma integral_uhp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℍ → E) :
    ∫ w : ℍ, f w = ∫ ζ in Metric.ball (0 : ℂ) 1, (4 / (1 - ‖ζ‖ ^ 2) ^ 2) • f (UpperHalfPlane.ofComplex (cayley ζ)) := by
  have hvol : (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity (fun z ↦ uhpDensity z) := rfl
  let f_ext : ℂ → E := fun w ↦ (w.im⁻¹ ^ 2) • f (UpperHalfPlane.ofComplex w)
  have hcomp : (fun z : ℍ ↦ (uhpDensity z : ℝ) • f z) = fun z : ℍ ↦ f_ext (z : ℂ) := by ext z; simp [f_ext, uhpDensity, UpperHalfPlane.ofComplex_apply]
  rw [hvol, integral_withDensity_eq_integral_smul measurable_uhpDensity]; simp_rw [NNReal.smul_def]
  rw [hcomp, uhp_mp.integral_comp measurableEmbedding_coe f_ext, ← cayley_image_ball,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball (fun ζ hζ ↦ hasFDerivWithinAt_cayley hζ) cayley_injOn f_ext]
  exact setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ cayley_density_smul f hζ
private lemma polar_ball_mem_iff {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    Complex.polarCoord.symm q ∈ Metric.ball (0 : ℂ) 1 ↔ q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
  simp only [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hq
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq.1, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]; tauto
private lemma polar_target_inter : (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩ polarCoord.target =
    Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
  ext q; simp only [Set.mem_inter_iff, polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo]; tauto
private lemma integral_ball_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ ζ in Metric.ball (0 : ℂ) 1, f ζ = ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, q.1 • f (Complex.polarCoord.symm q) := by
  have ht : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  calc ∫ q in polarCoord.target, q.1 • (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm q)
      = ∫ q in polarCoord.target, (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun q ↦ q.1 • f (Complex.polarCoord.symm q)) q :=
        setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ by
          by_cases hm : q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
          · rw [Set.indicator_of_mem ((polar_ball_mem_iff hq).mpr hm), Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem (mt (polar_ball_mem_iff hq).mp hm), Set.indicator_of_notMem hm, smul_zero]
    _ = _ := by rw [integral_indicator ht, Measure.restrict_restrict ht, polar_target_inter]
private lemma radial_hasDerivAt {p r : ℝ} (hp : -1 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2) ^ (p + 1) / (2 * (p + 1))) ((1 - r ^ 2) ^ p * r) r := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by simpa using ((hasDerivAt_id r).pow 2).const_sub (1 : ℝ)
  have hd2 := Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl h1.ne'); rw [add_sub_cancel_right] at hd2
  exact (((hd2.comp r hd1).neg).div_const (2 * (p + 1))).congr_deriv (by field_simp [hp1])
private lemma radial_antideriv_continuousOn {p : ℝ} (hp : -1 < p) :
    ContinuousOn (fun x : ℝ ↦ -(1 - x ^ 2) ^ (p + 1) / (2 * (p + 1))) (Set.Icc 0 1) :=
  ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)).neg.div_const _ |>.continuousOn
private lemma radial_integrableOn {p : ℝ} (hp : -1 < p) : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ p * r) (Set.Ioo (0 : ℝ) 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact intervalIntegral.integrableOn_deriv_of_nonneg (radial_antideriv_continuousOn hp)
    (fun r hr ↦ radial_hasDerivAt hp hr) fun r hr ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) p) hr.1.le
private lemma radial_integral {p : ℝ} (hp : -1 < p) : ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ p * r = 1 / (2 * (p + 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (radial_antideriv_continuousOn hp)
      (fun r hr ↦ radial_hasDerivAt hp hr) ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (radial_integrableOn hp))]
  simp only [one_pow, sub_self, Real.zero_rpow hp1.ne', neg_zero, zero_div, zero_pow two_ne_zero, sub_zero, Real.one_rpow, zero_sub]
  field_simp [hp1.ne']
private lemma disk_rpow_integrableOn {p : ℝ} (hp : -1 < p) : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ p) (Metric.ball (0 : ℂ) 1) volume := by
  have ht : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  have hcont : ContinuousOn (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ p) (Metric.ball (0 : ℂ) 1) :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun ζ hζ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hζ; dsimp only [Pi.sub_apply, Pi.pow_apply]; exact Or.inl (by nlinarith [norm_nonneg ζ])
  refine ⟨hcont.aestronglyMeasurable measurableSet_ball, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hpol : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • (Metric.ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ ‖(1 - ‖ζ‖ ^ 2) ^ p‖ₑ) (Complex.polarCoord.symm q) =
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((1 - q.1 ^ 2) ^ p * q.1) := by
    calc _ = ∫⁻ q in polarCoord.target, (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun q ↦ ENNReal.ofReal ((1 - q.1 ^ 2) ^ p * q.1)) q :=
            setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ by
              by_cases hm : q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
              · have hnorm : ‖Complex.polarCoord.symm q‖ = q.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hm.1.1]
                rw [Set.indicator_of_mem ((polar_ball_mem_iff hq).mpr hm), Set.indicator_of_mem hm, smul_eq_mul, hnorm,
                  Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hm.1.1, hm.1.2]) p), ← ENNReal.ofReal_mul hm.1.1.le, mul_comm]
              · rw [Set.indicator_of_notMem (mt (polar_ball_mem_iff hq).mp hm), Set.indicator_of_notMem hm, smul_zero]
      _ = _ := by rw [lintegral_indicator ht, Measure.restrict_restrict ht, polar_target_inter]
  rw [hpol]; change ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((1 - q.1 ^ 2) ^ p * q.1) ∂(volume.prod volume) < ⊤
  rw [← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  have hi := (radial_integrableOn hp).hasFiniteIntegral; rw [hasFiniteIntegral_iff_eNorm] at hi
  have hcr : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r ^ 2) ^ p * r) = ∫⁻ r in Set.Ioo (0 : ℝ) 1, ‖(1 - r ^ 2) ^ p * r‖ₑ :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) p) hr.1.le)]
  simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter]
  rw [Real.volume_Ioo, lintegral_mul_const _ (by fun_prop), hcr]; exact ENNReal.mul_lt_top hi ENNReal.ofReal_lt_top
private lemma disk_rpow_integral {p : ℝ} (hp : -1 < p) : ∫ ζ in Metric.ball (0 : ℂ) 1, (1 - ‖ζ‖ ^ 2) ^ p = Real.pi / (p + 1) := by
  have hcongr : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, q.1 • (1 - ‖Complex.polarCoord.symm q‖ ^ 2) ^ p =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, ((1 - q.1 ^ 2) ^ p * q.1) * (1 : ℝ) :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ by
      simp only [Set.mem_prod, Set.mem_Ioo] at hq; rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1.1, smul_eq_mul, mul_comm, mul_one]
  rw [integral_ball_polar, hcongr]
  change ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, ((1 - q.1 ^ 2) ^ p * q.1) * (1 : ℝ) ∂(volume.prod volume) = Real.pi / (p + 1)
  rw [setIntegral_prod_mul (fun r : ℝ ↦ (1 - r ^ 2) ^ p * r) (fun _ : ℝ ↦ (1 : ℝ)), radial_integral hp]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_neg_eq_add, ← two_mul]
  rw [max_eq_left (by positivity : 0 ≤ 2 * Real.pi)]
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp [hp1]
private lemma toSL2R_smul_coe (z w : ℍ) : (((z.toSL2R : GL (Fin 2) ℝ) • w : ℍ) : ℂ) = z.re + z.im * (w : ℂ) := by
  rw [show ((z.toSL2R : GL (Fin 2) ℝ) • w : ℍ) = z.toSL2R • w from rfl, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hs : √z.im ≠ (0 : ℂ) := by simpa [Real.sqrt_ne_zero'] using z.im_pos
  simp only [UpperHalfPlane.coe_toSL2R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, zero_mul, zero_add]
  push_cast; field_simp [hs]; rw [← Complex.ofReal_pow, Real.sq_sqrt z.im_pos.le]; ring
private lemma toSL2R_smul_im (z w : ℍ) : ((z.toSL2R : GL (Fin 2) ℝ) • w : ℍ).im = z.im * w.im := by
  simpa using congrArg Complex.im (toSL2R_smul_coe z w)
private lemma bergmanFactor1D_toSL2R (k : ℕ) (z w : ℍ) :
    bergmanFactor1D k z ((z.toSL2R : GL (Fin 2) ℝ) • w) = (z.im : ℂ) ^ (-(k : ℤ)) * bergmanFactor1D k UpperHalfPlane.I w := by
  have h1 : (z : ℂ) - conj (((z.toSL2R : GL (Fin 2) ℝ) • w : ℍ) : ℂ) = (z.im : ℂ) * ((UpperHalfPlane.I : ℂ) - conj (w : ℂ)) := by
    rw [toSL2R_smul_coe, UpperHalfPlane.coe_I, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← UpperHalfPlane.re_add_im z]; ring
  simp only [bergmanFactor1D, h1, mul_div_assoc, mul_zpow]
private lemma bergmanFactor1D_I_cayley (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    bergmanFactor1D k UpperHalfPlane.I (UpperHalfPlane.ofComplex (cayley ζ)) = (1 - conj ζ) ^ k := by
  have him := cayley_im_pos hζ; rw [Metric.mem_ball, dist_zero_right] at hζ
  have hc1 : 1 - conj ζ ≠ 0 := by simpa [map_sub, map_one] using star_ne_zero.mpr (cayley_sub_one_ne_zero hζ)
  rw [bergmanFactor1D, UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I,
    show (Complex.I - conj (cayley ζ)) / (2 * Complex.I) = (1 - conj ζ)⁻¹ by
      simp only [cayley, map_div₀, map_mul, Complex.conj_I, map_add, map_sub, map_one]; field_simp [hc1, Complex.I_ne_zero]; ring,
    zpow_neg, zpow_natCast, inv_pow, inv_inv]
private lemma bergmanFactor1D_I_cayley_norm_eq (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (1 - ‖ζ‖ ^ 2) ^ 2) * (‖bergmanFactor1D k UpperHalfPlane.I (UpperHalfPlane.ofComplex (cayley ζ))‖ *
        (UpperHalfPlane.ofComplex (cayley ζ)).im ^ ((k : ℝ) / 2)) = 4 * (1 - ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2 - 2) := by
  have him := cayley_im_pos hζ; have hbf := bergmanFactor1D_I_cayley k hζ; rw [Metric.mem_ball, dist_zero_right] at hζ
  have h1z : 1 - ‖ζ‖ ^ 2 > 0 := by nlinarith [norm_nonneg ζ]
  have h1ζ : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr (cayley_sub_one_ne_zero hζ)
  have him_eq : (UpperHalfPlane.ofComplex (cayley ζ)).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.mk_im, cayley_im]
  have hrpow_den : (‖1 - ζ‖ ^ 2) ^ ((k : ℝ) / 2) = ‖1 - ζ‖ ^ k := by
    rw [← Real.rpow_natCast ‖1 - ζ‖ 2, ← Real.rpow_mul h1ζ.le, Nat.cast_ofNat, show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
  rw [hbf, him_eq, norm_pow, show ‖1 - conj ζ‖ = ‖1 - ζ‖ by rw [show 1 - conj ζ = conj (1 - ζ) by simp, Complex.norm_conj],
    Real.div_rpow h1z.le (sq_nonneg _), hrpow_den, mul_div_cancel₀ _ (pow_ne_zero k h1ζ.ne'),
    ← Real.rpow_natCast (1 - ‖ζ‖ ^ 2) 2, Real.rpow_sub h1z, Nat.cast_ofNat]; ring
private lemma bergmanFactor1D_toSL2R_norm_eq (k : ℕ) (z w : ℍ) :
    ‖bergmanFactor1D k z ((z.toSL2R : GL (Fin 2) ℝ) • w)‖ * ((z.toSL2R : GL (Fin 2) ℝ) • w).im ^ ((k : ℝ) / 2) =
      z.im ^ (-((k : ℝ) / 2)) * (‖bergmanFactor1D k UpperHalfPlane.I w‖ * w.im ^ ((k : ℝ) / 2)) := by
  rw [bergmanFactor1D_toSL2R, toSL2R_smul_im, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le,
    Real.mul_rpow z.im_pos.le w.im_pos.le, ← Real.rpow_intCast z.im (-(k : ℤ)), Int.cast_neg, Int.cast_natCast,
    show z.im ^ (-(k : ℝ)) * ‖bergmanFactor1D k UpperHalfPlane.I w‖ * (z.im ^ ((k : ℝ) / 2) * w.im ^ ((k : ℝ) / 2)) =
      (z.im ^ (-(k : ℝ)) * z.im ^ ((k : ℝ) / 2)) * (‖bergmanFactor1D k UpperHalfPlane.I w‖ * w.im ^ ((k : ℝ) / 2)) by ring,
    ← Real.rpow_add z.im_pos]; congr 2; ring

/-- 1D Godement `L¹`-integrability of `‖bergmanFactor1D k z w‖ (Im w)^{k/2}` for `k ≥ 3`. -/
theorem integrable_bergmanFactor1D_norm (k : ℕ) (hk : 3 ≤ k) (z : UpperHalfPlane) :
    Integrable (fun w : UpperHalfPlane ↦ ‖bergmanFactor1D k z w‖ * (w.im) ^ ((k : ℝ) / 2)) volume := by
  have hp : (-1 : ℝ) < (k : ℝ) / 2 - 2 := by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
  have hI : Integrable (fun w : UpperHalfPlane ↦ ‖bergmanFactor1D k UpperHalfPlane.I w‖ * (w.im) ^ ((k : ℝ) / 2)) volume := by
    rw [integrable_uhp_iff]
    exact IntegrableOn.congr_fun ((disk_rpow_integrableOn hp).const_mul 4)
      (fun ζ hζ ↦ by simpa [smul_eq_mul] using (bergmanFactor1D_I_cayley_norm_eq k hζ).symm) measurableSet_ball
  let g : GL (Fin 2) ℝ := (z.toSL2R : GL (Fin 2) ℝ)
  have hcomp : Integrable (fun w : ℍ ↦ ‖bergmanFactor1D k z (g • w)‖ * (g • w).im ^ ((k : ℝ) / 2)) volume := by
    simpa [g, bergmanFactor1D_toSL2R_norm_eq] using hI.const_mul (z.im ^ (-((k : ℝ) / 2)))
  exact ((measurePreserving_smul g volume).integrable_comp_emb (measurableEmbedding_const_smul g)).mp hcomp

/-- Exact 1D Godement `L¹`-norm: `(Im z)^{k/2} ∫_ℍ ‖K_k^{1D}(z,w)‖ (Im w)^{k/2} = 8π/(k-2)`. -/
theorem integral_bergmanFactor1D_norm (k : ℕ) (hk : 3 ≤ k) (z : UpperHalfPlane) :
    (z.im) ^ ((k : ℝ) / 2) * ∫ w : UpperHalfPlane, ‖bergmanFactor1D k z w‖ * (w.im) ^ ((k : ℝ) / 2) =
      (8 * Real.pi) / ((k : ℝ) - 2) := by
  have hk3 : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; have hp : (-1 : ℝ) < (k : ℝ) / 2 - 2 := by linarith
  have hk2' : (-2 : ℝ) + k ≠ 0 := by linarith
  let g : GL (Fin 2) ℝ := (z.toSL2R : GL (Fin 2) ℝ)
  rw [((measurePreserving_smul g volume).integral_comp (measurableEmbedding_const_smul g)
    (fun w : ℍ ↦ ‖bergmanFactor1D k z w‖ * w.im ^ ((k : ℝ) / 2))).symm]
  simp_rw [g, bergmanFactor1D_toSL2R_norm_eq]
  rw [integral_const_mul, ← mul_assoc, ← Real.rpow_add z.im_pos, add_neg_cancel, Real.rpow_zero, one_mul, integral_uhp_eq,
    setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by simpa [smul_eq_mul] using bergmanFactor1D_I_cayley_norm_eq k hζ,
    integral_const_mul, disk_rpow_integral hp]
  field_simp [hk2']; ring

private lemma circleAverage_eq_setIntegral_Ioo (h : ℂ → ℂ) (r : ℝ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (r * (Real.cos θ + Real.sin θ * Complex.I)) = (2 * Real.pi : ℂ) * Real.circleAverage h 0 r := by
  have hper : Function.Periodic (fun θ : ℝ ↦ h (r * (Real.cos θ + Real.sin θ * Complex.I))) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h02pi : ∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap 0 r θ) = ∫ θ in Set.Ioo (-Real.pi) Real.pi, h (r * (Real.cos θ + Real.sin θ * Complex.I)) := by
    simp_rw [show ∀ θ : ℝ, circleMap 0 r θ = r * (Real.cos θ + Real.sin θ * Complex.I) from fun θ ↦ by simp [circleMap, Complex.exp_mul_I]]
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper.intervalIntegral_add_eq 0 (-Real.pi),
      show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  rw [Real.circleAverage_def, h02pi, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul]
private lemma bergman_reproducing_1D_I_cayley_integrand (k : ℕ) (hk : 3 ≤ k) (φ : UpperHalfPlane → ℂ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    (4 / (1 - ‖ζ‖ ^ 2) ^ 2) • (bergmanFactor1D k UpperHalfPlane.I (UpperHalfPlane.ofComplex (cayley ζ)) *
        φ (UpperHalfPlane.ofComplex (cayley ζ)) * ((UpperHalfPlane.ofComplex (cayley ζ)).im : ℂ) ^ k) =
      ((4 * (1 - ‖ζ‖ ^ 2) ^ (k - 2) : ℝ) : ℂ) * ((1 - ζ) ^ (-(k : ℤ)) * φ (UpperHalfPlane.ofComplex (cayley ζ))) := by
  have him_pos := cayley_im_pos hζ; have hbf := bergmanFactor1D_I_cayley k hζ; rw [Metric.mem_ball, dist_zero_right] at hζ
  have h1ζ : 1 - ζ ≠ 0 := cayley_sub_one_ne_zero hζ
  have hc1ζ : 1 - conj ζ ≠ 0 := by simpa [map_sub, map_one] using star_ne_zero.mpr h1ζ
  have him_eq : (UpperHalfPlane.ofComplex (cayley ζ)).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him_pos, UpperHalfPlane.mk_im, cayley_im]
  have hnormsq : ((‖1 - ζ‖ : ℂ) ^ 2) = (1 - ζ) * (1 - conj ζ) := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sub, map_one]; ring
  have hsub : k = (k - 2) + 2 := by omega
  simp only [Complex.real_smul, hbf, him_eq, zpow_neg, zpow_natCast]; push_cast; rw [div_pow, hnormsq, mul_pow]
  have hne1 : (1 - (‖ζ‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by nlinarith [norm_nonneg ζ] : 1 - ‖ζ‖ ^ 2 ≠ 0)
  rw [show (1 - (‖ζ‖ : ℂ) ^ 2) ^ k = (1 - (‖ζ‖ : ℂ) ^ 2) ^ (k - 2) * (1 - (‖ζ‖ : ℂ) ^ 2) ^ 2 by rw [← pow_add, ← hsub]]
  field_simp [h1ζ, hc1ζ, hne1]
private lemma bergman_reproducing_1D_I (k : ℕ) (hk : 3 ≤ k) {φ : UpperHalfPlane → ℂ}
    (hhol : DifferentiableOn ℂ (fun z : ℂ ↦ φ (UpperHalfPlane.ofComplex z)) {z : ℂ | 0 < z.im})
    {M : ℝ} (hbdd : ∀ w : UpperHalfPlane, (w.im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M) :
    (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) * ∫ w : UpperHalfPlane, bergmanFactor1D k UpperHalfPlane.I w * φ w * ((w.im : ℝ) ^ k : ℂ) =
      φ UpperHalfPlane.I := by
  have hk3 : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hp : (-1 : ℝ) < (k : ℝ) / 2 - 2 := by linarith
  let g : ℂ → ℂ := fun ζ ↦ (1 - ζ) ^ (-(k : ℤ)) * φ (UpperHalfPlane.ofComplex (cayley ζ))
  have hhol_g : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (DifferentiableOn.zpow (differentiableOn_const 1 |>.sub differentiableOn_id) (Or.inl fun ζ hζ ↦
      by rw [Metric.mem_ball, dist_zero_right] at hζ; exact cayley_sub_one_ne_zero hζ)).mul
      (hhol.comp (((differentiableOn_const _).mul ((differentiableOn_const 1).add differentiableOn_id)).div
        ((differentiableOn_const 1).sub differentiableOn_id) fun ζ hζ ↦
        by rw [Metric.mem_ball, dist_zero_right] at hζ; exact cayley_sub_one_ne_zero hζ) fun ζ hζ ↦ cayley_im_pos hζ)
  have hint_polar : IntegrableOn (fun q : ℝ × ℝ ↦ ((q.1 * (4 * (1 - q.1 ^ 2) ^ (k - 2)) : ℝ) : ℂ) * g (Complex.polarCoord.symm q))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hcont_p : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1 * (4 * (1 - q.1 ^ 2) ^ (k - 2)) : ℝ) : ℂ) * g (Complex.polarCoord.symm q))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      (Complex.continuous_ofReal.comp (continuous_fst.mul (continuous_const.mul ((continuous_const.sub (continuous_fst.pow 2)).pow _)))).continuousOn.mul
        (hhol_g.continuousOn.comp (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).continuousOn fun q hq ↦ by
          simp only [Set.mem_prod, Set.mem_Ioo] at hq
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq.1.1]; exact hq.1.2)
    have hmaj : Integrable (fun q : ℝ × ℝ ↦ 4 * M * ((1 - q.1 ^ 2) ^ ((k : ℝ) / 2 - 2) * q.1))
        ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
      ((radial_integrableOn hp).comp_fst (volume.restrict (Set.Ioo (-Real.pi) Real.pi))).const_mul (4 * M)
    rw [Measure.prod_restrict] at hmaj
    refine hmaj.mono' (hcont_p.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    simp only [Set.mem_prod, Set.mem_Ioo] at hq; let ζ := Complex.polarCoord.symm q
    have hnorm : ‖ζ‖ = q.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1.1]
    have hball : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hq.1.2
    have h1z : 0 < 1 - q.1 ^ 2 := by nlinarith [hq.1.1, hq.1.2]
    have h1ζ : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr (cayley_sub_one_ne_zero (hnorm ▸ hq.1.2))
    have hbd := hbdd ⟨cayley ζ, cayley_im_pos hball⟩
    rw [UpperHalfPlane.mk_im, cayley_im, hnorm, Real.div_rpow h1z.le (sq_nonneg _), ← Real.rpow_natCast ‖1 - ζ‖ 2,
      ← Real.rpow_mul h1ζ.le, Nat.cast_ofNat, show (2 : ℝ) * ((k : ℝ) / 2) = k by ring, Real.rpow_natCast] at hbd
    have hnat : (1 - q.1 ^ 2) ^ (k - 2) = (1 - q.1 ^ 2) ^ ((k : ℝ) - 2) := by
      rw [← Real.rpow_natCast (1 - q.1 ^ 2) (k - 2), Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hpow : (1 - q.1 ^ 2) ^ ((k : ℝ) - 2) = (1 - q.1 ^ 2) ^ ((k : ℝ) / 2 - 2) * (1 - q.1 ^ 2) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_add h1z]; congr 1; ring
    have hcoe_w : UpperHalfPlane.ofComplex (cayley ζ) = ⟨cayley ζ, cayley_im_pos hball⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos (cayley_im_pos hball)
    have hgζ : ‖g ζ‖ = ‖1 - ζ‖ ^ (-(k : ℤ)) * ‖φ ⟨cayley ζ, cayley_im_pos hball⟩‖ := by simp only [g, norm_mul, norm_zpow, hcoe_w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hq.1.1.le (mul_nonneg (by positivity) (pow_nonneg h1z.le _))),
      show ‖g (Complex.polarCoord.symm q)‖ = ‖1 - ζ‖ ^ (-(k : ℤ)) * ‖φ ⟨cayley ζ, cayley_im_pos hball⟩‖ from hgζ, hnat, hpow,
      show q.1 * (4 * ((1 - q.1 ^ 2) ^ ((k : ℝ) / 2 - 2) * (1 - q.1 ^ 2) ^ ((k : ℝ) / 2))) *
        (‖1 - ζ‖ ^ (-(k : ℤ)) * ‖φ ⟨cayley ζ, cayley_im_pos hball⟩‖) = 4 * q.1 * (1 - q.1 ^ 2) ^ ((k : ℝ) / 2 - 2) *
          (((1 - q.1 ^ 2) ^ ((k : ℝ) / 2) / ‖1 - ζ‖ ^ k) * ‖φ ⟨cayley ζ, cayley_im_pos hball⟩‖) by rw [zpow_neg, zpow_natCast]; ring]
    calc _ ≤ 4 * q.1 * (1 - q.1 ^ 2) ^ ((k : ℝ) / 2 - 2) * M :=
          mul_le_mul_of_nonneg_left hbd (mul_nonneg (mul_nonneg (by positivity) hq.1.1.le) (Real.rpow_nonneg h1z.le _))
      _ = 4 * M * ((1 - q.1 ^ 2) ^ ((k : ℝ) / 2 - 2) * q.1) := by ring
  have hpolar : ∫ w : ℍ, bergmanFactor1D k UpperHalfPlane.I w * φ w * ((w.im : ℝ) ^ k : ℂ) =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, ((q.1 * (4 * (1 - q.1 ^ 2) ^ (k - 2)) : ℝ) : ℂ) * g (Complex.polarCoord.symm q) := by
    rw [integral_uhp_eq, setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ bergman_reproducing_1D_I_cayley_integrand k hk φ hζ, integral_ball_polar]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q hq ↦ ?_
    simp only [Set.mem_prod, Set.mem_Ioo] at hq; rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1.1, Complex.real_smul]; push_cast; ring
  have hg0 : g 0 = φ UpperHalfPlane.I := by
    simp only [g, sub_zero, one_zpow, one_mul, show cayley 0 = Complex.I by simp [cayley]]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp), show (⟨Complex.I, _⟩ : ℍ) = UpperHalfPlane.I from UpperHalfPlane.ext rfl]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ((r * (4 * (1 - r ^ 2) ^ (k - 2)) : ℝ) : ℂ) * g (Complex.polarCoord.symm (r, θ))) =
        ((8 * Real.pi : ℝ) : ℂ) * φ UpperHalfPlane.I * (((1 - r ^ 2) ^ (k - 2) * r : ℝ) : ℂ) := by
    intro r hr; rw [integral_const_mul]; simp_rw [Complex.polarCoord_symm_apply]; rw [circleAverage_eq_setIntegral_Ioo]
    have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := fun ζ hζ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hr.1] at hζ; exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hζ.trans_lt hr.2)
    rw [(⟨hhol_g.mono (Metric.ball_subset_closedBall.trans hsub),
      hhol_g.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩ : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) |r|)).circleAverage, hg0]
    push_cast; ring
  rw [hpolar]
  change (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) * (∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
    ((q.1 * (4 * (1 - q.1 ^ 2) ^ (k - 2)) : ℝ) : ℂ) * g (Complex.polarCoord.symm q) ∂volume.prod volume) = φ UpperHalfPlane.I
  rw [setIntegral_prod _ hint_polar, setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    show (∫ r in Set.Ioo (0 : ℝ) 1, (((1 - r ^ 2) ^ (k - 2) * r : ℝ) : ℂ)) =
      (((∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (k - 2) * r : ℝ)) : ℂ) from integral_ofReal]
  have hp_nat : ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (k - 2) * r = 1 / (2 * ((k : ℝ) - 1)) := by
    simp_rw [fun r : ℝ ↦ show (1 - r ^ 2) ^ (k - 2) * r = (1 - r ^ 2) ^ ((k : ℝ) - 2) * r by
      rw [← Real.rpow_natCast (1 - r ^ 2) (k - 2), Nat.cast_sub (by omega), Nat.cast_ofNat]]
    exact (radial_integral (p := (k : ℝ) - 2) (by linarith)).trans (by ring)
  rw [hp_nat]; push_cast; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk1' : ((k : ℂ) - 1) ≠ 0 := by exact_mod_cast hk1
  field_simp; ring

/-- 1-dimensional Bergman reproducing formula on `ℍ` for bounded-weighted-norm holomorphic functions. -/
theorem bergman_reproducing_1D (k : ℕ) (hk : 3 ≤ k) {φ : UpperHalfPlane → ℂ}
    (hhol : DifferentiableOn ℂ (fun z : ℂ ↦ φ (UpperHalfPlane.ofComplex z)) {z : ℂ | 0 < z.im})
    {M : ℝ} (hbdd : ∀ w : UpperHalfPlane, (w.im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M) (z : UpperHalfPlane) :
    (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) *
      ∫ w : UpperHalfPlane, bergmanFactor1D k z w * φ w * ((w.im : ℝ) ^ k : ℂ) = φ z := by
  let g : GL (Fin 2) ℝ := (z.toSL2R : GL (Fin 2) ℝ); let ψ : UpperHalfPlane → ℂ := fun w ↦ φ (g • w)
  let aff : ℂ → ℂ := fun w ↦ (z.re : ℂ) + (z.im : ℂ) * w
  have haff : DifferentiableOn ℂ aff {w : ℂ | 0 < w.im} := (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
  have hhol_ψ : DifferentiableOn ℂ (fun w : ℂ ↦ ψ (UpperHalfPlane.ofComplex w)) {w : ℂ | 0 < w.im} := by
    refine (hhol.comp haff fun w (hw : 0 < w.im) ↦ by
      rw [Set.mem_ofPred_eq, show (aff w).im = z.im * w.im by simp [aff]]; exact mul_pos z.im_pos hw).congr fun w (hw : 0 < w.im) ↦ ?_
    simp only [Function.comp_apply, ψ]; congr 1
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [aff, mul_pos z.im_pos hw])]
    ext1; exact toSL2R_smul_coe z ⟨w, hw⟩
  have hbdd_ψ : ∀ w : UpperHalfPlane, (w.im) ^ ((k : ℝ) / 2) * ‖ψ w‖ ≤ z.im ^ (-((k : ℝ) / 2)) * M := fun w ↦ by
    rw [show (w.im) ^ ((k : ℝ) / 2) * ‖ψ w‖ = z.im ^ (-((k : ℝ) / 2)) * ((g • w).im ^ ((k : ℝ) / 2) * ‖φ (g • w)‖) by
      simp only [ψ, g, toSL2R_smul_im, Real.mul_rpow z.im_pos.le w.im_pos.le]
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add z.im_pos, neg_add_cancel, Real.rpow_zero, one_mul]]
    exact mul_le_mul_of_nonneg_left (hbdd (g • w)) (by positivity)
  have hinv : ∫ w : ℍ, bergmanFactor1D k z w * φ w * ((w.im : ℝ) ^ k : ℂ) =
      ∫ w : ℍ, bergmanFactor1D k UpperHalfPlane.I w * ψ w * ((w.im : ℝ) ^ k : ℂ) := by
    rw [← (measurePreserving_smul g volume).integral_comp (measurableEmbedding_const_smul g)
      (fun w : ℍ ↦ bergmanFactor1D k z w * φ w * ((w.im : ℝ) ^ k : ℂ))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [g, bergmanFactor1D_toSL2R, toSL2R_smul_im, ψ, zpow_neg, zpow_natCast, Complex.ofReal_mul, mul_pow]
    field_simp [Complex.ofReal_ne_zero.mpr z.im_ne_zero]
  rw [hinv, bergman_reproducing_1D_I k hk hhol_ψ hbdd_ψ]; simp only [ψ, g]; congr 1; exact UpperHalfPlane.toSL2R_smul_I z

end Lib.HilbertGalois
