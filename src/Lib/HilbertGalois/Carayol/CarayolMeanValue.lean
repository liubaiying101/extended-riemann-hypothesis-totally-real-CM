module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.HilbertGalois.Carayol.CarayolCayleyMeasure
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.Lemma

/-!
# Complex Disk Mean-Value `L²` Bound on `UpperHalfPlane`

Proves the Bergman-type evaluation bound for holomorphic functions on `{z : ℂ | 0 < z.im}`:
`‖h (z₀ : ℂ)‖ ^ 2 ≤ (Real.pi * R ^ 2)⁻¹ * ∫ w in {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}, ‖h (w : ℂ)‖ ^ 2 * w.im ^ 2`
for `0 < R < z₀.im`. Used by `CarayolFiniteDim` to prove finite-dimensionality of `IndefQuatForms`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane
open scoped UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section MeanValueBound

private lemma holomorphic_unitBall_sq_mean_value {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1)) :
    ‖g 0‖ ^ 2 ≤ Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ ^ 2 := by
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) := hg.continuousOn
  have hcirc (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      ‖g 0‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g (Complex.polarCoord.symm (r, θ))‖ := by
    have hdiff : DiffContOnCl ℂ g (Metric.ball 0 |r|) :=
      ⟨hg.mono (by rw [abs_of_pos hr.1]; exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr.2.le)),
       hg_cont.mono (by rw [abs_of_pos hr.1]; exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr.2.le))⟩
    have havg := hdiff.circleAverage
    rw [Real.circleAverage_def] at havg
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) := fun θ ↦ by
      simp [circleMap, add_mul, Complex.exp_add]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) =
        ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) := by
      simpa [two_mul] using (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
    rw [hshift] at havg
    calc ‖g 0‖
        = ‖(2 * Real.pi : ℝ)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ)‖ := by
            rw [← havg]
      _ = (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap 0 r θ)‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
              (by linarith [Real.pi_pos])) (inv_nonneg.mpr (by positivity))
      _ = (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g (Complex.polarCoord.symm (r, θ))‖ := by
            rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
              MeasureTheory.integral_Ioc_eq_integral_Ioo]
            congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
              simp [circleMap, Complex.exp_mul_I, Complex.polarCoord_symm_apply]
  have hpolar_cont : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]; fun_prop
  have hpol_mem : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi,
      Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) 1 := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, _⟩
    simp [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hr0, hr1]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • ‖g (Complex.polarCoord.symm p)‖)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • ‖g (Complex.polarCoord.symm p)‖)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      continuous_fst.continuousOn.smul (hg_cont.norm.comp hpolar_cont.continuousOn hpol_mem)
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have h_le_rad : ∀ᵐ r ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      r * ‖g 0‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • ‖g (Complex.polarCoord.symm (r, θ))‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [integral_smul, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hcirc r hr) hr.1.le
  have hint_L : IntegrableOn (fun r : ℝ ↦ r * ‖g 0‖) (Set.Ioo (0 : ℝ) 1) :=
    (continuousOn_id.mul continuousOn_const).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_R : IntegrableOn (fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • ‖g (Complex.polarCoord.symm (r, θ))‖)
      (Set.Ioo (0 : ℝ) 1) := by
    have hp := hint_prod; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_left.const_mul _
  have hI1 : (1 / 2 : ℝ) * ‖g 0‖ ≤ (2 * Real.pi)⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ := by
    have hle := setIntegral_mono_ae_restrict hint_L hint_R h_le_rad
    have hL : ∫ r in Set.Ioo (0 : ℝ) 1, r * ‖g 0‖ = (1 / 2 : ℝ) * ‖g 0‖ := by
      rw [integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
    have hR : ∫ r in Set.Ioo (0 : ℝ) 1, (2 * Real.pi)⁻¹ *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • ‖g (Complex.polarCoord.symm (r, θ))‖ =
        (2 * Real.pi)⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ := by
      rw [integral_const_mul]; congr 1
      rw [integral_ball_eq_polar, Measure.volume_eq_prod]
      exact (MeasureTheory.setIntegral_prod
        (f := fun p : ℝ × ℝ ↦ p.1 • ‖g (Complex.polarCoord.symm p)‖)
        (by rwa [← Measure.volume_eq_prod])).symm
    rw [hL, hR] at hle; exact hle
  have h1 : ‖g 0‖ ≤ Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ := by
    have := mul_le_mul_of_nonneg_left hI1 zero_le_two
    linarith [show (2 : ℝ) * ((2 * Real.pi)⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖) =
      Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ by field_simp]
  have hint_g1 : IntegrableOn (fun u : ℂ ↦ ‖g u‖) (Metric.ball (0 : ℂ) 1) :=
    (hg_cont.norm.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hint_g2 : IntegrableOn (fun u : ℂ ↦ ‖g u‖ ^ 2) (Metric.ball (0 : ℂ) 1) :=
    ((hg_cont.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hint_c : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (Metric.ball (0 : ℂ) 1) :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hvol : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    have h1_eq : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) =
        ∫ _ in Metric.ball (0 : ℂ) 1, (1 : ℝ) := by simp only [setIntegral_const, smul_eq_mul, mul_one]
    rw [h1_eq, integral_ball_eq_polar, Measure.volume_eq_prod]
    have hp1 : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • (1 : ℝ))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      (continuous_fst.continuousOn.smul continuousOn_const).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [MeasureTheory.setIntegral_prod (f := fun p : ℝ × ℝ ↦ p.1 • (1 : ℝ))
      (by rwa [← Measure.volume_eq_prod])]
    simp_rw [smul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num; ring
  let I1 := ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖
  let I2 := ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ ^ 2
  let t : ℝ := I1 / Real.pi
  have hquad : 0 ≤ ∫ u in Metric.ball (0 : ℂ) 1, (t - ‖g u‖) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hexp : ∫ u in Metric.ball (0 : ℂ) 1, (t - ‖g u‖) ^ 2 =
      t ^ 2 * Real.pi - 2 * t * I1 + I2 := by
    have hfun : (fun u : ℂ ↦ (t - ‖g u‖) ^ 2) =
        fun u ↦ (t ^ 2 * (1 : ℝ) - (2 * t) * ‖g u‖) + ‖g u‖ ^ 2 := by ext u; ring
    have hint1 : Integrable (fun _ : ℂ ↦ t ^ 2 * (1 : ℝ)) (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      hint_c.integrable.const_mul (t ^ 2)
    have hint2 : Integrable (fun u : ℂ ↦ (2 * t) * ‖g u‖) (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      hint_g1.integrable.const_mul (2 * t)
    rw [hfun, integral_add (f := fun u ↦ t ^ 2 * (1 : ℝ) - (2 * t) * ‖g u‖)
        (g := fun u ↦ ‖g u‖ ^ 2) (hint1.sub hint2) hint_g2.integrable,
      integral_sub (f := fun _ ↦ t ^ 2 * (1 : ℝ)) (g := fun u ↦ (2 * t) * ‖g u‖) hint1 hint2,
      integral_const_mul, integral_const_mul]
    simp only [setIntegral_const, smul_eq_mul, mul_one, hvol]; ring
  rw [hexp] at hquad
  have hcs : I1 ^ 2 ≤ Real.pi * I2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcalc : t ^ 2 * Real.pi - 2 * t * I1 + I2 = I2 - I1 ^ 2 / Real.pi := by
      dsimp only [t]; field_simp [hpi.ne']; ring
    rw [hcalc] at hquad
    exact (div_le_iff₀ hpi).mp (sub_nonneg.mp hquad) |>.trans_eq (mul_comm _ _)
  calc ‖g 0‖ ^ 2
      ≤ (Real.pi⁻¹ * I1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = Real.pi⁻¹ ^ 2 * I1 ^ 2 := mul_pow _ _ _
    _ ≤ Real.pi⁻¹ ^ 2 * (Real.pi * I2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = Real.pi⁻¹ * I2 := by field_simp [Real.pi_ne_zero]

/-- **Mean-Value `L²` Evaluation Bound on `ℍ`**: for `h` holomorphic on `{0 < im}`,
`z₀ : ℍ`, and `0 < R < z₀.im`,
`‖h z₀‖² ≤ (π R²)⁻¹ ∫_{|w - z₀| < R} ‖h w‖² w.im² dvol(w)`. -/
theorem holomorphic_uhp_ball_sq_mean_value {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (z₀ : UpperHalfPlane) {R : ℝ}
    (hR : 0 < R) (hRz : R < z₀.im) :
    ‖h (z₀ : ℂ)‖ ^ 2 ≤ (Real.pi * R ^ 2)⁻¹ *
      ∫ w in {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}, ‖h (w : ℂ)‖ ^ 2 * w.im ^ 2 := by
  let g : ℂ → ℂ := fun u ↦ h ((z₀ : ℂ) + (R : ℂ) * u)
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ (fun u ↦ (z₀ : ℂ) + (R : ℂ) * u) ⁻¹' {z : ℂ | 0 < z.im} := by
    intro u hu
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    have hnorm : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans (by simpa [dist_zero_right] using hu)
    nlinarith [neg_abs_le u.im]
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    hh.comp ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).differentiableOn hsub
  have hunit := holomorphic_unitBall_sq_mean_value hg_diff
  simp only [g, mul_zero, add_zero] at hunit
  let φ : ℂ → ℂ := fun u ↦ (z₀ : ℂ) + (R : ℂ) * u
  let Fφ : ℂ →L[ℝ] ℂ := (((R : ℂ) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)
  have hF_deriv (u : ℂ) : HasFDerivWithinAt φ Fφ (Metric.ball (0 : ℂ) 1) u := by
    have hd : HasDerivAt φ (R : ℂ) u := by
      simpa [φ] using (hasDerivAt_const u (z₀ : ℂ)).fun_add ((hasDerivAt_id u).const_mul (R : ℂ))
    exact (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (ContinuousLinearMap.ext fun x ↦ by simp [Fφ, smul_eq_mul, mul_comm]) |>.hasFDerivWithinAt
  have hdet : |Fφ.det| = R ^ 2 := by
    have hd : Fφ.det = R ^ 2 := by
      change LinearMap.det (((R : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ) = _
      rw [LinearMap.det_restrictScalars, LinearMap.det_smul, Module.finrank_self, pow_one,
        LinearMap.det_id, mul_one, Algebra.norm_complex_eq]
      simp [Complex.normSq_ofReal, sq]
    rw [hd, abs_of_nonneg (sq_nonneg R)]
  have himage : φ '' Metric.ball (0 : ℂ) 1 = Metric.ball (z₀ : ℂ) R := by
    ext z; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] using
        mul_lt_mul_of_pos_left hu hR
    · intro hz
      refine ⟨(z - (z₀ : ℂ)) / (R : ℂ), ?_, by field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring⟩
      rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hz
  have hinj : Set.InjOn φ (Metric.ball (0 : ℂ) 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel h)
  have hball_eq : ∫ w in Metric.ball (z₀ : ℂ) R, ‖h w‖ ^ 2 =
      R ^ 2 * ∫ u in Metric.ball (0 : ℂ) 1, ‖h (φ u)‖ ^ 2 := by
    rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun u _ ↦ hF_deriv u) hinj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
    rw [hdet, smul_eq_mul]
  have huhp_eq : ∫ w in {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}, ‖h (w : ℂ)‖ ^ 2 * w.im ^ 2 =
      ∫ z in Metric.ball (z₀ : ℂ) R, ‖h z‖ ^ 2 := by
    let S : Set UpperHalfPlane := {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}
    have hS_meas : MeasurableSet S := (isOpen_lt (continuous_dist.comp
      (UpperHalfPlane.continuous_coe.prodMk continuous_const)) continuous_const).measurableSet
    rw [← integral_indicator hS_meas, integral_uhp_eq_setIntegral]
    have hball_sub : Metric.ball (z₀ : ℂ) R ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
      have him : |z.im - z₀.im| ≤ dist z (z₀ : ℂ) := by
        simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
          (Complex.abs_im_le_norm (z - (z₀ : ℂ))).trans_eq (dist_eq_norm z (z₀ : ℂ)).symm
      change 0 < z.im
      linarith [neg_abs_le (z.im - z₀.im), Metric.mem_ball.mp hz, hRz]
    rw [← integral_indicator measurableSet_ball]
    have hrest : ∫ z in {z : ℂ | 0 < z.im},
          (z.im⁻¹ ^ 2 : ℝ) • S.indicator (fun w : UpperHalfPlane ↦ ‖h (w : ℂ)‖ ^ 2 * w.im ^ 2)
            (UpperHalfPlane.ofComplex z) =
        ∫ z in {z : ℂ | 0 < z.im}, (Metric.ball (z₀ : ℂ) R).indicator (fun z : ℂ ↦ ‖h z‖ ^ 2) z := by
      refine setIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_im).measurableSet
        fun z hz ↦ ?_
      have hof : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
      by_cases hzB : z ∈ Metric.ball (z₀ : ℂ) R
      · have hzS : UpperHalfPlane.ofComplex z ∈ S := by simpa [S, hof, Metric.mem_ball] using hzB
        rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzB, hof, smul_eq_mul]
        change z.im⁻¹ ^ 2 * (‖h z‖ ^ 2 * z.im ^ 2) = ‖h z‖ ^ 2
        field_simp [(Set.mem_ofPred_eq.mp hz).ne']
      · have hzS : UpperHalfPlane.ofComplex z ∉ S := by simpa [S, hof, Metric.mem_ball] using hzB
        rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzB, smul_zero]
    rw [hrest, setIntegral_indicator measurableSet_ball,
      Set.inter_eq_right.mpr hball_sub, integral_indicator measurableSet_ball]
  rw [huhp_eq, hball_eq]
  calc ‖h (z₀ : ℂ)‖ ^ 2
      ≤ Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖h (φ u)‖ ^ 2 := hunit
    _ = (Real.pi * R ^ 2)⁻¹ * (R ^ 2 * ∫ u in Metric.ball (0 : ℂ) 1, ‖h (φ u)‖ ^ 2) := by
          field_simp [hR.ne', Real.pi_ne_zero]

end MeanValueBound

end Lib.HilbertGalois.Carayol
