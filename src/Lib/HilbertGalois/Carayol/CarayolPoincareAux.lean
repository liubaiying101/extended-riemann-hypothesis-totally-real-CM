module

public import Lib.HilbertGalois.Carayol.CarayolBergman1D
public import Lib.HilbertGalois.Carayol.CarayolCentralUnits
import Lib.HilbertGalois.Carayol.CarayolGammaBar
import Lib.HilbertGalois.Carayol.CarayolUnitaryWeight
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Central Weight Parity, `L¹` Mean-Value Bound, and Poincaré Kernel Term

Provides building blocks for `CarayolPoincareSeries`:
1. `centralSign` and `indefQuatForms_eq_bot_of_centralSign_ne_one`: central unit character `±1`
   on `Z_K = centralStab D K`, forcing `IndefQuatForms = ⊥` unless `centralSign = 1` on `Z_K`.
2. `holomorphic_uhp_ball_norm_mean_value`: `L¹` disk mean-value bound on `ℍ` for locally uniform
   convergence of Poincaré–Bergman series.
3. `plusCentralStab`, `PlusBar`, and `poincareSlashRep` (`D⁺`-cocycle & `Z_K`-invariance).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section CentralParity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Central unit character `∏_τ τ(z)^{c_w - 2}` on `z ∈ Fˣ`. -/
def centralSign (c_w : ℤ) (z : Fˣ) : ℂ :=
  ∏ τ : InfinitePlace F, (realEmb τ z.val : ℂ) ^ (c_w - 2)

lemma centralSign_mul (c_w : ℤ) (z₁ z₂ : Fˣ) :
    centralSign c_w (z₁ * z₂) = centralSign c_w z₁ * centralSign c_w z₂ := by
  simp only [centralSign, Units.val_mul, map_mul, Complex.ofReal_mul, mul_zpow,
    Finset.prod_mul_distrib]

lemma centralSign_inv (c_w : ℤ) (z : Fˣ) :
    centralSign c_w z⁻¹ = (centralSign c_w z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← centralSign_mul, inv_mul_cancel]
  simp [centralSign]

lemma centralSign_sq_eq_one_of_mem_centralStab {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic}
    (hK : K ≤ D.adelicOrderUnits 𝒪) (c_w : ℤ) {z : Fˣ} (hz : z ∈ centralStab D K) :
    (centralSign c_w z) ^ 2 = 1 := by
  let γz : gammaStab D τ₀ K 1 :=
    ⟨⟨centralUnit D z, centralUnit_mem_plusGroup D τ₀ z⟩, centralUnit_mem_gammaStab D τ₀ K 1 hz⟩
  have h1 := prod_realEmb_nrd_eq_one_of_gammaStab hindef hK 1 γz
  have hn : (∏ τ : InfinitePlace F, realEmb τ z.val) ^ 2 = 1 := by
    simpa [γz, nrd_centralUnit, map_pow, Finset.prod_pow] using h1
  calc (centralSign c_w z) ^ 2
      = ∏ τ : InfinitePlace F, ((realEmb τ z.val : ℂ) ^ 2) ^ (c_w - 2) := by
          simp only [centralSign, ← Finset.prod_pow]; refine Finset.prod_congr rfl fun τ _ ↦ ?_
          rw [← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ), _root_.zpow_mul, zpow_natCast]
    _ = ((∏ τ : InfinitePlace F, realEmb τ z.val) ^ 2 : ℝ) ^ (c_w - 2) := by
          norm_cast; rw [Finset.prod_zpow, Finset.prod_pow]
    _ = 1 := by rw [hn]; simp

lemma indefQuatForms_eq_bot_of_centralSign_ne_one (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic} (hK : K ≤ D.adelicOrderUnits 𝒪)
    (hneg : ∃ z ∈ centralStab D K, centralSign c_w z ≠ 1) :
    IndefQuatForms D τ₀ hsplit w K = ⊥ := by
  obtain ⟨z, hz, hz_ne⟩ := hneg
  have hsq : centralSign c_w z = -1 :=
    (sq_eq_one_iff.mp (centralSign_sq_eq_one_of_mem_centralStab hindef hK c_w hz)).resolve_left hz_ne
  rw [Submodule.eq_bot_iff]; intro f hf; funext u g
  have hcomm_g : D.diagEmb (centralUnit D z) * g = g * D.diagEmb (centralUnit D z) := by
    have h := centralUnit_comm D z g
    rw [mul_assoc] at h
    exact inv_mul_eq_iff_eq_mul.mp h
  have hslash := hf.1 (centralUnit D z) (centralUnit_mem_plusGroup D τ₀ z) g u
  rw [show (fun x ↦ f x (D.diagEmb (centralUnit D z) * g)) = (fun x ↦ f x g) from
    funext fun x ↦ by rw [hcomm_g]; exact hf.2.1 _ hz x g] at hslash
  have hz0 : (realEmb τ₀ z.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb τ₀)).mpr z.ne_zero)
  have hsl : indefSlash D τ₀ hsplit w (centralUnit D z) (fun x ↦ f x g) u =
      ((realEmb τ₀ z.val : ℂ) ^ (2 - c_w)) • f u g := by
    let φ := Classical.choice hsplit
    have hmat : (D.toGL2Real τ₀ hsplit (centralUnit D z) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.scalar (Fin 2) (realEmb τ₀ z.val) := by
      change φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier z.val)) = _
      rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier z.val) =
          algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ z.val) by ext <;> simp [quatMap], φ.commutes]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (centralUnit D z)) u = (realEmb τ₀ z.val : ℂ) := by
      simp [UpperHalfPlane.denom, hmat, Matrix.scalar_apply]
    simp only [indefSlash, nrd_centralUnit, map_pow, Complex.ofReal_pow, toGL2Real_centralUnit, hden]
    congr 1
    rw [← zpow_natCast _ 2, ← _root_.zpow_mul, ← zpow_add₀ hz0]
    congr 1; push_cast; linarith [hw_par τ₀]
  have hrep : D.indefWeightRep τ₀ w (centralUnit D z) (f u g) =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 z.val : ℂ) ^ (c_w - 2)) • f u g := by
    dsimp only [centralUnit]; rw [indefWeightRep_centralUnit]
    congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have : 2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ) = c_w - 2 := by
      have := hw_ge τ.1; have := hw_par τ.1; omega
    rw [this]
  rw [hsl, hrep] at hslash
  have hm := congrArg (((realEmb τ₀ z.val : ℂ) ^ (c_w - 2)) • ·) hslash
  have hprod : (realEmb τ₀ z.val : ℂ) ^ (c_w - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 z.val : ℂ) ^ (c_w - 2) =
      centralSign c_w z := by
    rw [centralSign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
    congr 1
    exact Finset.prod_bij (fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) _ ↦ τ.1)
      (fun τ _ ↦ Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun τ hτ ↦ ⟨⟨τ, (Finset.mem_erase.mp hτ).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [smul_smul, ← zpow_add₀ hz0, show (c_w - 2) + (2 - c_w) = 0 by ring, zpow_zero, one_smul,
    smul_smul, hprod, hsq, neg_one_smul] at hm
  have h2 : (2 : ℂ) • f u g = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end CentralParity

section NormMeanValue

private lemma holomorphic_unitBall_norm_mean_value {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1)) :
    ‖g 0‖ ≤ Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ := by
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
        = ‖(2 * Real.pi : ℝ)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ)‖ := by rw [← havg]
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
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    ((continuous_fst.continuousOn.smul (hg_cont.norm.comp hpolar_cont.continuousOn hpol_mem)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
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
  have := mul_le_mul_of_nonneg_left hI1 zero_le_two
  linarith [show (2 : ℝ) * ((2 * Real.pi)⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖) =
    Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖g u‖ by field_simp]

/-- **`L¹` Mean-Value Bound on `ℍ`**: for `h` holomorphic on `{0 < im}`, `z₀ : ℍ`, `0 < R < z₀.im`,
`‖h z₀‖ ≤ (π R²)⁻¹ ∫_{|w - z₀| < R} ‖h w‖ w.im² dvol(w)`. -/
theorem holomorphic_uhp_ball_norm_mean_value {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (z₀ : UpperHalfPlane) {R : ℝ}
    (hR : 0 < R) (hRz : R < z₀.im) :
    ‖h (z₀ : ℂ)‖ ≤ (Real.pi * R ^ 2)⁻¹ *
      ∫ w in {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}, ‖h (w : ℂ)‖ * w.im ^ 2 := by
  let g : ℂ → ℂ := fun u ↦ h ((z₀ : ℂ) + (R : ℂ) * u)
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ (fun u ↦ (z₀ : ℂ) + (R : ℂ) * u) ⁻¹' {z : ℂ | 0 < z.im} := by
    intro u hu
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    have hnorm : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans (by simpa [dist_zero_right] using hu)
    nlinarith [neg_abs_le u.im]
  have hunit : ‖h (z₀ : ℂ)‖ ≤ Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖h ((z₀ : ℂ) + (R : ℂ) * u)‖ := by
    simpa using holomorphic_unitBall_norm_mean_value
      (hh.comp ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).differentiableOn hsub)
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
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] using mul_lt_mul_of_pos_left hu hR
    · intro hz
      refine ⟨(z - (z₀ : ℂ)) / (R : ℂ), ?_, by field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring⟩
      rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hz
  have hinj : Set.InjOn φ (Metric.ball (0 : ℂ) 1) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel h)
  have hball_eq : ∫ w in Metric.ball (z₀ : ℂ) R, ‖h w‖ =
      R ^ 2 * ∫ u in Metric.ball (0 : ℂ) 1, ‖h (φ u)‖ := by
    rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun u _ ↦ hF_deriv u) hinj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ by rw [hdet, smul_eq_mul]
  have huhp_eq : ∫ w in {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}, ‖h (w : ℂ)‖ * w.im ^ 2 =
      ∫ z in Metric.ball (z₀ : ℂ) R, ‖h z‖ := by
    let S : Set UpperHalfPlane := {w : UpperHalfPlane | dist (w : ℂ) (z₀ : ℂ) < R}
    have hS_meas : MeasurableSet S := (isOpen_lt (continuous_dist.comp
      (UpperHalfPlane.continuous_coe.prodMk continuous_const)) continuous_const).measurableSet
    rw [← integral_indicator hS_meas, integral_uhp_eq_setIntegral]
    have hball_sub : Metric.ball (z₀ : ℂ) R ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
      have him : |z.im - z₀.im| ≤ dist z (z₀ : ℂ) := by
        simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
          (Complex.abs_im_le_norm (z - (z₀ : ℂ))).trans_eq (dist_eq_norm z (z₀ : ℂ)).symm
      change 0 < z.im; linarith [neg_abs_le (z.im - z₀.im), Metric.mem_ball.mp hz, hRz]
    rw [← integral_indicator measurableSet_ball]
    have hrest : ∫ z in {z : ℂ | 0 < z.im},
          (z.im⁻¹ ^ 2 : ℝ) • S.indicator (fun w : UpperHalfPlane ↦ ‖h (w : ℂ)‖ * w.im ^ 2)
            (UpperHalfPlane.ofComplex z) =
        ∫ z in {z : ℂ | 0 < z.im}, (Metric.ball (z₀ : ℂ) R).indicator (fun z : ℂ ↦ ‖h z‖) z := by
      refine setIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_im).measurableSet
        fun z hz ↦ ?_
      have hof : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
      by_cases hzB : z ∈ Metric.ball (z₀ : ℂ) R
      · have hzS : UpperHalfPlane.ofComplex z ∈ S := by simpa [S, hof, Metric.mem_ball] using hzB
        rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzB, hof, smul_eq_mul]
        change z.im⁻¹ ^ 2 * (‖h z‖ * z.im ^ 2) = ‖h z‖
        field_simp [(Set.mem_ofPred_eq.mp hz).ne']
      · have hzS : UpperHalfPlane.ofComplex z ∉ S := by simpa [S, hof, Metric.mem_ball] using hzB
        rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzB, smul_zero]
    rw [hrest, setIntegral_indicator measurableSet_ball,
      Set.inter_eq_right.mpr hball_sub, integral_indicator measurableSet_ball]
  rw [huhp_eq, hball_eq]
  calc ‖h (z₀ : ℂ)‖
      ≤ Real.pi⁻¹ * ∫ u in Metric.ball (0 : ℂ) 1, ‖h (φ u)‖ := hunit
    _ = (Real.pi * R ^ 2)⁻¹ * (R ^ 2 * ∫ u in Metric.ball (0 : ℂ) 1, ‖h (φ u)‖) := by
          field_simp [hR.ne', Real.pi_ne_zero]
end NormMeanValue
section PlusBarAndTerm
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
/-- Central subgroup `Z_K ∩ Dˣ⁺` inside `D.plusGroup τ₀`. -/
def plusCentralStab (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) :
    Subgroup (D.plusGroup τ₀) where
  carrier := {δ | ∃ z ∈ centralStab D K, δ.1 = centralUnit D z}
  one_mem' := ⟨1, (centralStab D K).one_mem, by simp [centralUnit]⟩
  mul_mem' := by rintro _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩; exact ⟨z₁ * z₂, (centralStab D K).mul_mem hz₁ hz₂, by change _ * _ = _; rw [h₁, h₂, map_mul]⟩
  inv_mem' := by rintro δ ⟨z, hz, h⟩; exact ⟨z⁻¹, (centralStab D K).inv_mem hz, by change (δ.1)⁻¹ = _; rw [h, map_inv]⟩
instance (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) :
    (plusCentralStab D τ₀ K).Normal where
  conj_mem δ hδ η := by
    rcases hδ with ⟨z, hz, hδz⟩; refine ⟨z, hz, ?_⟩
    change η.1 * δ.1 * (η.1)⁻¹ = centralUnit D z
    rw [hδz]; apply Units.ext
    rw [Units.val_mul, Units.val_mul, show (centralUnit D z).val = algebraMap F D.Carrier z.val from rfl,
      ← Algebra.commutes z.val (η.1 : D.Carrier), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
/-- Global quotient `Dˣ⁺ ⧸ Z_K`. -/
abbrev PlusBar (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) : Type _ :=
  D.plusGroup τ₀ ⧸ plusCentralStab D τ₀ K
/-- Single Poincaré–Bergman slash-weight operator at `δ ∈ Dˣ⁺`, `z, y ∈ ℍ`. -/
def poincareSlashRep (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (w : QuatWeight F) (δ : D.plusGroup τ₀) (z y : UpperHalfPlane) :
    IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w :=
  ((carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit δ.1 • y) z *
      (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
      (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y) ^ (-(w.k τ₀ : ℤ))) •
    LinearMap.id).comp (D.indefWeightRep τ₀ w δ.1⁻¹)
lemma poincareSlashRep_apply (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (δ : D.plusGroup τ₀)
    (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    poincareSlashRep D τ₀ hsplit w δ z y v₀ =
      indefSlash D τ₀ hsplit w δ.1
        (fun u ↦ carayolBergman1D (w.k τ₀) u z • D.indefWeightRep τ₀ w δ.1⁻¹ v₀) y := by
  simp only [poincareSlashRep, indefSlash, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_smul]; congr 1; ring
lemma poincareSlashRep_centralUnit (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (u : Fˣ) (δ : D.plusGroup τ₀) (z y : UpperHalfPlane) :
    poincareSlashRep D τ₀ hsplit w
        (⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * δ) z y =
      (centralSign c_w u)⁻¹ • poincareSlashRep D τ₀ hsplit w δ z y := by
  apply LinearMap.ext; intro v₀; ext i
  have h1 : (⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * δ : D.plusGroup τ₀) =
      δ * ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ := by
    apply Subtype.ext; apply Units.ext
    change algebraMap F D.Carrier u.val * δ.1.val = δ.1.val * algebraMap F D.Carrier u.val
    exact Algebra.commutes u.val δ.1.val
  rw [h1]
  have hact : D.toGL2Real τ₀ hsplit (δ.1 * centralUnit D u) • y = D.toGL2Real τ₀ hsplit δ.1 • y := by
    rw [map_mul, mul_smul, toGL2Real_centralUnit]
  have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (δ.1 * centralUnit D u)) y =
      UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y * (realEmb τ₀ u.val : ℂ) := by
    rw [map_mul, UpperHalfPlane.denom_cocycle_σ, UpperHalfPlane.σ,
      ite_eq_left (toGL2Real_det_pos_of_plus D τ₀ hsplit (centralUnit_mem_plusGroup D τ₀ u)),
      ContinuousAlgEquiv.refl_apply, toGL2Real_centralUnit]
    let φ := Classical.choice hsplit
    have hmat : (D.toGL2Real τ₀ hsplit (centralUnit D u) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.scalar (Fin 2) (realEmb τ₀ u.val) := by
      change φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier u.val)) = _
      rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier u.val) =
          algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ u.val) by ext <;> simp [quatMap], φ.commutes]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    simp [UpperHalfPlane.denom, hmat, Matrix.scalar_apply]
  have hrep_u : D.indefWeightRep τ₀ w (δ.1 * centralUnit D u)⁻¹ v₀ =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 u⁻¹.val : ℂ) ^ (c_w - 2)) •
        D.indefWeightRep τ₀ w δ.1⁻¹ v₀ := by
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp, ← map_inv]
    dsimp only [centralUnit]; rw [indefWeightRep_centralUnit]
    congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have := hw_ge τ.1; have := hw_par τ.1; congr 1; omega
  have hu0 : (realEmb τ₀ u.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb τ₀)).mpr u.ne_zero)
  have hprod : (realEmb τ₀ u.val : ℂ) ^ (2 - c_w) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 u⁻¹.val : ℂ) ^ (c_w - 2) =
      (centralSign c_w u)⁻¹ := by
    rw [← centralSign_inv, centralSign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
    congr 1
    · simp only [Units.val_inv_eq_inv_val, map_inv₀, Complex.ofReal_inv, inv_zpow, ← zpow_neg, neg_sub]
    · exact Finset.prod_bij (fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) _ ↦ τ.1)
        (fun τ _ ↦ Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun τ hτ ↦ ⟨⟨τ, (Finset.mem_erase.mp hτ).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hzpow1 : ((realEmb τ₀ u.val : ℂ) ^ 2) ^ (1 - w.detPow τ₀) *
      (realEmb τ₀ u.val : ℂ) ^ (-(w.k τ₀ : ℤ)) = (realEmb τ₀ u.val : ℂ) ^ (2 - c_w) := by
    rw [← zpow_natCast _ 2, ← _root_.zpow_mul, ← zpow_add₀ hu0]
    congr 1; push_cast; linarith [hw_par τ₀]
  simp only [poincareSlashRep, Subgroup.coe_mul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, Pi.smul_apply, smul_eq_mul]
  rw [hact, hden, hrep_u]
  simp only [Units.val_mul, map_mul, nrd_centralUnit, map_pow, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_zpow, Pi.smul_apply, smul_eq_mul]
  calc _ = ((carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit δ.1 • y) z *
          (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
          (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y) ^ (-(w.k τ₀ : ℤ))) *
          D.indefWeightRep τ₀ w δ.1⁻¹ v₀ i) *
        (((realEmb τ₀ u.val : ℂ) ^ 2) ^ (1 - w.detPow τ₀) *
          (realEmb τ₀ u.val : ℂ) ^ (-(w.k τ₀ : ℤ)) *
          ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 u⁻¹.val : ℂ) ^ (c_w - 2)) := by ring
    _ = _ := by rw [hzpow1, hprod]; ring
lemma poincareSlashRep_slash_left (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (γ δ : D.plusGroup τ₀)
    (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    indefSlash D τ₀ hsplit w γ.1
        (fun u ↦ poincareSlashRep D τ₀ hsplit w (δ * γ⁻¹) z u v₀) y =
      D.indefWeightRep τ₀ w γ.1 (poincareSlashRep D τ₀ hsplit w δ z y v₀) := by
  simp_rw [poincareSlashRep_apply]
  rw [← indefSlash_mul D τ₀ hsplit w (δ * γ⁻¹).2 γ.2,
    show (δ * γ⁻¹).1 * γ.1 = δ.1 from by rw [← Subgroup.coe_mul, inv_mul_cancel_right]]
  have hrep : D.indefWeightRep τ₀ w (δ * γ⁻¹).1⁻¹ v₀ =
      D.indefWeightRep τ₀ w γ.1 (D.indefWeightRep τ₀ w δ.1⁻¹ v₀) := by
    change D.indefWeightRep τ₀ w (δ.1 * γ.1⁻¹)⁻¹ v₀ = _
    rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
  rw [hrep]
  simp only [indefSlash, map_smul]
end PlusBarAndTerm
end Lib.HilbertGalois.Carayol
