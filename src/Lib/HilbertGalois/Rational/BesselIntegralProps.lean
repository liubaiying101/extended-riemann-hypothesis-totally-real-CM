module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Properties of the Bessel-free integral `besselIntegral`

* `besselIntegralAt_eq_besselIntegral`: vertical-shift invariance in `y > 0` via `∂_y = i ∂_x` + FTC.
* `besselIntegral_eq_zero_of_nonpos`: vanishing for `α ≤ 0`, `β ≥ 0` by sending `y → +∞`.
* `besselIntegral_scale`: `besselIntegral k α β = λ^{1 - k} besselIntegral k (λ α) (β / λ)` via `x = λ u`.
* `norm_besselIntegral_le`: uniform bound `‖besselIntegral k α β‖ ≤ C α^{k - 1}` (at `y = 1 / α`,
  independent of `β ≥ 0`).
* `conj_besselIntegral`: `conj(besselIntegral k α β) = (-1)^k besselIntegral k α β` via `x ↦ -x`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace Lib.HilbertGalois.Rational

private def besselFun (k : ℕ) (α β : ℝ) (z : ℂ) : ℂ :=
  z ^ (-(k : ℤ)) *
    Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * z + (β : ℂ) / z))

private def besselFunDeriv (k : ℕ) (α β : ℝ) (z : ℂ) : ℂ :=
  (-(k : ℂ) * z⁻¹ - 2 * Real.pi * Complex.I * ((α : ℂ) - (β : ℂ) / z ^ 2)) *
    besselFun k α β z

private lemma line_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 :=
  ne_of_apply_ne Complex.im (by simp [hy])

private lemma continuous_line_besselFun (k : ℕ) (α β : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ ↦ besselFun k α β ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hz : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun x ↦ line_ne_zero x hy
  have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine (hline.zpow₀ _ (fun x ↦ Or.inl (hz x))).mul (Complex.continuous_exp.comp ?_)
  exact continuous_const.mul ((continuous_const.mul hline).add (continuous_const.div hline hz))

private lemma continuous_line_besselFunDeriv (k : ℕ) (α β : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ ↦ besselFunDeriv k α β ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hz : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun x ↦ line_ne_zero x hy
  have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine Continuous.mul ?_ (continuous_line_besselFun k α β hy)
  refine (continuous_const.mul (hline.inv₀ hz)).sub (continuous_const.mul ?_)
  exact continuous_const.sub (continuous_const.div (hline.pow 2) (fun x ↦ pow_ne_zero 2 (hz x)))

private lemma hasDerivAt_besselFun (k : ℕ) (α β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (besselFun k α β) (besselFunDeriv k α β z) z := by
  have hp := hasDerivAt_zpow (-(k : ℤ)) z (Or.inl hz)
  have harg1 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w + (β : ℂ) / w)
      ((α : ℂ) * 1 + (β : ℂ) * -(z ^ 2)⁻¹) z := by
    have hb : HasDerivAt (fun w : ℂ ↦ (β : ℂ) / w) ((β : ℂ) * -(z ^ 2)⁻¹) z := by
      simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul (β : ℂ)
    exact ((hasDerivAt_id' z).const_mul (α : ℂ)).fun_add hb
  have hexp := (harg1.const_mul (-2 * Real.pi * Complex.I)).cexp
  refine (hp.fun_mul hexp).congr_deriv ?_
  simp only [besselFunDeriv, besselFun, zpow_sub_one₀ hz, Int.cast_neg, Int.cast_natCast,
    div_eq_mul_inv]
  ring

private lemma norm_besselExp_le_of_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) {z : ℂ}
    (hz : 0 < z.im) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * z + (β : ℂ) / z))‖ ≤
      Real.exp (2 * Real.pi * (α * z.im)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * z + (β : ℂ) / z)).re =
      2 * Real.pi * (α * z.im - β * z.im / Complex.normSq z) := by
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.div_im]
    ring
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdiv : 0 ≤ β * z.im / Complex.normSq z :=
    div_nonneg (mul_nonneg hβ hz.le) (Complex.normSq_nonneg z)
  linarith

private lemma norm_zpow_line_le {k : ℕ} (hk2 : 2 ≤ k) {c x y : ℝ} (hc : 0 < c) (hcy : c ≤ y) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖ ≤ c⁻¹ ^ k * (1 + (c⁻¹ * x) ^ 2)⁻¹ := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hcz : c ≤ ‖z‖ := (hcy.trans (le_abs_self y)).trans (by simpa [z] using Complex.abs_im_le_norm z)
  have hsq : c ^ 2 * (1 + (c⁻¹ * x) ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [z, Complex.normSq_add_mul_I]
    rw [show c ^ 2 * (1 + (c⁻¹ * x) ^ 2) = c ^ 2 + x ^ 2 by field_simp [hc.ne']]
    nlinarith
  have hpow : c ^ k * (1 + (c⁻¹ * x) ^ 2) ≤ ‖z‖ ^ k := by
    have hk : k = 2 + (k - 2) := by omega
    conv_lhs => rw [hk, pow_add]
    conv_rhs => rw [hk, pow_add]
    calc c ^ 2 * c ^ (k - 2) * (1 + (c⁻¹ * x) ^ 2)
        = (c ^ 2 * (1 + (c⁻¹ * x) ^ 2)) * c ^ (k - 2) := by ring
      _ ≤ ‖z‖ ^ 2 * ‖z‖ ^ (k - 2) :=
          mul_le_mul hsq (pow_le_pow_left₀ hc.le hcz _) (by positivity) (by positivity)
  rw [norm_zpow, zpow_neg, zpow_natCast]
  calc (‖z‖ ^ k)⁻¹ ≤ (c ^ k * (1 + (c⁻¹ * x) ^ 2))⁻¹ := inv_anti₀ (by positivity) hpow
    _ = c⁻¹ ^ k * (1 + (c⁻¹ * x) ^ 2)⁻¹ := by rw [mul_inv, inv_pow]

private lemma integrable_inv_add_sq_mul {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Integrable (fun x : ℝ ↦ C * (1 + (c⁻¹ * x) ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq.comp_mul_left' (inv_pos.mpr hc).ne').const_mul C

private lemma integrable_line_besselFun {k : ℕ} (hk2 : 2 ≤ k) (α : ℝ) {β y : ℝ}
    (hβ : 0 ≤ β) (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ besselFun k α β ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  refine (integrable_inv_add_sq_mul hy (Real.exp (2 * Real.pi * (α * y)) * y⁻¹ ^ k)).mono
    (continuous_line_besselFun k α β hy.ne').aestronglyMeasurable ?_
  filter_upwards with x
  have h1 := norm_zpow_line_le hk2 hy le_rfl (x := x)
  have h2 := norm_besselExp_le_of_nonneg α hβ (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa)
  simp only [besselFun, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h2 ⊢
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (y⁻¹ ^ k * (1 + (y⁻¹ * x) ^ 2)⁻¹) * Real.exp (2 * Real.pi * (α * y)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma norm_besselFunDeriv_le {k : ℕ} (hk2 : 2 ≤ k) (α : ℝ) {β c x y : ℝ}
    (hβ : 0 ≤ β) (hc : 0 < c) (hcy : c ≤ y) (hyM : y ≤ 3 * c) :
    ‖besselFunDeriv k α β ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (((k : ℝ) * c⁻¹ + 2 * Real.pi * (|α| + β * c⁻¹ ^ 2)) *
        Real.exp (2 * Real.pi * (|α| * (3 * c))) * c⁻¹ ^ k) * (1 + (c⁻¹ * x) ^ 2)⁻¹ := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hy : 0 < y := hc.trans_le hcy
  have hcz : c ≤ ‖z‖ := (hcy.trans (le_abs_self y)).trans (by simpa [z] using Complex.abs_im_le_norm z)
  have hzinv : ‖z⁻¹‖ ≤ c⁻¹ := by rw [norm_inv]; exact inv_anti₀ hc hcz
  have hpref : ‖-(k : ℂ) * z⁻¹ - 2 * Real.pi * Complex.I * ((α : ℂ) - (β : ℂ) / z ^ 2)‖ ≤
      (k : ℝ) * c⁻¹ + 2 * Real.pi * (|α| + β * c⁻¹ ^ 2) := by
    have hpi : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    have hz2 : ‖(β : ℂ) / z ^ 2‖ ≤ β * c⁻¹ ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ, div_eq_mul_inv]
      gcongr; rw [← inv_pow, ← norm_inv]; exact pow_le_pow_left₀ (by positivity) hzinv 2
    calc _ ≤ ‖-(k : ℂ) * z⁻¹‖ + ‖2 * Real.pi * Complex.I * ((α : ℂ) - (β : ℂ) / z ^ 2)‖ := norm_sub_le _ _
      _ ≤ (k : ℝ) * c⁻¹ + 2 * Real.pi * (|α| + β * c⁻¹ ^ 2) := by
          gcongr
          · rw [norm_mul, norm_neg, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left hzinv (by positivity)
          · rw [norm_mul, hpi]
            gcongr
            calc ‖(α : ℂ) - (β : ℂ) / z ^ 2‖ ≤ ‖(α : ℂ)‖ + ‖(β : ℂ) / z ^ 2‖ := norm_sub_le _ _
              _ ≤ |α| + β * c⁻¹ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((α : ℂ) * z + (β : ℂ) / z))‖ ≤
      Real.exp (2 * Real.pi * (|α| * (3 * c))) := by
    refine (norm_besselExp_le_of_nonneg α hβ (z := z) (by simpa [z])).trans ?_
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc α * z.im = α * y := by simp [z]
      _ ≤ |α| * (3 * c) := mul_le_mul (le_abs_self α) hyM hy.le (abs_nonneg α)
  have hpow := norm_zpow_line_le hk2 hc hcy (x := x)
  rw [besselFunDeriv, norm_mul, besselFun, norm_mul]
  calc _ ≤ ((k : ℝ) * c⁻¹ + 2 * Real.pi * (|α| + β * c⁻¹ ^ 2)) *
          ((c⁻¹ ^ k * (1 + (c⁻¹ * x) ^ 2)⁻¹) * Real.exp (2 * Real.pi * (|α| * (3 * c)))) := by gcongr
    _ = _ := by ring

private lemma integrable_line_besselFunDeriv {k : ℕ} (hk2 : 2 ≤ k) (α : ℝ) {β y : ℝ}
    (hβ : 0 ≤ β) (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ besselFunDeriv k α β ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  let C : ℝ := ((k : ℝ) * y⁻¹ + 2 * Real.pi * (|α| + β * y⁻¹ ^ 2)) *
    Real.exp (2 * Real.pi * (|α| * (3 * y))) * y⁻¹ ^ k
  refine (integrable_inv_add_sq_mul hy C).mono
    (continuous_line_besselFunDeriv k α β hy.ne').aestronglyMeasurable ?_
  filter_upwards with x
  have h := norm_besselFunDeriv_le hk2 α hβ hy le_rfl (by linarith) (x := x)
  rwa [Real.norm_of_nonneg (by positivity)]

private lemma hasDerivAt_besselIntegralAt {k : ℕ} (hk2 : 2 ≤ k) (α : ℝ) {β y₀ : ℝ}
    (hβ : 0 ≤ β) (hy₀ : 0 < y₀) :
    HasDerivAt (besselIntegralAt k α β) 0 y₀ := by
  let c : ℝ := y₀ / 2
  have hc_def : c = y₀ / 2 := rfl
  have hc : 0 < c := half_pos hy₀
  let s : Set ℝ := Metric.ball y₀ c
  have hs : ∀ y ∈ s, c ≤ y ∧ y ≤ 3 * c := fun y hy ↦ by
    have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this
    exact ⟨by linarith [hc_def], by linarith [hc_def]⟩
  let F : ℝ → ℝ → ℂ := fun y x ↦ besselFun k α β ((x : ℂ) + (y : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun y x ↦ besselFunDeriv k α β ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I
  let C : ℝ := ((k : ℝ) * c⁻¹ + 2 * Real.pi * (|α| + β * c⁻¹ ^ 2)) *
    Real.exp (2 * Real.pi * (|α| * (3 * c))) * c⁻¹ ^ k
  have h_par := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := y₀) (s := s) (bound := fun x ↦ C * (1 + (c⁻¹ * x) ^ 2)⁻¹)
    (Metric.ball_mem_nhds y₀ hc) ?_ ?_ ?_ ?_ (integrable_inv_add_sq_mul hc C) ?_
  · have hint0 : ∫ x : ℝ, F' y₀ x = 0 := by
      have hderiv_x : ∀ x : ℝ, HasDerivAt (F y₀) (besselFunDeriv k α β ((x : ℂ) + (y₀ : ℂ) * Complex.I)) x := by
        intro x
        have hz : (x : ℂ) + (y₀ : ℂ) * Complex.I ≠ 0 := line_ne_zero x hy₀.ne'
        have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * Complex.I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * Complex.I)
        simpa [F, Function.comp_def, one_smul] using (hasDerivAt_besselFun k α β hz).scomp x hx
      have hftc := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv_x
        (integrable_line_besselFunDeriv hk2 α hβ hy₀) (integrable_line_besselFun hk2 α hβ hy₀)
      simp only [F', integral_mul_const, hftc, zero_mul]
    rw [hint0] at h_par; exact h_par.2
  · filter_upwards [Metric.ball_mem_nhds y₀ hc] with y hy
    exact (continuous_line_besselFun k α β (hc.trans_le (hs y hy).1).ne').aestronglyMeasurable
  · exact integrable_line_besselFun hk2 α hβ hy₀
  · exact ((continuous_line_besselFunDeriv k α β hy₀.ne').mul continuous_const).aestronglyMeasurable
  · filter_upwards with x y hy
    dsimp only [F']
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_besselFunDeriv_le hk2 α hβ hc (hs y hy).1 (hs y hy).2
  · filter_upwards with x y hy
    have hz := line_ne_zero x (hc.trans_le (hs y hy).1).ne'
    have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
    simpa [F, F', Function.comp_def, smul_eq_mul, mul_comm] using
      (hasDerivAt_besselFun k α β hz).scomp y hline

/-- Vertical-shift invariance: `besselIntegralAt k α β y` is independent of `y > 0` (`3 ≤ k`). -/
theorem besselIntegralAt_eq_besselIntegral {k : ℕ} (hk3 : 3 ≤ k) (α : ℝ) {β y : ℝ}
    (hβ : 0 ≤ β) (hy : 0 < y) :
    besselIntegralAt k α β y = besselIntegral k α β := by
  have hk2 : 2 ≤ k := by omega
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (besselIntegralAt k α β) 0 t :=
    fun t ht ↦ hasDerivAt_besselIntegralAt hk2 α hβ ht
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) hy (Set.mem_Ioi.mpr one_pos)

private lemma integrable_norm_line_zpow {k : ℕ} (hk2 : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖) := by
  refine (integrable_inv_add_sq_mul hy (y⁻¹ ^ k)).mono ?_ ?_
  · have hz : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun x ↦ line_ne_zero x hy.ne'
    exact ((Complex.continuous_ofReal.add continuous_const).zpow₀ _ (fun x ↦ Or.inl (hz x))).norm.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact norm_zpow_line_le hk2 hy le_rfl

private lemma integral_norm_line_zpow (k : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖ =
      y ^ (1 - (k : ℤ)) * ∫ u : ℝ, ‖((u : ℂ) + Complex.I) ^ (-(k : ℤ))‖ := by
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ ↦ ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖) y
  rw [abs_of_pos (inv_pos.mpr hy), smul_eq_mul] at hsub
  have hmul : ∫ x : ℝ, ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖ =
      y * ∫ u : ℝ, ‖(((y * u : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖ := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  rw [hmul]
  have heq : (fun u : ℝ ↦ ‖(((y * u : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖) =
      fun u : ℝ ↦ y ^ (-(k : ℤ)) * ‖((u : ℂ) + Complex.I) ^ (-(k : ℤ))‖ := by
    ext u
    have hfac : ((y * u : ℝ) : ℂ) + (y : ℂ) * Complex.I = (y : ℂ) * ((u : ℂ) + Complex.I) := by
      push_cast; ring
    rw [hfac, mul_zpow, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hy.le]
  rw [heq, integral_const_mul, ← mul_assoc, ← zpow_one_add₀ hy.ne',
    show (1 : ℤ) + -(k : ℤ) = 1 - (k : ℤ) by ring]

/-- Vanishing of `besselIntegral k α β` for `α ≤ 0` and `β ≥ 0` (send `y → +∞`). -/
theorem besselIntegral_eq_zero_of_nonpos {k : ℕ} (hk3 : 3 ≤ k) {α β : ℝ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) :
    besselIntegral k α β = 0 := by
  have hk2 : 2 ≤ k := by omega
  let M : ℝ := ∫ u : ℝ, ‖((u : ℂ) + Complex.I) ^ (-(k : ℤ))‖
  have hbound : ∀ y : ℝ, 0 < y → ‖besselIntegral k α β‖ ≤ y ^ (1 - (k : ℤ)) * M := by
    intro y hy
    rw [← besselIntegralAt_eq_besselIntegral hk3 α hβ hy]
    calc ‖besselIntegralAt k α β y‖
        ≤ ∫ x : ℝ, ‖besselFun k α β ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, ‖((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ))‖ := by
          refine integral_mono (integrable_line_besselFun hk2 α hβ hy).norm
            (integrable_norm_line_zpow hk2 hy) fun x ↦ ?_
          have h2 := norm_besselExp_le_of_nonneg α hβ (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa)
          have hexp1 : Real.exp (2 * Real.pi * (α * ((x : ℂ) + (y : ℂ) * Complex.I).im)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
            rw [this]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hα hy.le)
          rw [besselFun, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (h2.trans hexp1)
      _ = y ^ (1 - (k : ℤ)) * M := integral_norm_line_zpow k hy
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  by_contra! hpos
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ‖besselIntegral k α β‖)
  have hy : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have h1 := hbound (N + 1 : ℝ) hy
  have hk_pow : (N + 1 : ℝ) ^ (1 - (k : ℤ)) ≤ (N + 1 : ℝ)⁻¹ := by
    rw [show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact inv_anti₀ hy (le_self_pow₀ (by linarith : (1 : ℝ) ≤ N + 1) (by omega))
  have h2 : (N + 1 : ℝ) ^ (1 - (k : ℤ)) * M ≤ (N + 1 : ℝ)⁻¹ * M :=
    mul_le_mul_of_nonneg_right hk_pow hM
  have h3 : (N + 1 : ℝ)⁻¹ * M < ‖besselIntegral k α β‖ := by
    rw [inv_mul_lt_iff₀ hy, ← div_lt_iff₀ hpos]; linarith
  linarith

private lemma besselIntegral_eq_integral (k : ℕ) (α β : ℝ) :
    besselIntegral k α β = ∫ x : ℝ, besselFun k α β ((x : ℂ) + Complex.I) := by
  simp [besselIntegral, besselIntegralAt, besselFun]

/-- Bessel-free scaling law `I₁(k, α, β) = λ^{1 - k} I₁(k, λ α, β / λ)` (`λ > 0`, `β ≥ 0`). -/
theorem besselIntegral_scale {k : ℕ} (hk3 : 3 ≤ k) (α : ℝ) {β lam : ℝ}
    (hβ : 0 ≤ β) (hlam : 0 < lam) :
    besselIntegral k α β = (lam : ℂ) ^ (1 - (k : ℤ)) * besselIntegral k (lam * α) (β / lam) := by
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ ↦ besselFun k α β ((x : ℂ) + Complex.I)) lam
  rw [abs_of_pos (inv_pos.mpr hlam), Complex.real_smul] at hsub
  have h1 : besselIntegral k α β =
      (lam : ℂ) * ∫ u : ℝ, besselFun k α β (((lam * u : ℝ) : ℂ) + Complex.I) := by
    rw [besselIntegral_eq_integral, hsub, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hlam.ne', Complex.ofReal_one, one_mul]
  have heq : (fun u : ℝ ↦ besselFun k α β (((lam * u : ℝ) : ℂ) + Complex.I)) =
      fun u : ℝ ↦ (lam : ℂ) ^ (-(k : ℤ)) *
        besselFun k (lam * α) (β / lam) ((u : ℂ) + ((lam⁻¹ : ℝ) : ℂ) * Complex.I) := by
    ext u
    have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hfac : ((lam * u : ℝ) : ℂ) + Complex.I =
        (lam : ℂ) * ((u : ℂ) + ((lam⁻¹ : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlamc, one_mul]
    simp only [besselFun, hfac, mul_zpow, mul_assoc]
    congr 2
    congr 1
    push_cast
    field_simp [hlamc]
  rw [h1, heq, integral_const_mul, ← mul_assoc, ← zpow_one_add₀ (Complex.ofReal_ne_zero.mpr hlam.ne'),
    show (1 + -(k : ℤ)) = 1 - (k : ℤ) by ring]
  exact congrArg ((lam : ℂ) ^ (1 - (k : ℤ)) * ·)
    (besselIntegralAt_eq_besselIntegral hk3 (lam * α) (div_nonneg hβ hlam.le) (inv_pos.mpr hlam))

/-- Uniform `β`-independent bound `‖besselIntegral k α β‖ ≤ C α^{k - 1}` for `α > 0`, `β ≥ 0`. -/
theorem norm_besselIntegral_le {k : ℕ} (hk3 : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 ≤ β →
      ‖besselIntegral k α β‖ ≤ C * α ^ (k - 1) := by
  have hk2 : 2 ≤ k := by omega
  let M : ℝ := ∫ u : ℝ, ‖((u : ℂ) + Complex.I) ^ (-(k : ℤ))‖
  refine ⟨Real.exp (2 * Real.pi) * M + 1, by have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _; positivity, ?_⟩
  intro α hα β hβ
  rw [besselIntegral_scale hk3 α hβ (inv_pos.mpr hα)]
  have hnorm_lam : ‖((α⁻¹ : ℝ) : ℂ) ^ (1 - (k : ℤ))‖ = α ^ (k - 1) := by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hα).le,
      show (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  have hnorm_int : ‖besselIntegral k (α⁻¹ * α) (β / α⁻¹)‖ ≤ Real.exp (2 * Real.pi) * M := by
    rw [inv_mul_cancel₀ hα.ne']
    calc ‖besselIntegral k 1 (β / α⁻¹)‖
        ≤ ∫ u : ℝ, ‖besselFun k 1 (β / α⁻¹) ((u : ℂ) + (1 : ℝ) * Complex.I)‖ := by
          simpa [besselIntegral, besselIntegralAt, besselFun] using
            norm_integral_le_integral_norm (fun u : ℝ ↦ besselFun k 1 (β / α⁻¹) ((u : ℂ) + (1 : ℝ) * Complex.I))
      _ ≤ ∫ u : ℝ, Real.exp (2 * Real.pi) * ‖((u : ℂ) + Complex.I) ^ (-(k : ℤ))‖ := by
          refine integral_mono (integrable_line_besselFun hk2 1 (div_nonneg hβ (inv_pos.mpr hα).le) one_pos).norm
            (by simpa using (integrable_norm_line_zpow hk2 one_pos).const_mul (Real.exp (2 * Real.pi))) fun u ↦ ?_
          have h2 := norm_besselExp_le_of_nonneg 1 (div_nonneg hβ (inv_pos.mpr hα).le)
            (z := (u : ℂ) + (1 : ℝ) * Complex.I) (by simp)
          rw [besselFun, norm_mul, mul_comm (Real.exp (2 * Real.pi))]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, mul_one,
            Complex.ofReal_one, one_mul] at h2 ⊢
          exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = Real.exp (2 * Real.pi) * M := integral_const_mul _ _
  rw [norm_mul, hnorm_lam]
  calc α ^ (k - 1) * ‖besselIntegral k (α⁻¹ * α) (β / α⁻¹)‖
      ≤ α ^ (k - 1) * (Real.exp (2 * Real.pi) * M + 1) :=
        mul_le_mul_of_nonneg_left (hnorm_int.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = (Real.exp (2 * Real.pi) * M + 1) * α ^ (k - 1) := mul_comm _ _

/-- Complex conjugation law `conj(besselIntegral k α β) = (-1)^k besselIntegral k α β`. -/
theorem conj_besselIntegral {k : ℕ} (hk3 : 3 ≤ k) (α β : ℝ) :
    starRingEnd ℂ (besselIntegral k α β) = (-1 : ℂ) ^ k * besselIntegral k α β := by
  let _ := hk3; rw [besselIntegral_eq_integral, ← integral_conj]
  have heq : (fun x : ℝ ↦ starRingEnd ℂ (besselFun k α β ((x : ℂ) + Complex.I))) =
      fun x : ℝ ↦ (-1 : ℂ) ^ k * besselFun k α β (((-x : ℝ) : ℂ) + Complex.I) := by
    ext x
    have hconj : starRingEnd ℂ ((x : ℂ) + Complex.I) = -(((-x : ℝ) : ℂ) + Complex.I) := by
      simp [Complex.conj_ofReal]; ring
    have hpow : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast]; rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h]
    simp only [besselFun, map_mul, map_zpow₀, ← Complex.exp_conj, hconj, mul_zpow,
      show -(((-x : ℝ) : ℂ) + Complex.I) = (-1 : ℂ) * (((-x : ℝ) : ℂ) + Complex.I) by ring,
      hpow, mul_assoc]
    congr 3
    simp only [map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_add, map_mul, map_div₀, hconj]
    rw [div_neg]; ring
  rw [heq, integral_const_mul]
  simpa [abs_one, one_smul] using congrArg ((-1 : ℂ) ^ k * ·)
    (MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ ↦ besselFun k α β ((x : ℂ) + Complex.I)) (-1))

end Lib.HilbertGalois.Rational
