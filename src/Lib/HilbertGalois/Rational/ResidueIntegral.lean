module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Contour-free 1D residue integral and 2D archimedean reduction

* `integrable_inv_sq_add_one_pow`: integrability of `(x² + 1)^{-k/2}` on `ℝ` for `k ≥ 2`.
* `integral_sub_zpow_mul_exp`: 1D residue evaluation
  `∫_ℝ (x + i y - z₀)^{-k} exp(-2πi α (x + i y)) dx = [α > 0] ((-2πi)^k / (k-1)!) α^{k-1} e(-α z₀)`
  via periodization + `EisensteinSeries.qExpansion_identity` (no contour integration needed;
  for `α ≤ 0`, shift `y → +∞`).
* `integrable_kernelArch_prod`: Fubini integrability of the 2D `a₁ ≥ 1` kernel integrand on `ℝ × ℝ`.
* `kernelArchIntegral_eq_bessel`: reduces `kernelArchIntegral` to `besselIntegral`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace Lib.HilbertGalois.Rational

private lemma add_mul_I_sub_ne_zero {x y : ℝ} {z₀ : ℂ} (hy : z₀.im < y) :
    (x : ℂ) + (y : ℂ) * Complex.I - z₀ ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him; linarith

private lemma norm_exp_neg_two_pi_I (α x y : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
      Real.exp (2 * Real.pi * α * y) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_add, Complex.mul_re, Complex.mul_im]

private lemma norm_sub_zpow_eq (x y : ℝ) (z₀ : ℂ) (hy : z₀.im < y) (k : ℕ) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I - z₀) ^ (-(k : ℤ))‖ =
      (y - z₀.im) ^ (-(k : ℝ)) * (((x - z₀.re) / (y - z₀.im)) ^ 2 + 1) ^ (-(k : ℝ) / 2) := by
  set δ : ℝ := y - z₀.im; have hδ : 0 < δ := sub_pos.mpr hy
  have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I - z₀‖ ^ 2 = δ ^ 2 * (((x - z₀.re) / δ) ^ 2 + 1) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, δ]
    field_simp [hδ.ne']
  rw [norm_zpow, ← Real.rpow_intCast, show ((-(k : ℤ) : ℤ) : ℝ) = 2 * (-(k : ℝ) / 2) by simp; ring,
    Real.rpow_mul (norm_nonneg _), Real.rpow_two, hsq, Real.mul_rpow (sq_nonneg δ) (by positivity),
    show (δ ^ 2) ^ (-(k : ℝ) / 2) = δ ^ (-(k : ℝ)) by rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]; congr 1; norm_num; ring]

/-- Integrability of `(x² + 1)^{-k/2}` on `ℝ` for `2 ≤ k`. -/
theorem integrable_inv_sq_add_one_pow {k : ℕ} (hk2 : 2 ≤ k) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + 1) ^ (-(k : ℝ) / 2)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  refine integrable_inv_one_add_sq.mono' (((continuous_pow 2).add continuous_const).rpow continuous_const
    fun x ↦ Or.inl (by dsimp; positivity)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc (x ^ 2 + 1) ^ (-(k : ℝ) / 2) ≤ (x ^ 2 + 1) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith)
    _ = (1 + x ^ 2)⁻¹ := by rw [Real.rpow_neg_one, add_comm]

private lemma integrable_sub_zpow_mul_exp {k : ℕ} (hk2 : 2 ≤ k) (α : ℝ) (z₀ : ℂ) {y : ℝ} (hy : z₀.im < y) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I - z₀) ^ (-(k : ℤ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  set δ : ℝ := y - z₀.im; have hδ : 0 < δ := sub_pos.mpr hy
  refine (((((integrable_inv_sq_add_one_pow hk2).comp_div hδ.ne').comp_sub_right z₀.re).const_mul (δ ^ (-(k : ℝ)))).const_mul
    (Real.exp (2 * Real.pi * α * y))).mono'
    ((Continuous.zpow₀ (by fun_prop) _ fun x ↦ Or.inl (add_mul_I_sub_ne_zero hy)).mul (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_exp_neg_two_pi_I, norm_sub_zpow_eq x y z₀ hy k, mul_comm _ (Real.exp _)]

private lemma norm_add_mul_I_zpow_le {x ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ s) (k : ℕ) :
    ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ))‖ ≤ ε ^ (-(k : ℝ)) * ((x / ε) ^ 2 + 1) ^ (-(k : ℝ) / 2) := by
  have h0 := norm_sub_zpow_eq x ε 0 (by simpa using hε) k; simp only [sub_zero, Complex.zero_im, Complex.zero_re] at h0
  rw [← h0, norm_zpow, norm_zpow, ← Real.rpow_intCast, ← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (by simpa using add_mul_I_sub_ne_zero (x := x) (y := ε) (z₀ := 0) (by simpa using hε))) ?_ (by simp)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]; nlinarith

private lemma integral_add_mul_I_zpow_mul_exp_nonpos {k : ℕ} (hk2 : 2 ≤ k) {α : ℝ} (hα : α ≤ 0) {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  let F : ℝ → ℝ → ℂ := fun y' x ↦ ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I))
  let F' : ℝ → ℝ → ℂ := fun y' x ↦ ((-(k : ℤ) : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (-(k : ℤ) - 1) +
      ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (-(k : ℤ)) * (-2 * Real.pi * Complex.I * (α : ℂ))) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I))
  have hne : ∀ y' : ℝ, 0 < y' → ∀ x : ℝ, (x : ℂ) + (y' : ℂ) * Complex.I ≠ 0 := fun y' hy' x ↦ by simpa using add_mul_I_sub_ne_zero (z₀ := 0) (by simpa using hy')
  have hF_int : ∀ y' : ℝ, 0 < y' → Integrable (F y') volume := fun y' hy' ↦ by simpa only [sub_zero] using integrable_sub_zpow_mul_exp hk2 α 0 (by simpa using hy')
  have hF'int : ∀ y' : ℝ, 0 < y' → Integrable (F' y') volume := fun y' hy' ↦ by
    have h1 := integrable_sub_zpow_mul_exp (k := k + 1) (by omega) α 0 (by simpa using hy')
    have heq : F' y' = fun x : ℝ ↦ (-(k : ℤ) : ℂ) * (((x : ℂ) + (y' : ℂ) * Complex.I - 0) ^ (-((k + 1 : ℕ) : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I))) + (-2 * Real.pi * Complex.I * (α : ℂ)) * F y' x := by
      ext x; simp only [F', F, sub_zero, Nat.cast_add, Nat.cast_one, neg_add_rev, add_comm]; ring_nf
    rw [heq]; exact (h1.const_mul _).add ((hF_int y' hy').const_mul _)
  have hderiv_y : ∀ y' : ℝ, 0 < y' → HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, F s x) 0 y' := fun y' hy' ↦ by
    let ε : ℝ := y' / 2; have hε : 0 < ε := half_pos hy'
    have hball : ∀ {s : ℝ}, s ∈ Metric.ball y' ε → ε < s ∧ |s| ≤ |y'| + ε := fun {s} hs ↦ by
      have hd : |s - y'| < ε := by simpa [Real.dist_eq] using hs
      exact ⟨by dsimp [ε] at *; linarith [(abs_sub_lt_iff.mp hd).2], by calc |s| = |(s - y') + y'| := by ring_nf
        _ ≤ |s - y'| + |y'| := abs_add_le _ _
        _ ≤ |y'| + ε := by linarith [hd.le]⟩
    let C : ℝ := Real.exp (2 * Real.pi * |α| * (|y'| + ε)) * ((k : ℝ) * ε⁻¹ + 2 * Real.pi * |α|)
    have h_bound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball y' ε, ‖Complex.I * F' s x‖ ≤ C * (ε ^ (-(k : ℝ)) * ((x / ε) ^ 2 + 1) ^ (-(k : ℝ) / 2)) :=
      Filter.Eventually.of_forall fun x s hs ↦ by
        obtain ⟨hδs, hs_hi⟩ := hball hs
        have hw_ge : ε ≤ ‖(x : ℂ) + (s : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * Complex.I)
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
          exact hδs.le.trans (le_trans (le_abs_self _) this)
        have hexp_le : ‖Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I))‖ ≤ Real.exp (2 * Real.pi * |α| * (|y'| + ε)) := by
          rw [norm_exp_neg_two_pi_I]; refine Real.exp_le_exp.mpr ?_
          calc 2 * Real.pi * α * s ≤ |2 * Real.pi * α * s| := le_abs_self _
            _ = 2 * Real.pi * |α| * |s| := by simp [abs_mul, Real.abs_pi, mul_assoc]
            _ ≤ 2 * Real.pi * |α| * (|y'| + ε) := by gcongr
        have hpow_le : ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ) - 1)‖ ≤ ε⁻¹ * ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ))‖ := by
          rw [zpow_sub₀ (hne s (hε.trans hδs) x), zpow_one, norm_div, mul_comm ε⁻¹]; exact div_le_div_of_nonneg_left (norm_nonneg _) hε hw_ge
        have hlin : (k : ℝ) * ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ) - 1)‖ + ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ))‖ * (2 * Real.pi * |α|) ≤
            ((k : ℝ) * ε⁻¹ + 2 * Real.pi * |α|) * ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ))‖ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hF'_le : ‖F' s x‖ ≤ ((k : ℝ) * ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ) - 1)‖ + ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ))‖ * (2 * Real.pi * |α|)) *
            ‖Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I))‖ := by
          dsimp [F']; rw [norm_mul]; refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
          · rw [norm_mul, norm_neg, Int.cast_natCast, Complex.norm_natCast]
          · rw [norm_mul]; gcongr; simp [Real.abs_pi]
        calc ‖Complex.I * F' s x‖ = ‖F' s x‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ (((k : ℝ) * ε⁻¹ + 2 * Real.pi * |α|) * ‖((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ))‖) * Real.exp (2 * Real.pi * |α| * (|y'| + ε)) :=
              hF'_le.trans (mul_le_mul hlin hexp_le (norm_nonneg _) (by positivity))
          _ ≤ C * (ε ^ (-(k : ℝ)) * ((x / ε) ^ 2 + 1) ^ (-(k : ℝ) / 2)) := by
              rw [mul_comm (_ * _) (Real.exp _), ← mul_assoc]; dsimp [C]; exact mul_le_mul_of_nonneg_left (norm_add_mul_I_zpow_le hε hδs.le k) (by positivity)
    have h_diff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball y' ε, HasDerivAt (fun s' ↦ F s' x) (Complex.I * F' s x) s := Filter.Eventually.of_forall fun x s hs ↦ by
      have hw : HasDerivAt (fun s' : ℝ ↦ (x : ℂ) + (s' : ℂ) * Complex.I) Complex.I s := by simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (x : ℂ)
      have h1 := ((hasDerivAt_zpow (-(k : ℤ)) _ (Or.inl (hne s (hε.trans (hball hs).1) x))).comp s hw).mul ((Complex.hasDerivAt_exp _).comp s (hw.const_mul (-2 * Real.pi * Complex.I * (α : ℂ))))
      exact (show ((-(k : ℤ) : ℤ) : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ) - 1) * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I)) +
          ((x : ℂ) + (s : ℂ) * Complex.I) ^ (-(k : ℤ)) * (Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I)) * (-2 * Real.pi * Complex.I * (α : ℂ) * Complex.I)) =
        Complex.I * F' s x from by dsimp [F']; push_cast; ring) ▸ h1
    have hderiv_x : ∀ x : ℝ, HasDerivAt (fun x' : ℝ ↦ F y' x') (F' y' x) x := fun x ↦ by
      have hw : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ) + (y' : ℂ) * Complex.I) 1 x := by simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y' : ℂ) * Complex.I)
      have h1 := ((hasDerivAt_zpow (-(k : ℤ)) _ (Or.inl (hne y' hy' x))).comp x hw).mul ((Complex.hasDerivAt_exp _).comp x (hw.const_mul (-2 * Real.pi * Complex.I * (α : ℂ))))
      exact (show ((-(k : ℤ) : ℤ) : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (-(k : ℤ) - 1) * 1 * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I)) +
          ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (-(k : ℤ)) * (Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I)) * (-2 * Real.pi * Complex.I * (α : ℂ) * 1)) =
        F' y' x from by dsimp [F']; push_cast; ring) ▸ h1
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y' hε)
      (by filter_upwards [Metric.ball_mem_nhds y' hε] with s hs; exact (hF_int s (hε.trans (hball hs).1)).aestronglyMeasurable)
      (hF_int y' hy') ((hF'int y' hy').const_mul Complex.I).aestronglyMeasurable h_bound ((((integrable_inv_sq_add_one_pow hk2).comp_div hε.ne').const_mul (ε ^ (-(k : ℝ)))).const_mul C) h_diff).2
    rwa [show ∫ x : ℝ, Complex.I * F' y' x = 0 from by rw [integral_const_mul, integral_eq_zero_of_hasDerivAt_of_integrable hderiv_x (hF'int y' hy') (hF_int y' hy'), mul_zero]] at hres
  have hconst : ∀ y' : ℝ, 0 < y' → ∫ x : ℝ, F y x = ∫ x : ℝ, F y' x := fun y' hy' ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun s hs ↦ (hderiv_y s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ (hderiv_y s hs).deriv) hy hy'
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)); rw [zero_add]
  set C₀ : ℝ := ∫ u : ℝ, (u ^ 2 + 1) ^ (-(k : ℝ) / 2); have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ by positivity
  set y' : ℝ := C₀ / ε + 1; have hy' : 0 < y' := by positivity
  rw [hconst y' hy']
  have hint_norm : ∫ x : ℝ, ‖F y' x‖ = Real.exp (2 * Real.pi * α * y') * y' ^ (1 - (k : ℝ)) * C₀ := by
    have hfun : (fun x : ℝ ↦ ‖F y' x‖) = fun x : ℝ ↦ Real.exp (2 * Real.pi * α * y') * y' ^ (-(k : ℝ)) * ((x / y') ^ 2 + 1) ^ (-(k : ℝ) / 2) := by
      ext x; dsimp [F]; have h0 := norm_sub_zpow_eq x y' 0 (by simpa using hy') k; simp only [sub_zero, Complex.zero_im, Complex.zero_re] at h0; rw [norm_mul, h0, norm_exp_neg_two_pi_I]; ring
    rw [hfun, integral_const_mul, Measure.integral_comp_div (fun u ↦ (u ^ 2 + 1) ^ (-(k : ℝ) / 2)) y',
      abs_of_pos hy', show (1 : ℝ) - (k : ℝ) = -(k : ℝ) + 1 by ring, Real.rpow_add hy', Real.rpow_one]; ring
  have hexp1 : Real.exp (2 * Real.pi * α * y') ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hα) hy'.le)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  calc ‖∫ x : ℝ, F y' x‖ ≤ ∫ x : ℝ, ‖F y' x‖ := norm_integral_le_integral_norm _
    _ = Real.exp (2 * Real.pi * α * y') * y' ^ (1 - (k : ℝ)) * C₀ := hint_norm
    _ ≤ 1 * y'⁻¹ * C₀ := mul_le_mul_of_nonneg_right (mul_le_mul hexp1 (by
        rw [← Real.rpow_neg_one y']; exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg hC₀ hε.le]) (by linarith)) (by positivity) zero_le_one) hC₀
    _ = C₀ / y' := by rw [one_mul, div_eq_mul_inv, mul_comm]
    _ ≤ ε := by rw [div_le_iff₀ hy']; calc C₀ = ε * (C₀ / ε) := by field_simp [hε.ne']
      _ ≤ ε * y' := mul_le_mul_of_nonneg_left (by linarith) hε.le

private lemma integral_add_mul_I_zpow_mul_exp_one {k : ℕ} (hk2 : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, ((t : ℂ) + (η : ℂ) * Complex.I) ^ (-(k : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I)) =
      (-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦ ((t : ℂ) + (η : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))
  have hg_int : Integrable g := by simpa [g] using integrable_sub_zpow_mul_exp hk2 1 0 (by simpa using hη)
  let F : ℤ → ℝ → ℂ := fun n t ↦ ((t : ℂ) + (η : ℂ) * Complex.I + (n : ℂ)) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))
  have hFn_eq : ∀ n : ℤ, (fun t : ℝ ↦ g (t + n)) = F n := fun n ↦ by
    ext t; simp only [g, F, Complex.ofReal_add, Complex.ofReal_intCast]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) + (n : ℂ) + (η : ℂ) * Complex.I) =
        -2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; ring_nf
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hF_int : ∀ n : ℤ, Integrable (F n) μ := fun n ↦ by
    have hne : ∀ t : ℝ, (t : ℂ) + (η : ℂ) * Complex.I + (n : ℂ) ≠ 0 := fun t h ↦ by have him := congrArg Complex.im h; simp at him; linarith
    exact ((Continuous.zpow₀ (by fun_prop) _ fun t ↦ Or.inl (hne t)).mul (by fun_prop)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable fun n : ℤ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖ := by
    set c₀ : ℝ := min (η ^ 2 / 2) (1 / 8); have hc₀ : 0 < c₀ := lt_min (by positivity) (by norm_num)
    let B : ℤ → ℝ := fun n ↦ Real.exp (2 * Real.pi * η) * c₀ ^ (-(k : ℝ) / 2) * ((n : ℝ) ^ 2 + 1)⁻¹
    have hB_sum : Summable B := by
      have hnat : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2 + 1)⁻¹) := by
        have h2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ)) := by simp [Real.rpow_neg (Nat.cast_nonneg _)]
        exact (h2.add (summable_of_ne_finset_zero (f := fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0) (s := {0}) fun m hm ↦ by simp_all)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun m ↦ by
            rcases eq_or_ne m 0 with rfl | hm0 <;> [simp; exact le_add_of_le_of_nonneg
              (by rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]; exact inv_anti₀ (by positivity) (by linarith)) (by positivity)]
      exact (summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hnat, by simpa using hnat⟩).mul_left _
    refine hB_sum.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [show B n = ∫ _t in Set.Ioc (0 : ℝ) 1, B n by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; simp]
    refine setIntegral_mono_on (hF_int n).norm (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun t ht ↦ ?_
    have hnormF : ‖F n t‖ = Real.exp (2 * Real.pi * η) * ((t + n) ^ 2 + η ^ 2) ^ (-(k : ℝ) / 2) := by
      dsimp [F]; have h0 := norm_sub_zpow_eq (t + n) η 0 (by simpa using hη) k; simp only [sub_zero, Complex.zero_im, Complex.zero_re] at h0
      rw [norm_mul, show (t : ℂ) + (η : ℂ) * Complex.I + (n : ℂ) = ((t + n : ℝ) : ℂ) + (η : ℂ) * Complex.I - 0 by push_cast; ring, sub_zero, h0,
        show ‖Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))‖ = Real.exp (2 * Real.pi * η) by simpa using norm_exp_neg_two_pi_I 1 t η,
        show ((t + n) / η) ^ 2 + 1 = ((t + n) ^ 2 + η ^ 2) / η ^ 2 by field_simp [hη.ne'], Real.div_rpow (by positivity) (sq_nonneg η),
        show (η ^ 2) ^ (-(k : ℝ) / 2) = η ^ (-(k : ℝ)) by rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hη.le]; congr 1; norm_num; ring]
      field_simp [Real.rpow_pos_of_pos hη _]
    have hlow : c₀ * ((n : ℝ) ^ 2 + 1) ≤ (t + n) ^ 2 + η ^ 2 := by
      by_cases hn : n.natAbs ≤ 1
      · have hn2 : (n : ℝ) ^ 2 ≤ 1 := by
          have h2 : (n.natAbs : ℝ) ^ 2 ≤ 1 := by exact_mod_cast (by simpa [sq] using Nat.mul_le_mul hn hn : n.natAbs ^ 2 ≤ 1)
          rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs] at h2
        calc c₀ * ((n : ℝ) ^ 2 + 1) ≤ (η ^ 2 / 2) * 2 := by gcongr; exact min_le_left _ _; linarith
          _ ≤ (t + n) ^ 2 + η ^ 2 := by linarith [sq_nonneg (t + n)]
      · have hna : (2 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast (by omega : 2 ≤ n.natAbs)
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have htn : |(n : ℝ)| / 2 ≤ |t + n| := by have := abs_sub_abs_le_abs_add (n : ℝ) t; rw [add_comm] at this; linarith
        have hn4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs (n : ℝ)]; nlinarith
        calc c₀ * ((n : ℝ) ^ 2 + 1) ≤ (1 / 8) * (2 * (n : ℝ) ^ 2) := by gcongr; exact min_le_right _ _; linarith
          _ = (|(n : ℝ)| / 2) ^ 2 := by rw [div_pow, sq_abs]; ring
          _ ≤ |t + n| ^ 2 := by gcongr
          _ ≤ (t + n) ^ 2 + η ^ 2 := by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    rw [hnormF]
    calc Real.exp (2 * Real.pi * η) * ((t + n) ^ 2 + η ^ 2) ^ (-(k : ℝ) / 2)
        ≤ Real.exp (2 * Real.pi * η) * (c₀ * ((n : ℝ) ^ 2 + 1)) ^ (-(k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (by positivity)) hlow (by linarith)) (Real.exp_pos _).le
      _ = Real.exp (2 * Real.pi * η) * c₀ ^ (-(k : ℝ) / 2) * ((n : ℝ) ^ 2 + 1) ^ (-(k : ℝ) / 2) := by rw [Real.mul_rpow hc₀.le (by positivity)]; ring
      _ ≤ B n := by
          rw [show B n = Real.exp (2 * Real.pi * η) * c₀ ^ (-(k : ℝ) / 2) * ((n : ℝ) ^ 2 + 1) ^ (-1 : ℝ) by simp [B, Real.rpow_neg_one]]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (n : ℝ)]) (by linarith)) (by positivity)
  rw [show ∫ t : ℝ, g t = ∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℤ, F n t from by
    rw [← hg_int.hasSum_intervalIntegral_comp_add_int.tsum_eq]; simp_rw [hFn_eq, intervalIntegral.integral_of_le zero_le_one]
    exact integral_tsum_of_summable_integral_norm hF_int hF_sum]
  let c : ℂ := (-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)
  let G : ℕ → ℝ → ℂ := fun m t ↦ (m : ℂ) ^ (k - 1) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I)) ^ m * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))
  have hG_eq : ∀ t : ℝ, ∑' n : ℤ, F n t = c * ∑' m : ℕ, G m t := fun t ↦ by
    have hz := EisensteinSeries.qExpansion_identity (k := k - 1) (by omega) ⟨(t : ℂ) + (η : ℂ) * Complex.I, by simpa using hη⟩
    simp_rw [show k - 1 + 1 = k by omega] at hz
    have hsum_F : ∑' n : ℤ, F n t = (∑' n : ℤ, 1 / (((t : ℂ) + (η : ℂ) * Complex.I) + (n : ℂ)) ^ k) * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I)) := by
      rw [← tsum_mul_right]; exact tsum_congr fun n ↦ by dsimp [F]; rw [zpow_neg, zpow_natCast, one_div]
    rw [hsum_F, hz, mul_assoc, mul_comm _ (Complex.exp _), ← tsum_mul_left]; exact congrArg (c * ·) (tsum_congr fun m ↦ by dsimp [G]; ring)
  simp_rw [hG_eq, integral_const_mul]
  have hG_int : ∀ m : ℕ, Integrable (G m) μ := fun m ↦ (by fun_prop : Continuous (G m)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hG_sum : Summable fun m : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖G m t‖ := by
    have hr_lt : ‖Real.exp (-2 * Real.pi * η)‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    refine ((summable_pow_mul_geometric_of_norm_lt_one (k - 1) hr_lt).mul_right (Real.exp (2 * Real.pi * η))).congr fun m ↦ ?_
    have hnorm : ∀ t : ℝ, ‖G m t‖ = (m : ℝ) ^ (k - 1) * Real.exp (-2 * Real.pi * η) ^ m * Real.exp (2 * Real.pi * η) := fun t ↦ by
      dsimp [G]; rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        show ‖Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))‖ = Real.exp (-2 * Real.pi * η) by simpa [neg_mul] using norm_exp_neg_two_pi_I (-1) t η,
        show ‖Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))‖ = Real.exp (2 * Real.pi * η) by simpa using norm_exp_neg_two_pi_I 1 t η]
    simp_rw [hnorm, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; simp
  rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  have hterm : ∀ m : ℕ, ∫ t, G m t ∂μ = if m = 1 then 1 else 0 := fun m ↦ by
    dsimp only [μ]; rw [← intervalIntegral.integral_of_le zero_le_one]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [show (fun t : ℝ ↦ G 1 t) = fun _ ↦ 1 from by ext t; dsimp [G]; simp [← Complex.exp_add]]
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp [show (fun t : ℝ ↦ G 0 t) = fun _ ↦ 0 from by ext t; dsimp [G]; simp [show k - 1 ≠ 0 by omega], hm1]
      · have hc_ne : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - 1) ≠ 0 := by simp [Real.pi_ne_zero, sub_ne_zero.mpr (by exact_mod_cast hm1 : (m : ℂ) ≠ 1)]
        have heq : (fun t : ℝ ↦ G m t) = fun t : ℝ ↦ ((m : ℂ) ^ (k - 1) * Complex.exp (-2 * Real.pi * ((m : ℂ) - 1) * (η : ℂ))) * Complex.exp ((2 * Real.pi * Complex.I * ((m : ℂ) - 1)) * (t : ℂ)) := by
          ext t; dsimp [G]; rw [← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add, mul_assoc ((m : ℂ) ^ (k - 1)), ← Complex.exp_add]
          congr 2; calc (m : ℂ) * (2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I)) + -2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I)
              = 2 * Real.pi * Complex.I * ((m : ℂ) - 1) * (t : ℂ) + 2 * Real.pi * ((m : ℂ) - 1) * (η : ℂ) * (Complex.I * Complex.I) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring
        have hexp1 : Complex.exp ((2 * Real.pi * Complex.I * ((m : ℂ) - 1)) * ((1 : ℝ) : ℂ)) = 1 := by
          rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - 1)) * ((1 : ℝ) : ℂ) = (((m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - 1)
        rw [heq, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc_ne, hexp1]; simp [hm1]
  simp_rw [hterm]; rw [tsum_eq_single 1 (fun m hm ↦ by simp [hm])]; simp [c]

/-- 1D residue Fourier integral on `Im z = y > Im z₀` for `2 ≤ k`. -/
theorem integral_sub_zpow_mul_exp {k : ℕ} (hk2 : 2 ≤ k) (α : ℝ) (z₀ : ℂ) {y : ℝ} (hy : z₀.im < y) :
    ∫ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I - z₀) ^ (-(k : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      if 0 < α then ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) *
          (α : ℂ) ^ (k - 1) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * z₀)
      else 0 := by
  set δ : ℝ := y - z₀.im; have hδ : 0 < δ := sub_pos.mpr hy
  have htrans : ∫ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I - z₀) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * z₀) * ∫ u : ℝ, ((u : ℂ) + (δ : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I)) := by
    rw [← integral_add_right_eq_self _ z₀.re, ← integral_const_mul]; congr 1; ext u
    rw [show ((u + z₀.re : ℝ) : ℂ) + (y : ℂ) * Complex.I - z₀ = (u : ℂ) + (δ : ℂ) * Complex.I by apply Complex.ext <;> simp [δ],
      show ((u + z₀.re : ℝ) : ℂ) + (y : ℂ) * Complex.I = z₀ + ((u : ℂ) + (δ : ℂ) * Complex.I) by apply Complex.ext <;> simp [δ, add_comm], mul_add, Complex.exp_add]; ring
  rw [htrans]; split_ifs with hα
  · set η : ℝ := α * δ; have hη : 0 < η := mul_pos hα hδ
    have hdiv := Measure.integral_comp_div (fun u : ℝ ↦ ((u : ℂ) + (δ : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I))) α
    rw [abs_of_pos hα, Complex.real_smul] at hdiv; have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have hinv : ∫ u : ℝ, ((u : ℂ) + (δ : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I)) =
        (α : ℂ)⁻¹ * ∫ t : ℝ, (((t / α : ℝ) : ℂ) + (δ : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (((t / α : ℝ) : ℂ) + (δ : ℂ) * Complex.I)) :=
      (eq_inv_mul_iff_mul_eq₀ hαc).mpr hdiv.symm
    have h1 : ∫ u : ℝ, ((u : ℂ) + (δ : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * ((u : ℂ) + (δ : ℂ) * Complex.I)) =
        (α : ℂ) ^ (k - 1) * ∫ t : ℝ, ((t : ℂ) + (η : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I)) := by
      rw [hinv, ← integral_const_mul, ← integral_const_mul]; congr 1; ext t
      have hw : ((t / α : ℝ) : ℂ) + (δ : ℂ) * Complex.I = ((t : ℂ) + (η : ℂ) * Complex.I) / (α : ℂ) := by push_cast [η]; field_simp [hα.ne']
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
      have hpow : (α : ℂ)⁻¹ * (α : ℂ) ^ k = (α : ℂ) ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']; field_simp [hαc]
      rw [hw, div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        show -2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (((t : ℂ) + (η : ℂ) * Complex.I) / (α : ℂ)) = -2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I) by field_simp [hα.ne'],
        div_eq_mul_inv, inv_inv, show (α : ℂ)⁻¹ * ((((t : ℂ) + (η : ℂ) * Complex.I) ^ k)⁻¹ * (α : ℂ) ^ k * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))) =
          ((α : ℂ)⁻¹ * (α : ℂ) ^ k) * ((((t : ℂ) + (η : ℂ) * Complex.I) ^ k)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * ((t : ℂ) + (η : ℂ) * Complex.I))) by ring, hpow]
    rw [h1, integral_add_mul_I_zpow_mul_exp_one hk2 hη]; ring
  · rw [integral_add_mul_I_zpow_mul_exp_nonpos hk2 (le_of_not_gt hα) hδ, mul_zero]

private lemma z₀_im_neg {x₁ R : ℝ} (hR : 0 < R) : ((R : ℂ) / ((x₁ : ℂ) + Complex.I)).im < 0 := by
  rw [Complex.div_im]; simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, Complex.add_im, Complex.I_im, zero_add, mul_one, zero_sub]
  exact neg_lt_zero.mpr (div_pos hR (Complex.normSq_pos.mpr (by simpa using add_mul_I_sub_ne_zero (x := x₁) (y := 1) (z₀ := 0) one_pos)))

private lemma kernelArch_factor {k : ℕ} (A R ν₁ ν₂ x₁ x₂ : ℝ) :
    ((A : ℂ) * ((x₁ : ℂ) + Complex.I) * ((x₂ : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I) + (ν₂ : ℂ) * ((x₂ : ℂ) + Complex.I))) =
    ((A : ℂ) ^ (-(k : ℤ)) * ((x₁ : ℂ) + Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I))) *
      (((x₂ : ℂ) + (1 : ℝ) * Complex.I - (R : ℂ) / ((x₁ : ℂ) + Complex.I)) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((x₂ : ℂ) + (1 : ℝ) * Complex.I))) := by
  have hz₁ : (x₁ : ℂ) + Complex.I ≠ 0 := by simpa using add_mul_I_sub_ne_zero (x := x₁) (y := 1) (z₀ := 0) one_pos
  rw [show (A : ℂ) * ((x₁ : ℂ) + Complex.I) * ((x₂ : ℂ) + Complex.I) - (A * R : ℂ) = (A : ℂ) * ((x₁ : ℂ) + Complex.I) * ((x₂ : ℂ) + Complex.I - (R : ℂ) / ((x₁ : ℂ) + Complex.I)) from by field_simp [hz₁],
    mul_zpow, mul_zpow, Complex.ofReal_one, one_mul, mul_add, mul_add, Complex.exp_add]; ring_nf

/-- 2D Fubini integrability of the `a₁ ≥ 1` archimedean integrand on `ℝ × ℝ` (`2 ≤ k`). -/
theorem integrable_kernelArch_prod {k : ℕ} (hk2 : 2 ≤ k) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (ν₁ ν₂ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ ((A : ℂ) * ((p.1 : ℂ) + Complex.I) * ((p.2 : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((p.1 : ℂ) + Complex.I) + (ν₂ : ℂ) * ((p.2 : ℂ) + Complex.I)))) := by
  let z₀ : ℝ → ℂ := fun x₁ ↦ (R : ℂ) / ((x₁ : ℂ) + Complex.I)
  have hz₁ : ∀ x₁ : ℝ, (x₁ : ℂ) + Complex.I ≠ 0 := fun x₁ ↦ by simpa using add_mul_I_sub_ne_zero (x := x₁) (y := 1) (z₀ := 0) one_pos
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((A : ℂ) * ((p.1 : ℂ) + Complex.I) * ((p.2 : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((p.1 : ℂ) + Complex.I) + (ν₂ : ℂ) * ((p.2 : ℂ) + Complex.I)))) volume := by
    refine (Continuous.mul (Continuous.zpow₀ (by fun_prop) _ fun p ↦ Or.inl ?_) (by fun_prop)).aestronglyMeasurable
    rw [show (A : ℂ) * ((p.1 : ℂ) + Complex.I) * ((p.2 : ℂ) + Complex.I) - (A * R : ℂ) = (A : ℂ) * ((p.1 : ℂ) + Complex.I) * ((p.2 : ℂ) + Complex.I - z₀ p.1) from by dsimp [z₀]; field_simp [hz₁ p.1]]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hA.ne') (hz₁ p.1)) (by simpa using add_mul_I_sub_ne_zero (x := p.2) (y := 1) (z₀ := z₀ p.1) ((z₀_im_neg hR).trans one_pos))
  rw [Measure.volume_eq_prod] at hF_meas ⊢
  refine (integrable_prod_iff hF_meas).mpr ⟨Filter.Eventually.of_forall fun x₁ ↦ ?_, ?_⟩
  · simp_rw [kernelArch_factor A R ν₁ ν₂ x₁]; exact (integrable_sub_zpow_mul_exp hk2 ν₂ (z₀ x₁) ((z₀_im_neg hR).trans one_pos)).const_mul _
  · set I₀ : ℝ := ∫ u : ℝ, (u ^ 2 + 1) ^ (-(k : ℝ) / 2)
    refine ((integrable_inv_sq_add_one_pow hk2).const_mul (A ^ (-(k : ℝ)) * Real.exp (2 * Real.pi * (ν₁ + ν₂)) * I₀)).mono' hF_meas.norm.integral_prod_right' (Filter.Eventually.of_forall fun x₁ ↦ ?_)
    have hinner : ∀ x₂ : ℝ, ‖((A : ℂ) * ((x₁ : ℂ) + Complex.I) * ((x₂ : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I) + (ν₂ : ℂ) * ((x₂ : ℂ) + Complex.I)))‖ ≤
        (A ^ (-(k : ℝ)) * Real.exp (2 * Real.pi * (ν₁ + ν₂)) * (x₁ ^ 2 + 1) ^ (-(k : ℝ) / 2)) * ((x₂ - (z₀ x₁).re) ^ 2 + 1) ^ (-(k : ℝ) / 2) := fun x₂ ↦ by
      rw [kernelArch_factor, norm_mul, norm_mul, norm_mul, norm_mul,
        show ‖(A : ℂ) ^ (-(k : ℤ))‖ = A ^ (-(k : ℝ)) from by rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hA.le, ← Real.rpow_intCast]; simp,
        show ‖((x₁ : ℂ) + Complex.I) ^ (-(k : ℤ))‖ = (x₁ ^ 2 + 1) ^ (-(k : ℝ) / 2) from by simpa using norm_sub_zpow_eq x₁ 1 0 one_pos k,
        show ‖Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I))‖ = Real.exp (2 * Real.pi * ν₁) by simpa using norm_exp_neg_two_pi_I ν₁ x₁ 1,
        show ‖Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((x₂ : ℂ) + (1 : ℝ) * Complex.I))‖ = Real.exp (2 * Real.pi * ν₂) by simpa using norm_exp_neg_two_pi_I ν₂ x₂ 1]
      have hδ1 : 1 ≤ 1 - (z₀ x₁).im := by linarith [z₀_im_neg (x₁ := x₁) hR]
      have hz2_le : ‖((x₂ : ℂ) + (1 : ℝ) * Complex.I - z₀ x₁) ^ (-(k : ℤ))‖ ≤ ((x₂ - (z₀ x₁).re) ^ 2 + 1) ^ (-(k : ℝ) / 2) := by
        rw [norm_zpow, ← Real.rpow_intCast, show ((-(k : ℤ) : ℤ) : ℝ) = 2 * (-(k : ℝ) / 2) by simp; ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]; nlinarith [sq_nonneg (x₂ - (z₀ x₁).re)]
      calc A ^ (-(k : ℝ)) * (x₁ ^ 2 + 1) ^ (-(k : ℝ) / 2) * Real.exp (2 * Real.pi * ν₁) * (‖((x₂ : ℂ) + (1 : ℝ) * Complex.I - z₀ x₁) ^ (-(k : ℤ))‖ * Real.exp (2 * Real.pi * ν₂))
          ≤ A ^ (-(k : ℝ)) * (x₁ ^ 2 + 1) ^ (-(k : ℝ) / 2) * Real.exp (2 * Real.pi * ν₁) * (((x₂ - (z₀ x₁).re) ^ 2 + 1) ^ (-(k : ℝ) / 2) * Real.exp (2 * Real.pi * ν₂)) := by gcongr
        _ = _ := by rw [mul_add, Real.exp_add]; ring
    have hint_bd : ∫ x₂ : ℝ, (A ^ (-(k : ℝ)) * Real.exp (2 * Real.pi * (ν₁ + ν₂)) * (x₁ ^ 2 + 1) ^ (-(k : ℝ) / 2)) * ((x₂ - (z₀ x₁).re) ^ 2 + 1) ^ (-(k : ℝ) / 2) =
        (A ^ (-(k : ℝ)) * Real.exp (2 * Real.pi * (ν₁ + ν₂)) * I₀) * (x₁ ^ 2 + 1) ^ (-(k : ℝ) / 2) := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ (u ^ 2 + 1) ^ (-(k : ℝ) / 2)) (z₀ x₁).re]; ring
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← hint_bd]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (((integrable_inv_sq_add_one_pow hk2).comp_sub_right (z₀ x₁).re).const_mul _) (Filter.Eventually.of_forall hinner)

/-- Reduction of the 2D archimedean integral `kernelArchIntegral` to `besselIntegral`. -/
theorem kernelArchIntegral_eq_bessel {k : ℕ} (hk3 : 3 ≤ k) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (ν₁ ν₂ : ℝ) :
    kernelArchIntegral k A R ν₁ ν₂ =
      if 0 < ν₂ then (A : ℂ) ^ (-(k : ℤ)) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) *
          (ν₂ : ℂ) ^ (k - 1) * besselIntegral k ν₁ (ν₂ * R)
      else 0 := by
  have _ := hA
  have hinner : ∀ x₁ : ℝ, (∫ x₂ : ℝ, ((A : ℂ) * ((x₁ : ℂ) + Complex.I) * ((x₂ : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I) + (ν₂ : ℂ) * ((x₂ : ℂ) + Complex.I)))) =
      ((A : ℂ) ^ (-(k : ℤ)) * ((x₁ : ℂ) + Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I))) *
        (if 0 < ν₂ then ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * (ν₂ : ℂ) ^ (k - 1) * Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((R : ℂ) / ((x₁ : ℂ) + Complex.I))) else 0) := fun x₁ ↦ by
    simp_rw [kernelArch_factor A R ν₁ ν₂ x₁, integral_const_mul, integral_sub_zpow_mul_exp (by omega : 2 ≤ k) ν₂ ((R : ℂ) / ((x₁ : ℂ) + Complex.I)) ((z₀_im_neg hR).trans one_pos)]
  unfold kernelArchIntegral; simp_rw [hinner]; split_ifs with hν₂
  · have heq : (fun x₁ : ℝ ↦ ((A : ℂ) ^ (-(k : ℤ)) * ((x₁ : ℂ) + Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I))) *
          (((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * (ν₂ : ℂ) ^ (k - 1) * Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((R : ℂ) / ((x₁ : ℂ) + Complex.I))))) =
        fun x₁ : ℝ ↦ ((A : ℂ) ^ (-(k : ℤ)) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * (ν₂ : ℂ) ^ (k - 1)) *
          (((x₁ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((x₁ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((ν₂ * R : ℝ) : ℂ) / ((x₁ : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)))) := by
      ext x₁; simp only [Complex.ofReal_one, one_mul, Complex.ofReal_mul]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((R : ℂ) / ((x₁ : ℂ) + Complex.I))) =
          Complex.exp (-2 * Real.pi * Complex.I * ((ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I) + (ν₂ : ℂ) * (R : ℂ) / ((x₁ : ℂ) + Complex.I))) := by rw [← Complex.exp_add]; congr 1; ring
      rw [show ((A : ℂ) ^ (-(k : ℤ)) * ((x₁ : ℂ) + Complex.I) ^ (-(k : ℤ)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I))) *
          (((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * (ν₂ : ℂ) ^ (k - 1) * Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((R : ℂ) / ((x₁ : ℂ) + Complex.I)))) =
          ((A : ℂ) ^ (-(k : ℤ)) * ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * (ν₂ : ℂ) ^ (k - 1)) *
            (((x₁ : ℂ) + Complex.I) ^ (-(k : ℤ)) * (Complex.exp (-2 * Real.pi * Complex.I * (ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I)) * Complex.exp (-2 * Real.pi * Complex.I * (ν₂ : ℂ) * ((R : ℂ) / ((x₁ : ℂ) + Complex.I))))) by ring, hexp]
    rw [heq, integral_const_mul]; rfl
  · simp

end Lib.HilbertGalois.Rational
