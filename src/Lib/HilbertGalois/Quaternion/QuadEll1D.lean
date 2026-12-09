module

public import Lib.HilbertGalois.Quaternion.GL2EllipticArch
public import Lib.HilbertGalois.Quaternion.GL2RealHypCoords
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# 1D elliptic orbital integral at a real place

* `bergmanDiag1D_toGLReal_elliptic`: for a totally imaginary elliptic `δ ∈ GL₂(K)` and a real
  place `τ`, the single-place diagonal Bergman integrand `bergmanDiag1D k (toGLReal τ δ)` is
  integrable on `ℍ` and its normalized integral is
  `ellOrbital1D k (ellOrientSign δ τ * ellAngle δ τ)`.

This is the single-place statement proved inline in `integral_bergmanDiagArch_elliptic`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

private lemma gl2Real_conj_one_zero_sign_aux' {γ : GL (Fin 2) K}
    (hγ : IsTotallyImaginaryElliptic γ) (τ : InfinitePlace K) (h : GL (Fin 2) ℝ) :
    0 < (h.det : ℝ) * (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
      ((h * toGLReal τ γ * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
  set M := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ)
  have hc0 : M 1 0 ≠ 0 := ell_one_zero_ne_zero hγ τ
  have hTD : (M 0 0 + M 1 1) ^ 2 < 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    simpa [M, toGLReal, Matrix.trace_fin_two, Matrix.det_fin_two] using hγ τ
  have huv : h.1 1 0 ≠ 0 ∨ h.1 1 1 ≠ 0 := by
    by_contra! h0
    exact h.det.ne_zero (by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0.1, h0.2]; ring)
  have hpos_q : 0 < (2 * M 1 0 * h.1 1 1 + (M 0 0 - M 1 1) * h.1 1 0) ^ 2 +
      (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * (h.1 1 0) ^ 2 := by
    by_cases hu : h.1 1 0 = 0
    · rw [hu]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero hc0) (huv.resolve_left (not_not.mpr hu)))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (by linarith) (sq_pos_of_ne_zero hu))
  have hinv : (h⁻¹ : GL (Fin 2) ℝ).1 = (h.det : ℝ)⁻¹ • h.1.adjugate := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_eq_inv]
  have hid : (h.det : ℝ) * M 1 0 *
      ((h * toGLReal τ γ * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      ((2 * M 1 0 * h.1 1 1 + (M 0 0 - M 1 1) * h.1 1 0) ^ 2 +
        (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * (h.1 1 0) ^ 2) / 4 := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, hinv, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [M]
    have hd : (h.1).det ≠ 0 := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using Units.ne_zero h.det
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    field_simp [hd]; ring
  rw [hid]; linarith

/-- `bergmanDiag1D` of a positive scalar times a rotation is the `ellOrbital1D` integrand. -/
private lemma bergmanDiag1D_scalar_mul_rotGL2_aux' (k : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (w : UpperHalfPlane) :
    bergmanDiag1D k
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr.ne') * rotGL2 θ) w =
      bergmanFactor1D k w (rotGL2 θ • w) *
        conj ((UpperHalfPlane.denom (rotGL2 θ) w) ^ (-(k : ℤ))) * ((w.im : ℝ) ^ k : ℂ) := by
  set R : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr.ne') * rotGL2 θ
  have hrdet : (R.det : ℝ) = r ^ 2 := by
    simp [R, rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hR_det : 0 < (R.det : ℝ) := by rw [hrdet]; positivity
  have hrot_det : 0 < ((rotGL2 θ).det : ℝ) := by
    simp [rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hR_smul : R • w = rotGL2 θ • w := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hR_det, UpperHalfPlane.coe_smul_of_det_pos hrot_det]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, R, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul,
      Units.val_mk0]
    have hdz : UpperHalfPlane.denom (rotGL2 θ) w ≠ 0 := UpperHalfPlane.denom_ne_zero _ w
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne', hdz]
  have hden : UpperHalfPlane.denom R w = (r : ℂ) * UpperHalfPlane.denom (rotGL2 θ) w := by
    simp [R, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_mul]
    ring
  have hrpow : (((R.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (r : ℂ) ^ k := by
    rw [hrdet, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, Complex.ofReal_pow]
  rw [bergmanDiag1D, hR_smul, hrpow, hden, mul_zpow, zpow_neg, zpow_natCast, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr.ne')), one_mul, zpow_neg,
    zpow_natCast]

/-- 1D elliptic orbital integral at a real place. -/
theorem bergmanDiag1D_toGLReal_elliptic {k : ℕ} (hk : 3 ≤ k) {δ : GL (Fin 2) K}
    (hδ : IsTotallyImaginaryElliptic δ) (τ : InfinitePlace K) :
    Integrable (bergmanDiag1D k (toGLReal τ δ)) volume ∧
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
          ∫ z : UpperHalfPlane, bergmanDiag1D k (toGLReal τ δ) z =
        ellOrbital1D k (ellOrientSign δ τ * ellAngle δ τ) := by
  obtain ⟨hsin, h, s, hdet_h, hs_or, hconj⟩ :=
    exists_conj_rotGL2_of_isTotallyImaginaryElliptic hδ τ
  have hdet_pos : 0 < ((toGLReal τ δ).det : ℝ) :=
    toGLReal_det_pos (isTotallyImaginaryElliptic_mem_GL2Plus hδ) τ
  let r : ℝ := Real.sqrt (realEmb τ (δ.det : K))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (ell_det_pos hδ τ)
  have hs_eq : s = ellOrientSign δ τ := by
    have hsign := gl2Real_conj_one_zero_sign_aux' hδ τ h
    have hsin_pos : 0 < Real.sin (ellAngle δ τ) := by
      have hnn : 0 ≤ Real.sin (ellAngle δ τ) := by
        rw [ellAngle, Real.sin_arccos]; exact Real.sqrt_nonneg _
      exact lt_of_le_of_ne hnn hsin.symm
    have h10 : ((h * toGLReal τ δ * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        r * (s * Real.sin (ellAngle δ τ)) := by
      rw [hconj]
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, rotGL2,
        Matrix.GeneralLinearGroup.val_mk'', Units.val_mk0]
      rcases hs_or with rfl | rfl <;> simp [Real.sin_neg, r]
    rw [h10] at hsign
    dsimp only [ellOrientSign]
    change _ = if 0 < (toGLReal τ δ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 then 1 else -1
    by_cases h10p : 0 < (toGLReal τ δ : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h10p h]
      rcases hs_or with rfl | rfl; · rfl
      exfalso; have := mul_pos (mul_pos hdet_h h10p) (mul_pos hr_pos hsin_pos); linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10p]
      rcases hs_or with rfl | rfl; swap; · rfl
      exfalso
      have h10n := lt_of_le_of_ne (not_lt.mp h10p) (ell_one_zero_ne_zero hδ τ)
      have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdet_h h10n)
        (mul_pos hr_pos hsin_pos)
      linarith
  have hsin_s : Real.sin (s * ellAngle δ τ) ≠ 0 := by
    rcases hs_or with rfl | rfl <;> simpa [Real.sin_neg] using hsin
  have hfun : bergmanDiag1D k (toGLReal τ δ) = fun z : UpperHalfPlane ↦
      bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle δ τ) • (h • z)) *
        conj ((UpperHalfPlane.denom (rotGL2 (s * ellAngle δ τ))
          ((h • z : UpperHalfPlane) : ℂ)) ^ (-(k : ℤ))) *
        (((h • z).im : ℝ) ^ k : ℂ) := funext fun z ↦ by
    have key := bergmanDiag1D_conj_smul k hdet_pos hdet_h hconj (h • z)
    rw [inv_smul_smul] at key
    rw [key]
    exact bergmanDiag1D_scalar_mul_rotGL2_aux' k hr_pos (s * ellAngle δ τ) (h • z)
  have hint_comp := ((measurePreserving_smul h volume).integrable_comp_emb
    (measurableEmbedding_const_smul h)).mpr (integrable_ellOrbital1D_integrand hk hsin_s)
  refine ⟨hfun ▸ hint_comp, ?_⟩
  rw [hfun, (measurePreserving_smul h volume).integral_comp (measurableEmbedding_const_smul h)
      (fun z : UpperHalfPlane ↦ bergmanFactor1D k z (rotGL2 (s * ellAngle δ τ) • z) *
        conj ((UpperHalfPlane.denom (rotGL2 (s * ellAngle δ τ)) z) ^ (-(k : ℤ))) *
        ((z.im : ℝ) ^ k : ℂ)),
    ← hs_eq]
  rfl

end Lib.HilbertGalois
