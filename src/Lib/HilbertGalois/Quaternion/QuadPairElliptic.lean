module

public import Lib.HilbertGalois.Quaternion.GL2EllipticArch
public import Lib.HilbertGalois.Quaternion.QuadPairCollapse1D
import Lib.HilbertGalois.Quaternion.QuadEll1D
import Lib.HilbertGalois.Quaternion.QuadPairJointL1
import Mathlib.Tactic.TypeStar

/-!
# The twisted pair integral at a real place for an elliptic product

For `g₁ g₂ = toGLReal τ δ` with `δ` totally imaginary elliptic, the twisted pair integrand
`bergmanPairDiag1D k g₁ g₂` is integrable on `ℍ × ℍ` (every `k ≥ 3`) and its integral, normalised
by `((k - 1) / (4π))²`, is the elliptic orbital integral
`ellOrbital1D k (ellOrientSign δ τ * ellAngle δ τ)` (`bergmanPairDiag1D_elliptic`).
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
open scoped ComplexConjugate Matrix

namespace Lib.HilbertGalois

/-- A positive scalar multiple of a rotation acts on `ℍ` as the rotation. -/
theorem scalar_mul_rotGL2_smul {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : UpperHalfPlane) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr.ne') * rotGL2 θ) • w =
      rotGL2 θ • w := by
  set R : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr.ne') * rotGL2 θ
  have hrdet : (R.det : ℝ) = r ^ 2 := by
    simp [R, rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  have hR_det : 0 < (R.det : ℝ) := by rw [hrdet]; positivity
  have hrot_det : 0 < ((rotGL2 θ).det : ℝ) := by
    simp [rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hR_det, UpperHalfPlane.coe_smul_of_det_pos hrot_det]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, R, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul,
    Units.val_mk0]
  have hdz : UpperHalfPlane.denom (rotGL2 θ) w ≠ 0 := UpperHalfPlane.denom_ne_zero _ w
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne', hdz]

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Twisted pair integral at a real place**, elliptic case, every `k ≥ 3`. -/
theorem bergmanPairDiag1D_elliptic {k : ℕ} (hk : 3 ≤ k) {δ : GL (Fin 2) K}
    (hδ : IsTotallyImaginaryElliptic δ) (τ : InfinitePlace K) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) (hprod : g₁ * g₂ = toGLReal τ δ) :
    Integrable (fun q : UpperHalfPlane × UpperHalfPlane ↦ bergmanPairDiag1D k g₁ g₂ q.1 q.2)
        (volume.prod volume) ∧
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) ^ 2 *
          ∫ q : UpperHalfPlane × UpperHalfPlane, bergmanPairDiag1D k g₁ g₂ q.1 q.2
            ∂(volume.prod volume) =
        ellOrbital1D k (ellOrientSign δ τ * ellAngle δ τ) := by
  obtain ⟨hsin, h, s, hdet_h, hs_or, hconj⟩ :=
    exists_conj_rotGL2_of_isTotallyImaginaryElliptic hδ τ
  have hr_pos : 0 < Real.sqrt (realEmb τ (δ.det : K)) := Real.sqrt_pos.mpr (ell_det_pos hδ τ)
  have hsin_s : Real.sin (s * ellAngle δ τ) ≠ 0 := by
    rcases hs_or with rfl | rfl <;> simpa [Real.sin_neg] using hsin
  have hR : ∀ u : UpperHalfPlane,
      (h * (g₁ * g₂) * h⁻¹) • u = rotGL2 (s * ellAngle δ τ) • u := fun u ↦ by
    rw [hprod, hconj]; exact scalar_mul_rotGL2_smul hr_pos _ u
  have hint := integrable_bergmanPairDiag1D_prod hk g₁ g₂ hg₁ hg₂
    (inv_nonneg.mpr (abs_nonneg _)) (hypCoshInv_elliptic_le hdet_h hsin_s hR)
  refine ⟨hint, ?_⟩
  have h1 := integral_bergmanPairDiag1D_prod hk g₁ g₂ hg₁ hg₂ hint
  have h2 := (bergmanDiag1D_toGLReal_elliptic hk hδ τ).2
  rw [← hprod, ← h1] at h2
  rw [← h2]
  push_cast
  ring

end Lib.HilbertGalois
