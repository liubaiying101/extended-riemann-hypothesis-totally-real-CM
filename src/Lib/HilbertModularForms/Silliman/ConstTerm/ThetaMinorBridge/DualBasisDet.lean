module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianQSeries
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Mathlib.Algebra.Order.Star.Real

/-!
# Exact Determinant of `rmThetaDualBasisMatrix`

Proves `det_rmThetaDualBasisMatrix_eq_sign_mul`:
`(rmThetaDualBasisMatrix P he).det = ± N(P) · √|disc(F)|`
for any totally real number field `F`, invertible fractional ideal `P`, and `IsOddPolChoice P p0 e`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section DualBasisDet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Exact formula for `(rmThetaDualBasisMatrix P he).det` up to sign:
`det = ± N(P) · √|disc(F)|`. -/
theorem det_rmThetaDualBasisMatrix_eq_sign_mul (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) :
    ∃ s : ℤˣ,
      (rmThetaDualBasisMatrix P he).det =
        ((s : ℤ) : ℂ) *
          ((FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
          (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) := by
  let g := Module.finrank ℚ F
  let J := invMulP P he
  let bℚ : Module.Basis (Fin g) ℚ F :=
    (NumberField.basisOfFractionalIdeal F J).reindex (invMulP_idxEquiv P he)
  let A : Matrix (Fin g) (Fin g) ℝ :=
    Matrix.of fun k i ↦ realEmb (rmPlaceEquiv F i) (e * (invMulP_basis P he k).1)
  let B : Matrix (Fin g) (Fin g) ℝ :=
    Matrix.of fun k i ↦ realEmb (rmPlaceEquiv F i) (bℚ k)
  have hA_coe : (rmThetaDualBasisMatrix P he).det = (A.det : ℂ) := by
    change (Complex.ofRealHom.mapMatrix A).det = (A.det : ℂ)
    exact (RingHom.map_det Complex.ofRealHom A).symm
  have hb_eq (k : Fin g) : (invMulP_basis P he k).1 = bℚ k := by
    dsimp only [invMulP_basis, bℚ]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    exact (NumberField.basisOfFractionalIdeal_apply F (invMulP P he)
      ((invMulP_idxEquiv P he).symm k)).symm
  have hA_mul : A = B * Matrix.diagonal (fun i ↦ realEmb (rmPlaceEquiv F i) e) := by
    ext k i
    simp [A, B, Matrix.mul_diagonal, map_mul, hb_eq, mul_comm]
  have hprod_e : (∏ i : Fin g, realEmb (rmPlaceEquiv F i) e) = ((Algebra.norm ℚ e : ℚ) : ℝ) := by
    rw [Fintype.prod_equiv (rmPlaceEquiv F) _ (fun w ↦ realEmb w e) (fun _ ↦ rfl)]
    exact_mod_cast prod_realEmb_eq_norm e
  have hAdet : A.det = B.det * ((Algebra.norm ℚ e : ℚ) : ℝ) := by
    rw [hA_mul, Matrix.det_mul, Matrix.det_diagonal, hprod_e]
  let e₀ := (NumberField.integralBasis F).indexEquiv (NumberField.basisOfFractionalIdeal F J)
  let σ := e₀.trans (invMulP_idxEquiv P he)
  let b₀' : Module.Basis (Fin g) ℚ F := (NumberField.integralBasis F).reindex σ
  let B₀ : Matrix (Fin g) (Fin g) ℝ :=
    Matrix.of fun k i ↦ realEmb (rmPlaceEquiv F i) (b₀' k)
  let M_ch : Matrix (Fin g) (Fin g) ℚ := b₀'.toMatrix bℚ
  have hB_eq : B = ((Rat.castHom ℝ).mapMatrix M_ch.transpose) * B₀ := by
    ext k i
    simp only [B, B₀, M_ch, Matrix.of_apply, Matrix.mul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply, Rat.coe_castHom]
    conv_lhs => rw [← b₀'.sum_repr (bℚ k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    simp
  have hB₀_sq : B₀.det ^ 2 = (NumberField.discr F : ℝ) := by
    have hBBt : B₀ * B₀.transpose = (Rat.castHom ℝ).mapMatrix (Algebra.traceMatrix ℚ b₀') := by
      ext k l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B₀, Matrix.of_apply, ← map_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply, Rat.coe_castHom]
      rw [Fintype.sum_equiv (rmPlaceEquiv F) _ (fun w ↦ realEmb w (b₀' k * b₀' l)) (fun _ ↦ rfl)]
      exact sum_realEmb_eq_trace (b₀' k * b₀' l)
    have hsq : B₀.det ^ 2 = ((Algebra.discr ℚ b₀' : ℚ) : ℝ) := by
      calc B₀.det ^ 2 = B₀.det * B₀.transpose.det := by rw [sq, Matrix.det_transpose]
        _ = (B₀ * B₀.transpose).det := (Matrix.det_mul _ _).symm
        _ = ((Rat.castHom ℝ).mapMatrix (Algebra.traceMatrix ℚ b₀')).det := by rw [hBBt]
        _ = ((Algebra.discr ℚ b₀' : ℚ) : ℝ) := by
            rw [← RingHom.map_det (Rat.castHom ℝ), ← Algebra.discr_def]; rfl
    have hdiscr_b₀' : Algebra.discr ℚ b₀' = (NumberField.discr F : ℚ) := by
      dsimp only [b₀']
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex ℚ (NumberField.integralBasis F) σ]
      have htm : Algebra.traceMatrix ℚ (NumberField.integralBasis F) =
          (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)) := by
        ext k l
        simp only [Algebra.traceMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          NumberField.integralBasis_apply]
        rw [Algebra.traceForm_apply, Algebra.traceForm_apply, ← map_mul]
        exact (Algebra.coe_trace_int _).symm
      rw [Algebra.discr_def, htm, ← RingHom.map_det (algebraMap ℤ ℚ), ← Algebra.discr_def,
        ← NumberField.discr_eq_discr F (RingOfIntegers.basis F)]
      rfl
    rw [hsq, hdiscr_b₀']
    exact_mod_cast rfl
  have hdet_abs : |M_ch.det| = FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) := by
    have heq := det_basisOfFractionalIdeal_eq_absNorm F J e₀
    have hre : M_ch.det =
        (NumberField.integralBasis F).det
          ((NumberField.basisOfFractionalIdeal F J).reindex e₀.symm) := by
      rw [Module.Basis.det_apply]
      have hmat : M_ch =
          ((NumberField.integralBasis F).toMatrix
            ((NumberField.basisOfFractionalIdeal F J).reindex e₀.symm)).submatrix σ.symm σ.symm := by
        ext i j
        simp [M_ch, b₀', bℚ, σ, Module.Basis.toMatrix_apply]
      rw [hmat, Matrix.det_submatrix_equiv_self]
    rw [hre, heq]
  have hBdet_sq :
      B.det ^ 2 =
        ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ 2 *
          (NumberField.discr F : ℝ) := by
    rw [hB_eq, Matrix.det_mul, ← RingHom.map_det (Rat.castHom ℝ), Matrix.det_transpose,
      mul_pow, hB₀_sq]
    congr 1
    have hq : M_ch.det ^ 2 = FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
      rw [← sq_abs M_ch.det, hdet_abs]
    rw [Rat.coe_castHom]
    exact_mod_cast hq
  have hnorm_J : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) * |Algebra.norm ℚ e| =
      FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
    have hne : Algebra.norm ℚ e ≠ 0 := Algebra.norm_ne_zero_iff.mpr he0
    change FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ *
      (P : FractionalIdeal (𝓞 F)⁰ F)) * |Algebra.norm ℚ e| = _
    rw [map_mul, absNorm_spanSingleton_eq, Algebra.norm_inv, abs_inv,
      mul_right_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hne), one_mul]
  have hAdet_sq :
      A.det ^ 2 =
        ((FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ 2 *
          (NumberField.discr F : ℝ) := by
    rw [hAdet, mul_pow, hBdet_sq]
    have hq : FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) ^ 2 *
        (NumberField.discr F : ℚ) * (Algebra.norm ℚ e) ^ 2 =
        FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) ^ 2 * (NumberField.discr F : ℚ) := by
      rw [← sq_abs (Algebra.norm ℚ e), mul_right_comm, ← mul_pow, hnorm_J]
    exact_mod_cast hq
  have hnormP_pos : (0 : ℝ) < ((FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr P.ne_zero))
  have hdisc_nn : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by
    have h0 : 0 ≤ ((FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ 2 *
        (NumberField.discr F : ℝ) := hAdet_sq ▸ sq_nonneg A.det
    exact nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos hnormP_pos)
  let rhs : ℝ := ((FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
    Real.sqrt |(NumberField.discr F : ℝ)|
  have hrhs_sq : A.det ^ 2 = rhs ^ 2 := by
    dsimp only [rhs]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg hdisc_nn, hAdet_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrhs_sq with hpos | hneg
  · refine ⟨1, ?_⟩
    rw [hA_coe, hpos]
    simp [rhs]
  · refine ⟨-1, ?_⟩
    rw [hA_coe, hneg]
    simp [rhs]

end DualBasisDet

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
