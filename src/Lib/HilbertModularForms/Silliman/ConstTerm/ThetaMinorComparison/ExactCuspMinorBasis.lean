module

public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonGauss
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Valuation

/-!
# Fractional-Ideal Basis Determinant and Even-Cusp Lattices
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section BasisDet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Index equivalence for `NumberField.fractionalIdealBasis F J.val` to `Fin (finrank ℚ F)`. -/
def fracIdealIdxEquiv (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Module.Free.ChooseBasisIndex ℤ ↥((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≃ Fin (Module.finrank ℚ F) :=
  ((NumberField.integralBasis F).indexEquiv (NumberField.basisOfFractionalIdeal F J)).symm.trans
    (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis (NumberField.integralBasis F)]))

/-- `Fin g`-indexed `ℤ`-basis of an invertible fractional ideal `J`. -/
def fracIdealZBasis (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ
      ↥(Submodule.restrictScalars ℤ ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :=
  let e_sub : ↥((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≃ₗ[ℤ]
      ↥(Submodule.restrictScalars ℤ ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Module.Basis.map (NumberField.fractionalIdealBasis F J.val) e_sub).reindex (fracIdealIdxEquiv J)

/-- Complex embedding matrix `(B_J)_{i, j} = realEmb (rmPlaceEquiv F i) (fracIdealZBasis J j)`. -/
def fracIdealBasisEmbMatrix (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ :=
  Matrix.of fun i j ↦ (realEmb (rmPlaceEquiv F i) (fracIdealZBasis J j).1 : ℂ)

/-- Exact formula for `(fracIdealBasisEmbMatrix J).det` up to sign: `± N(J) · √|disc(F)|`. -/
theorem det_fracIdealBasisEmbMatrix_eq_sign_mul (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ s : ℤˣ,
      (fracIdealBasisEmbMatrix J).det =
        ((s : ℤ) : ℂ) *
          ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
          (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) := by
  let g := Module.finrank ℚ F
  let bℚ : Module.Basis (Fin g) ℚ F :=
    (NumberField.basisOfFractionalIdeal F J).reindex (fracIdealIdxEquiv J)
  let B : Matrix (Fin g) (Fin g) ℝ :=
    Matrix.of fun k i ↦ realEmb (rmPlaceEquiv F i) (bℚ k)
  have hb_eq (k : Fin g) : (fracIdealZBasis J k).1 = bℚ k := by
    dsimp only [fracIdealZBasis, bℚ]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    exact (NumberField.basisOfFractionalIdeal_apply F J ((fracIdealIdxEquiv J).symm k)).symm
  have hB_coe : (fracIdealBasisEmbMatrix J).det = (B.det : ℂ) := by
    rw [← Matrix.det_transpose (fracIdealBasisEmbMatrix J)]
    have heq : (fracIdealBasisEmbMatrix J).transpose = Complex.ofRealHom.mapMatrix B := by
      apply Matrix.ext; intro k i
      simp [fracIdealBasisEmbMatrix, B, hb_eq]
    rw [heq]; exact (RingHom.map_det Complex.ofRealHom B).symm
  let e₀ := (NumberField.integralBasis F).indexEquiv (NumberField.basisOfFractionalIdeal F J)
  let σ := e₀.trans (fracIdealIdxEquiv J)
  let b₀' : Module.Basis (Fin g) ℚ F := (NumberField.integralBasis F).reindex σ
  let B₀ : Matrix (Fin g) (Fin g) ℝ :=
    Matrix.of fun k i ↦ realEmb (rmPlaceEquiv F i) (b₀' k)
  let M_ch : Matrix (Fin g) (Fin g) ℚ := b₀'.toMatrix bℚ
  have hB_eq : B = ((Rat.castHom ℝ).mapMatrix M_ch.transpose) * B₀ := by
    apply Matrix.ext; intro k i
    simp only [B, B₀, M_ch, Matrix.of_apply, Matrix.mul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply, Rat.coe_castHom]
    conv_lhs => rw [← b₀'.sum_repr (bℚ k)]
    rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, map_mul]; simp
  have hB₀_sq : B₀.det ^ 2 = (NumberField.discr F : ℝ) := by
    have hBBt : B₀ * B₀.transpose = (Rat.castHom ℝ).mapMatrix (Algebra.traceMatrix ℚ b₀') := by
      apply Matrix.ext; intro k l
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
        apply Matrix.ext; intro k l
        simp only [Algebra.traceMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          NumberField.integralBasis_apply, Algebra.traceForm_apply, ← map_mul]
        exact (Algebra.coe_trace_int _).symm
      rw [Algebra.discr_def, htm, ← RingHom.map_det (algebraMap ℤ ℚ), ← Algebra.discr_def,
        ← NumberField.discr_eq_discr F (RingOfIntegers.basis F)]
      rfl
    rw [hsq, hdiscr_b₀']; exact_mod_cast rfl
  have hdet_abs : |M_ch.det| = FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) := by
    have heq := det_basisOfFractionalIdeal_eq_absNorm F J e₀
    have hre : M_ch.det =
        (NumberField.integralBasis F).det
          ((NumberField.basisOfFractionalIdeal F J).reindex e₀.symm) := by
      rw [Module.Basis.det_apply]
      have hmat : M_ch =
          ((NumberField.integralBasis F).toMatrix
            ((NumberField.basisOfFractionalIdeal F J).reindex e₀.symm)).submatrix σ.symm σ.symm := by
        apply Matrix.ext; intro i j
        simp [M_ch, b₀', bℚ, σ, Module.Basis.toMatrix_apply]
      rw [hmat, Matrix.det_submatrix_equiv_self]
    rw [hre, heq]
  have hBdet_sq : B.det ^ 2 =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ 2 *
        (NumberField.discr F : ℝ) := by
    rw [hB_eq, Matrix.det_mul, ← RingHom.map_det (Rat.castHom ℝ), Matrix.det_transpose,
      mul_pow, hB₀_sq]
    congr 1
    have hq : M_ch.det ^ 2 = FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
      rw [← sq_abs M_ch.det, hdet_abs]
    rw [Rat.coe_castHom]; exact_mod_cast hq
  have hnormJ_pos : (0 : ℝ) < ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr J.ne_zero))
  have hdisc_nn : (0 : ℝ) ≤ (NumberField.discr F : ℝ) :=
    nonneg_of_mul_nonneg_right (hBdet_sq ▸ sq_nonneg B.det) (sq_pos_of_pos hnormJ_pos)
  let rhs : ℝ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
    Real.sqrt |(NumberField.discr F : ℝ)|
  have hrhs_sq : B.det ^ 2 = rhs ^ 2 := by
    dsimp only [rhs]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg hdisc_nn, hBdet_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrhs_sq with hpos | hneg
  · exact ⟨1, by rw [hB_coe, hpos]; simp [rhs]⟩
  · exact ⟨-1, by rw [hB_coe, hneg]; simp [rhs]⟩

lemma det_fracIdealBasisEmbMatrix_ne_zero (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (fracIdealBasisEmbMatrix J).det ≠ 0 := by
  obtain ⟨s, hs⟩ := det_fracIdealBasisEmbMatrix_eq_sign_mul J
  rw [hs]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Int.cast_ne_zero.mpr s.ne_zero
  · exact Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr J.ne_zero)
  · exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'

end BasisDet

section CuspLattices

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Derivative-coordinate lattice `J = Δ⁻¹ · P.t cl · cuspU1 P cl γ`. -/
def evenCuspDerivIdeal (P : PolarizationData F) (cl : NarrowClassGroup F) (γ : GL (Fin 2) F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  (toPrincipalIdeal (𝓞 F) F γ.det)⁻¹ * P.t cl * cuspU1 P cl γ

/-- Voronoi ambient lattice `Λ' = e⁻¹ · P.t cl · cuspU1 P cl γ`. -/
def evenCuspVoronoiIdeal (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M.e cl)⁻¹)
    (spanSingleton_ne_zero_iff.mpr (inv_ne_zero (ne_zero_of_isTotallyPositive (M.he cl).2.1))) *
    P.t cl * cuspU1 P cl γ

/-- Shifted lattice `(r e)⁻¹ · P.t cl · cuspU1 P cl γ` containing every `y - y_s`. -/
def evenCuspShiftIdeal (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((M.r cl : F) * M.e cl)⁻¹)
    (spanSingleton_ne_zero_iff.mpr (inv_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (M.hr cl).pos.ne')
        (ne_zero_of_isTotallyPositive (M.he cl).2.1)))) *
    P.t cl * cuspU1 P cl γ

/-- Fourier exponent lattice `(e / (2 Δ)) · (evenCuspShiftIdeal)²` for single-Poisson series. -/
def evenCuspQLat (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M.e cl / (2 * (γ.det : F))))
    (spanSingleton_ne_zero_iff.mpr
      (div_ne_zero (ne_zero_of_isTotallyPositive (M.he cl).2.1) (mul_ne_zero two_ne_zero γ.det.ne_zero))) *
    (evenCuspShiftIdeal M cl γ) ^ 2

lemma sub_evenCuspShiftY_mem (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    {y : F} (hy : y ∈ (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ :
      FractionalIdeal (𝓞 F)⁰ F)) :
    y - evenCuspShiftY M cl γ s ∈ (evenCuspShiftIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
  let e := M.e cl; let r := M.r cl; let N := r * r * 1
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (M.hr cl).pos.ne'
  let Dinv := FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  let rD := FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) * e)⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have h1_ri : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (r : F)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left
      (spanSingleton_le_iff_mem.mpr ((mem_one_iff (𝓞 F)⁰).mpr ⟨(r : 𝓞 F), map_natCast _ r⟩))
      (FractionalIdeal.zero_le (FractionalIdeal.spanSingleton (𝓞 F)⁰ (r : F)⁻¹))
    rwa [← map_mul, inv_mul_cancel₀ hrF, map_one, mul_one] at h
  have hD_le : Dinv ≤ rD := by
    dsimp only [Dinv, rD]; rw [mul_inv, map_mul, mul_assoc]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_ri (FractionalIdeal.zero_le _))
  have hy_mem : y ∈ rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) :=
    (mul_le_mul_of_nonneg_right hD_le (FractionalIdeal.zero_le _))
      (cuspDualU1_le_invP_mul_cuspU1 P cl (M.he cl).1 he0 γ hy)
  have hrN : (r : F) * ((N : F) * e)⁻¹ = ((r : F) * e)⁻¹ := by
    rw [show (N : F) = (r : F) * (r : F) by simp [N]]; field_simp [hrF, he0]
  have ha_s : (r : F) * rmLevelU0 (P.t cl) e N s ∈ rD := by
    have hv0 := rmLevelU0_mem_dual0 (P.t cl) e N s
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv] at hv0
    have h := FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ (r : F)) hv0
    rwa [← mul_assoc, ← map_mul, hrN] at h
  have hb_s : (r : F) * rmLevelU1 (P.t cl) e N s ∈
      rD * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have hv1 := rmLevelU1_mem_dual1 (P.t cl) e N s
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv] at hv1
    have h := FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ (r : F)) hv1
    rw [← mul_assoc, ← map_mul, hrN] at h
    have hrD_per : rD * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) * e)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      dsimp only [rD]; rw [coe_periodIdeal_eq_inv_mul_dual, mul_assoc,
        ← mul_assoc (P.t cl : FractionalIdeal (𝓞 F)⁰ F), mul_inv_cancel₀ (P.t cl).ne_zero, one_mul]
    exact hrD_per.symm ▸ h
  have hys_mem : evenCuspShiftY M cl γ s ∈ rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [evenCuspShiftY]
    refine ((rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).add_mem ?_ ?_
    · exact FractionalIdeal.mul_mem_mul ha_s
        ((le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ _ ≤ _) (mem_spanSingleton_self (𝓞 F)⁰ _))
    · have h := FractionalIdeal.mul_mem_mul hb_s
        (mem_spanSingleton_self (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0))
      have hle : rD * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) ≤
          rD * (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_assoc, mul_comm (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)]
        exact mul_le_mul_of_nonneg_left le_sup_right (FractionalIdeal.zero_le _)
      exact hle h
  exact ((evenCuspShiftIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem
    hy_mem hys_mem

lemma mul_sub_evenCuspShiftY_mem_derivIdeal (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) (γ : GL (Fin 2) F)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    {y : F} (hy : y ∈ (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ :
      FractionalIdeal (𝓞 F)⁰ F)) :
    ((M.r cl : F) * M.e cl / (γ.det : F)) * (y - evenCuspShiftY M cl γ s) ∈
      (evenCuspDerivIdeal P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
  have hre : (M.r cl : F) * M.e cl ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (M.hr cl).pos.ne') (ne_zero_of_isTotallyPositive (M.he cl).2.1)
  have h := FractionalIdeal.mul_mem_mul
    (mem_spanSingleton_self (𝓞 F)⁰ ((M.r cl : F) * M.e cl / (γ.det : F)))
    (sub_evenCuspShiftY_mem M cl γ s hy)
  have heq : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((M.r cl : F) * M.e cl / (γ.det : F)) *
      (evenCuspShiftIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) =
      (evenCuspDerivIdeal P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ _ *
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((M.r cl : F) * M.e cl)⁻¹ * _ * _) =
      ((toPrincipalIdeal (𝓞 F) F γ.det)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ).val * _ * _
    rw [Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, spanSingleton_inv,
      ← mul_assoc, ← mul_assoc, ← map_mul]; congr 3
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hre, one_mul]
  exact heq ▸ h

lemma evenCuspQuad_mem_qLat (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    {y : F} (hy : y ∈ (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ :
      FractionalIdeal (𝓞 F)⁰ F)) :
    evenCuspQuad (M.e cl) γ (y - evenCuspShiftY M cl γ s) ∈
      (evenCuspQLat M cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
  have hx := sub_evenCuspShiftY_mem M cl γ s hy
  dsimp only [evenCuspQuad, evenCuspQLat, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [sq, sq]
  exact FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ _)
    (FractionalIdeal.mul_mem_mul hx hx)

omit [IsTotallyReal F] in
lemma finite_evenCuspQuad_fiber {e : F} (he0 : e ≠ 0) (γ : GL (Fin 2) F) (y_s ν : F) :
    ({y : ↥(cuspDualU1 he0 γ : Submodule (𝓞 F) F) | evenCuspQuad e γ ((y : F) - y_s) = ν}).Finite := by
  let S := {y : ↥(cuspDualU1 he0 γ : Submodule (𝓞 F) F) | evenCuspQuad e γ ((y : F) - y_s) = ν}
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hsub : Subtype.val '' S ⊆ {y₀.1, 2 * y_s - y₀.1} := by
      rintro _ ⟨y, hy, rfl⟩
      have hq : (e / (2 * (γ.det : F))) * ((y.1 - y_s) ^ 2) =
          (e / (2 * (γ.det : F))) * ((y₀.1 - y_s) ^ 2) := hy.trans hy₀.symm
      have hc0 : e / (2 * (γ.det : F)) ≠ 0 :=
        div_ne_zero he0 (mul_ne_zero two_ne_zero γ.det.ne_zero)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc0 hq) with h | h
      · left; linear_combination h
      · right; exact Set.mem_singleton_iff.mpr (by linear_combination h)
    exact (Set.Finite.subset (Set.toFinite _) hsub).of_finite_image Subtype.val_injective.injOn
  · change S.Finite; rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Every `c_v ∈ evenCuspVoronoiIdeal M cl γ` admits a level-`r²` index `s` and `y₀ ∈ cuspDualU1`
such that `y₀ - evenCuspShiftY M cl γ s = r⁻¹ * c_v`. -/
theorem exists_levelIndex_of_mem_voronoiIdeal (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) (γ : GL (Fin 2) F)
    {c_v : F} (hc : c_v ∈ (evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
      (y₀ : ↥(cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F)),
      (y₀ : F) - evenCuspShiftY M cl γ s = (M.r cl : F)⁻¹ * c_v := by
  let e := M.e cl; let r := M.r cl; let N := r * r * 1
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (M.hr cl).pos.ne'
  have hNF : (N : F) ≠ 0 := by rw [show (N : F) = (r : F) * (r : F) by simp [N]]; exact mul_ne_zero hrF hrF
  let Dinv := FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  have hD_per : Dinv * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [Dinv]; rw [coe_periodIdeal_eq_inv_mul_dual, mul_assoc,
      ← mul_assoc (P.t cl : FractionalIdeal (𝓞 F)⁰ F), mul_inv_cancel₀ (P.t cl).ne_zero, one_mul]
  let I₀ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ a * Dinv
  let I₁ : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ c *
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
  have hV_eq : (evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) = I₀ ⊔ I₁ := by
    change Dinv * (FractionalIdeal.spanSingleton (𝓞 F)⁰ a +
      FractionalIdeal.spanSingleton (𝓞 F)⁰ c * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) = I₀ + I₁
    rw [mul_add]; congr 1
    · exact mul_comm _ _
    · dsimp only [I₁]; rw [mul_left_comm Dinv, hD_per]
  rw [hV_eq] at hc
  obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp
    (show c_v ∈ (I₀ : Submodule (𝓞 F) F) ⊔ (I₁ : Submodule (𝓞 F) F) from hc)
  obtain ⟨u₀, hu₀, rfl⟩ := mem_singleton_mul.mp (show z₀ ∈ I₀ from hz₀)
  obtain ⟨u₁, hu₁, rfl⟩ := mem_singleton_mul.mp (show z₁ ∈ I₁ from hz₁)
  let v₀ : F := -(N : F)⁻¹ * u₀; let v₁ : F := -(N : F)⁻¹ * u₁
  have hv₀ : v₀ ∈ rmDualIdeal0 (P.t cl) e N := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv,
      mul_inv, map_mul, mul_assoc]
    show (-(N : F)⁻¹) * u₀ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * Dinv
    rw [neg_mul]; exact ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * Dinv :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem
      (mem_singleton_mul.mpr ⟨u₀, hu₀, rfl⟩)
  have hv₁ : v₁ ∈ rmDualIdeal1 e N := by
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, mem_coeToSubmodule, spanSingleton_inv,
      mul_inv, map_mul, mul_assoc]
    show (-(N : F)⁻¹) * u₁ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (N : F)⁻¹ * _
    rw [neg_mul]; exact ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (N : F)⁻¹ *
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem
      (mem_singleton_mul.mpr ⟨u₁, hu₁, rfl⟩)
  let s₀ : RMThetaIndex (P.t cl) e N := Submodule.Quotient.mk ⟨v₀, hv₀⟩
  let s₁ : RMDualIndex1 (P.t cl) e N := Submodule.Quotient.mk ⟨v₁, hv₁⟩
  let s : RMLevelIndex (P.t cl) e N := (s₀, s₁)
  have hd0 : rmLevelU0 (P.t cl) e N s - v₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let K₀ := (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 (P.t cl) e N)
    dsimp only [rmLevelU0, s]; by_cases h0 : s₀ = 0
    · simp only [h0, ↓reduceIte, zero_sub]
      exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem
        ((Submodule.Quotient.mk_eq_zero K₀).mp h0)
    · simp only [h0, ↓reduceIte, rmThetaLift]
      exact (Submodule.Quotient.eq K₀).mp (Quotient.out_eq s₀)
  have hd1 : rmLevelU1 (P.t cl) e N s - v₁ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    let K₁ := (rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 e N)
    dsimp only [rmLevelU1, s]; by_cases h1 : s₁ = 0
    · simp only [h1, ↓reduceIte, zero_sub]
      exact ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem
        ((Submodule.Quotient.mk_eq_zero K₁).mp h1)
    · simp only [h1, ↓reduceIte, rmDualLift1]
      exact (Submodule.Quotient.eq K₁).mp (Quotient.out_eq s₁)
  let w₀ : F := (r : F) * (rmLevelU0 (P.t cl) e N s - v₀)
  let w₁ : F := (r : F) * (rmLevelU1 (P.t cl) e N s - v₁)
  have hw₀ : w₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show w₀ = algebraMap (𝓞 F) F (r : 𝓞 F) * (rmLevelU0 (P.t cl) e N s - v₀) by simp [w₀],
      ← Algebra.smul_def]
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (r : 𝓞 F) hd0
  have hw₁ : w₁ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show w₁ = algebraMap (𝓞 F) F (r : 𝓞 F) * (rmLevelU1 (P.t cl) e N s - v₁) by simp [w₁],
      ← Algebra.smul_def]
    exact ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (r : 𝓞 F) hd1
  let y₀_val : F := w₀ * a + w₁ * c
  have hy₀_U1 : y₀_val ∈ (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) := by
    refine ((cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
    · exact (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ a ≤ _)
        (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hw₀ (mem_spanSingleton_self (𝓞 F)⁰ a))
    · exact (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ c * _ ≤ _)
        (by rw [mul_comm w₁ c]; exact FractionalIdeal.mul_mem_mul (mem_spanSingleton_self (𝓞 F)⁰ c) hw₁)
  refine ⟨s, ⟨y₀_val, cuspU1_le_cuspDualU1 P cl (M.he cl).1 he0 γ hy₀_U1⟩, ?_⟩
  change w₀ * a + w₁ * c - ((r : F) * rmLevelU0 (P.t cl) e N s * a + (r : F) * rmLevelU1 (P.t cl) e N s * c) =
    (r : F)⁻¹ * (a * u₀ + c * u₁)
  dsimp only [w₀, w₁, v₀, v₁]
  rw [show (N : F) = (r : F) * (r : F) by simp [N]]
  field_simp [hrF]; ring

end CuspLattices

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
