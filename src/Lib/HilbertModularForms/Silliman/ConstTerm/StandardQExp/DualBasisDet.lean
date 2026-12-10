module

public import Lib.HilbertModularForms.Analytic.FourierTorus
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianVoronoi
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ComplexDlogBridge
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.QExpNorm
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Dual-Basis Determinant Sign, Canonical `ζ_O`, and Standard-`∞` Voronoi Minor

1. `rmThetaDualBasisMatrix_det_eq_sign_mul`: `(rmThetaDualBasisMatrix I he).det = ε_det * N(I) * √|disc(F)|`.
2. `stdJacSign` & `stdJacSign_cancel`: exact cancellation of `twoPiIPow (-1)`,
   `N(P.t c)⁻¹ * (√|disc(F)|)⁻¹`, and `rmCoordSign F * twoPiIPow 1 * (rmThetaDualBasisMatrix ...).det`.
3. `stdZetaO` & `stdZetaO_map_eq`: canonical unit `ζ_O : U.S.OUnrˣ` mapping to
   `zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c)` under every `φO : U.S.OUnr →+* ℂ` extending `U.G.ιO`.
4. `stdVoronoiMinor`, `stdVoronoiMinor_rawJacDet_not_mem_span`, and
   `stdVoronoiMinor_ratioJacDet_not_mem_span`: Voronoi minor `i₃` whose `rmThetaRawJacDet` and
   `rmThetaRatioJacDet` are primitive over `U.S.OUnr` (hence nonzero).
-/

@[expose] public section

noncomputable section

open Complex Ideal IsLocalRing Matrix NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section DualBasisDet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Real period matrix `w_i(e · invMulP_basis I he k)` underlying `rmThetaDualBasisMatrix`. -/
def rmThetaDualBasisMatrixReal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice I p0 e) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
  Matrix.of fun k i ↦ realEmb (rmPlaceEquiv F i) (e * (invMulP_basis I he k).1)

lemma rmThetaDualBasisMatrix_eq_map_real (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice I p0 e) :
    rmThetaDualBasisMatrix I he = (rmThetaDualBasisMatrixReal I he).map Complex.ofReal := by
  ext k i; rfl

lemma rmThetaDualBasisMatrixReal_det_sq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice I p0 e) :
    ((rmThetaDualBasisMatrixReal I he).det) ^ 2 =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ 2 *
        (NumberField.discr F : ℝ) := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let g := Module.finrank ℚ F
  let bI : Module.Basis (Fin g) ℚ F :=
    (NumberField.basisOfFractionalIdeal F (invMulP I he)).reindex (invMulP_idxEquiv I he)
  let mulE : F ≃ₗ[ℚ] F :=
    { toFun := fun x ↦ e * x
      invFun := fun x ↦ e⁻¹ * x
      left_inv := fun x ↦ inv_mul_cancel_left₀ he0 x
      right_inv := fun x ↦ mul_inv_cancel_left₀ he0 x
      map_add' := fun x y ↦ mul_add e x y
      map_smul' := fun q x ↦ by simp [Algebra.smul_def]; ring }
  let bP : Module.Basis (Fin g) ℚ F := bI.map mulE
  have hbP_apply (k : Fin g) : bP k = e * (invMulP_basis I he k).1 := by
    rw [Module.Basis.map_apply]
    change e * bI k = e * (invMulP_basis I he k).1
    congr 1
    dsimp only [bI, invMulP_basis]
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Module.Basis.map_apply]
    exact NumberField.basisOfFractionalIdeal_apply F (invMulP I he) ((invMulP_idxEquiv I he).symm k)
  let eEmb : Fin g ≃ (F →ₐ[ℚ] ℂ) := (rmPlaceEquiv F).trans (infinitePlaceAlgEquiv (F := F))
  have hM_emb : rmThetaDualBasisMatrix I he = Algebra.embeddingsMatrixReindex ℚ ℂ bP eEmb := by
    ext k i
    simp only [rmThetaDualBasisMatrix, Matrix.of_apply, Algebra.embeddingsMatrixReindex,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
      Algebra.embeddingsMatrix_apply, eEmb, infinitePlaceAlgEquiv,
      RingHom.equivRatAlgHom_apply, InfinitePlace.embedding_of_isReal_apply, realEmb, hbP_apply]
    rfl
  have hdiscr_C : ((rmThetaDualBasisMatrixReal I he).det : ℂ) ^ 2 = (Algebra.discr ℚ bP : ℂ) := by
    have h1 : (rmThetaDualBasisMatrix I he).det = ((rmThetaDualBasisMatrixReal I he).det : ℂ) := by
      rw [rmThetaDualBasisMatrix_eq_map_real]
      exact (RingHom.map_det (algebraMap ℝ ℂ) (rmThetaDualBasisMatrixReal I he)).symm
    rw [← h1, hM_emb, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bP eEmb]
    rfl
  have hdiscr_R : ((rmThetaDualBasisMatrixReal I he).det) ^ 2 = (Algebra.discr ℚ bP : ℝ) := by
    exact_mod_cast hdiscr_C
  let e₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin g :=
    Fintype.equivFinOfCardEq <| by
      rw [← Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := 𝓞 F),
        NumberField.RingOfIntegers.rank F]
  let bInt : Module.Basis (Fin g) ℚ F := (NumberField.integralBasis F).reindex e₀
  have hdiscr_bInt : Algebra.discr ℚ bInt = (NumberField.discr F : ℚ) := by
    dsimp only [bInt]
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have hdiscr_rel : Algebra.discr ℚ bP = (bInt.det bP) ^ 2 * (NumberField.discr F : ℚ) := by
    rw [← hdiscr_bInt, Module.Basis.det_apply]
    conv_lhs => rw [← bInt.toMatrix_map_vecMul bP]
    exact Algebra.discr_of_matrix_vecMul bInt (bInt.toMatrix bP)
  have hdet_mul : bInt.det bP = Algebra.norm ℚ e * bInt.det bI := by
    have h1 : bInt.det bP = bInt.det bI * bI.det bP := (bInt.det_mul_det bI bP).symm
    have h2 : bI.det bP = Algebra.norm ℚ e := by
      rw [Module.Basis.det_apply]
      have hmat : bI.toMatrix bP = LinearMap.toMatrix bI bI (Algebra.lmul ℚ F e) := by
        ext j k
        simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, bP, Module.Basis.map_apply]
        rfl
      rw [hmat, LinearMap.det_toMatrix, Algebra.norm_apply]
    rw [h1, h2, mul_comm]
  have hdet_bI : |bInt.det bI| = FractionalIdeal.absNorm (invMulP I he : FractionalIdeal (𝓞 F)⁰ F) := by
    have he_norm := NumberField.det_basisOfFractionalIdeal_eq_absNorm F (invMulP I he)
      (e₀.trans (invMulP_idxEquiv I he).symm)
    have hdet_eq : bInt.det bI =
        (NumberField.integralBasis F).det
          ((NumberField.basisOfFractionalIdeal F (invMulP I he)).reindex
            (e₀.trans (invMulP_idxEquiv I he).symm).symm) := by
      simp only [bInt, bI, Module.Basis.det_apply]
      have hmat : bInt.toMatrix bI =
          Matrix.reindex e₀ e₀ ((NumberField.integralBasis F).toMatrix
            ((NumberField.basisOfFractionalIdeal F (invMulP I he)).reindex
              (e₀.trans (invMulP_idxEquiv I he).symm).symm)) := by
        ext i j; simp [bInt, bI, Module.Basis.toMatrix_apply]
      rw [hmat, Matrix.det_reindex_self]
    rwa [hdet_eq]
  have hnorm_inv : Algebra.norm ℚ e⁻¹ = (Algebra.norm ℚ e)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ he0, map_one])
  have habs_invMulP :
      FractionalIdeal.absNorm (invMulP I he : FractionalIdeal (𝓞 F)⁰ F) =
        |Algebra.norm ℚ e|⁻¹ * FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := by
    change FractionalIdeal.absNorm
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * (I : FractionalIdeal (𝓞 F)⁰ F)) = _
    rw [map_mul, FractionalIdeal.absNorm_span_singleton, hnorm_inv, abs_inv]
  have hdet_abs : |bInt.det bP| = FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hdet_mul, abs_mul, hdet_bI, habs_invMulP, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr ((Algebra.norm_ne_zero_iff (R := ℚ)).mpr he0)), one_mul]
  have hdet_sq : (bInt.det bP) ^ 2 = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F)) ^ 2 := by
    rw [← sq_abs, hdet_abs]
  rw [hdiscr_R, hdiscr_rel, hdet_sq]
  push_cast; ring

/-- Sign `±1` of `(rmThetaDualBasisMatrixReal I he).det`. -/
def rmThetaDualBasisDetSign (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice I p0 e) : ℤ :=
  if 0 ≤ (rmThetaDualBasisMatrixReal I he).det then 1 else -1

lemma rmThetaDualBasisDetSign_sq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice I p0 e) :
    (rmThetaDualBasisDetSign I he) ^ 2 = 1 := by
  dsimp only [rmThetaDualBasisDetSign]; split_ifs <;> norm_num

omit [NumberField.IsTotallyReal F] in
lemma fractionalIdeal_absNorm_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let e := (NumberField.integralBasis F).indexEquiv (NumberField.basisOfFractionalIdeal F I)
  rw [← NumberField.det_basisOfFractionalIdeal_eq_absNorm F I e]
  exact abs_pos.mpr ((NumberField.integralBasis F).isUnit_det _).ne_zero

lemma rmThetaDualBasisMatrix_det_eq_sign_mul (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice I p0 e) :
    (rmThetaDualBasisMatrix I he).det =
      (rmThetaDualBasisDetSign I he : ℂ) *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
        (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) := by
  have hreal : (rmThetaDualBasisMatrixReal I he).det =
      (rmThetaDualBasisDetSign I he : ℝ) *
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        Real.sqrt |(NumberField.discr F : ℝ)| := by
    have hsq := rmThetaDualBasisMatrixReal_det_sq I he
    have hN_pos : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
      exact_mod_cast fractionalIdeal_absNorm_pos I
    have hdisc_nn : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by
      have h1 : (0 : ℝ) ≤ ((rmThetaDualBasisMatrixReal I he).det) ^ 2 := sq_nonneg _
      rw [hsq] at h1
      exact nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos hN_pos)
    have habs_sq : |(rmThetaDualBasisMatrixReal I he).det| ^ 2 =
        (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)|) ^ 2 := by
      rw [sq_abs, hsq, mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg hdisc_nn]
    have habs_eq : |(rmThetaDualBasisMatrixReal I he).det| =
        ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)| :=
      (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg hN_pos.le (Real.sqrt_nonneg _))).mp habs_sq
    dsimp only [rmThetaDualBasisDetSign]
    split_ifs with hnn
    · rw [Int.cast_one, one_mul, ← habs_eq, abs_of_nonneg hnn]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, ← habs_eq,
        abs_of_neg (lt_of_not_ge hnn), neg_neg]
  rw [rmThetaDualBasisMatrix_eq_map_real]
  have hmap : ((rmThetaDualBasisMatrixReal I he).map Complex.ofReal).det =
      ((rmThetaDualBasisMatrixReal I he).det : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) (rmThetaDualBasisMatrixReal I he)).symm
  rw [hmap, hreal]
  push_cast; ring

end DualBasisDet

section StdSignZetaVoronoi

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Combined sign `rmCoordSign F * rmThetaDualBasisDetSign (P.t c) (U.G.he c) ∈ {+1, -1}`. -/
def stdJacSign (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) : ℤ :=
  RMChartMinorCtx.rmCoordSign F * rmThetaDualBasisDetSign (P.t c) (U.G.he c)

lemma stdJacSign_sq (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    (stdJacSign U c) ^ 2 = 1 := by
  have hC : ((stdJacSign U c : ℤ) : ℂ) ^ 2 = 1 := by
    dsimp only [stdJacSign]
    push_cast
    rw [mul_pow, RMChartMinorCtx.rmCoordSign_sq F, one_mul]
    exact_mod_cast rmThetaDualBasisDetSign_sq (P.t c) (U.G.he c)
  exact_mod_cast hC

lemma isUnit_stdJacSign (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (R : Type*) [CommRing R] : IsUnit (stdJacSign U c : R) :=
  isUnit_iff_exists_inv.mpr ⟨(stdJacSign U c : R), by
    rw [← Int.cast_mul, ← sq, stdJacSign_sq, Int.cast_one]⟩

/-- Exact cancellation of `twoPiIPow (-1) * (N(P.t c)⁻¹ * (√|disc(F)|)⁻¹)` against
`rmCoordSign F * twoPiIPow 1 * (rmThetaDualBasisMatrix (P.t c) (U.G.he c)).det`. -/
theorem stdJacSign_cancel (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    twoPiIPow F (-1) *
        (((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ *
          ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹)) *
        ((RMChartMinorCtx.rmCoordSign F : ℂ) * twoPiIPow F 1 *
          (rmThetaDualBasisMatrix (P.t c) (U.G.he c)).det) =
      (stdJacSign U c : ℂ) := by
  have hN0 : ((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (fractionalIdeal_absNorm_pos (P.t c)).ne'
  have hD0 : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (abs_pos.mpr
      (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
  rw [rmThetaDualBasisMatrix_det_eq_sign_mul (P.t c) (U.G.he c)]
  have hpi : twoPiIPow F (-1) * twoPiIPow F 1 = 1 := twoPiIPow_inv_mul F 1
  dsimp only [stdJacSign]
  push_cast
  calc twoPiIPow F (-1) *
        (((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ *
          (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹) *
        ((RMChartMinorCtx.rmCoordSign F : ℂ) * twoPiIPow F 1 *
          ((rmThetaDualBasisDetSign (P.t c) (U.G.he c) : ℂ) *
            ((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
            (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)))
      = (twoPiIPow F (-1) * twoPiIPow F 1) *
        (((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ *
          ((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)) *
        ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
          (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)) *
        ((RMChartMinorCtx.rmCoordSign F : ℂ) *
          (rmThetaDualBasisDetSign (P.t c) (U.G.he c) : ℂ)) := by ring
    _ = 1 * 1 * 1 * ((RMChartMinorCtx.rmCoordSign F : ℂ) *
          (rmThetaDualBasisDetSign (P.t c) (U.G.he c) : ℂ)) := by
        rw [hpi, inv_mul_cancel₀ hN0, inv_mul_cancel₀ hD0]
    _ = (RMChartMinorCtx.rmCoordSign F : ℂ) *
          (rmThetaDualBasisDetSign (P.t c) (U.G.he c) : ℂ) := by ring

/-- Canonical root of unity `ζ_O ∈ U.S.OUnrˣ` lifting `zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c)`. -/
def stdZetaO (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) : U.S.OUnrˣ :=
  let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  Units.map (U.S.toUnr.comp eO.symm.toRingHom).toMonoidHom (canonYTameZetaT U c).1

theorem stdZetaO_map_eq (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    Units.map φO.toMonoidHom (stdZetaO U c) =
      zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c) := by
  let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  apply Units.ext
  change φO (U.S.toUnr (eO.symm (canonYTameZetaT U c).1)) =
    (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c) : ℂ)
  rw [← RingHom.comp_apply φO U.S.toUnr, hφO]
  have hcomp : (tameGlobalSetupOfSetup U c).ιO.comp eO.toRingHom = U.G.ιO := by
    rw [U.G.hιO_eq]
    exact cycAwayComplexHom_comp_cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c)
      (tame_dvd_left U c) (tame_dvd_sq U c)
  rw [← hcomp, RingHom.comp_apply]
  change (tameGlobalSetupOfSetup U c).ιO (eO (eO.symm (canonYTameZetaT U c).1)) = _
  rw [eO.apply_symm_apply]
  exact (canonYTameZetaT U c).2

/-- Chosen uniformizer `ϖ` of the DVR `U.S.OUnr`. -/
def stdUniformizer (U : S7CommonUnramifiedSetup P p m_aux hpm) : U.S.OUnr :=
  @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible U.S.OUnr)

lemma stdUniformizer_irreducible (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    Irreducible (stdUniformizer U) :=
  @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible U.S.OUnr)

lemma int_mem_span_stdUniformizer_dvd (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    ∀ z : ℤ, (z : U.S.OUnr) ∈ Ideal.span {stdUniformizer U} → (p : ℤ) ∣ z := by
  have hp_mem : (p : U.S.OUnr) ∈ maximalIdeal U.S.OUnr := by
    have hp1 : (p : U.S.RLoc) ∈ maximalIdeal U.S.RLoc := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      simpa using Ideal.mem_map_of_mem (algebraMap U.G.OGlob U.S.RLoc) U.S.hp_mem
    have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    rw [AdicCompletion.maximalIdeal_eq_map (R := U.S.RLoc)]
    simpa using Ideal.mem_map_of_mem (algebraMap U.S.RLoc U.S.OUnr) hp1
  have hmax_eq : maximalIdeal U.S.OUnr = Ideal.span {stdUniformizer U} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (stdUniformizer_irreducible U)
  have hp_span : ((p : ℤ) : U.S.OUnr) ∈ Ideal.span {stdUniformizer U} := by
    simpa [hmax_eq] using hp_mem
  intro z hz
  by_contra hndvd
  have hcop : IsCoprime (p : ℤ) z :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))).coprime_iff_not_dvd).mpr hndvd
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (1 : U.S.OUnr) ∈ Ideal.span {stdUniformizer U} := by
    have hcast : (a : U.S.OUnr) * ((p : ℤ) : U.S.OUnr) + (b : U.S.OUnr) * (z : U.S.OUnr) = 1 := by
      have h := congrArg (Int.cast : ℤ → U.S.OUnr) hab
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using h
    rw [← hcast]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp_span) (Ideal.mul_mem_left _ _ hz)
  have htop : Ideal.span {stdUniformizer U} = ⊤ := (Ideal.eq_top_iff_one _).mpr h1
  rw [← hmax_eq] at htop
  exact (IsLocalRing.maximalIdeal.isMaximal U.S.OUnr).ne_top htop

/-- Standard-`∞` Voronoi lattice witness tuple `c_v` from `exists_rmJacobian_det_not_mem_span`. -/
def stdVoronoiTuple (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Fin (Module.finrank ℚ F) →
      ((invMulP (P.t c) (U.G.he c) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ :=
  (exists_rmJacobian_det_not_mem_span (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (by have := U.G.hr3 c; omega) (M_hi := rmThetaQLattice (P.t c) (U.G.he c).2.1
      (mul_ne_zero (mul_ne_zero (U.G.hr c).pos.ne' (U.G.hr c).pos.ne') one_ne_zero))
    (O_unr := U.S.OUnr) (ϖ := stdUniformizer U) (Fact.out : p.Prime)
    (int_mem_span_stdUniformizer_dvd U)).choose

/-- Standard-`∞` Voronoi P5 minor `i₃` realizing `stdVoronoiTuple U c`. -/
def stdVoronoiMinor (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) :=
  voronoiLevelIndex (P.t c) (U.G.he c) odd_one (U.G.hr c) (stdVoronoiTuple U c)

/-- `rmThetaRawJacDet` at `stdVoronoiMinor U c` has a coefficient outside `Ideal.span {ϖ}`. -/
theorem stdVoronoiMinor_rawJacDet_not_mem_span (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    ∃ μ, (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c)
        (stdVoronoiMinor U c) (stdZetaO U c)).coeff μ ∉ Ideal.span {stdUniformizer U} := by
  have hspec := (exists_rmJacobian_det_not_mem_span (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (by have := U.G.hr3 c; omega) (M_hi := rmThetaQLattice (P.t c) (U.G.he c).2.1
      (mul_ne_zero (mul_ne_zero (U.G.hr c).pos.ne' (U.G.hr c).pos.ne') one_ne_zero))
    (O_unr := U.S.OUnr) (ϖ := stdUniformizer U) (Fact.out : p.Prime)
    (int_mem_span_stdUniformizer_dvd U)).choose_spec
  obtain ⟨A, ν, u, _, _, hν, hsupp, hu, hlead, hdet⟩ :=
    rmThetaRawJacDet_voronoi_hP5 (P.t c) (U.G.he c) odd_one (U.G.hr c) rfl
      (stdZetaO U c) (stdVoronoiTuple U c) hspec.1
  obtain ⟨μ, hμ⟩ := hspec.2 A ν hν hsupp u hu hlead
  exact ⟨μ, by simpa only [stdVoronoiMinor, hdet μ] using hμ⟩

/-- `rmThetaRatioJacDet` at `stdVoronoiMinor U c` has a coefficient outside `Ideal.span {ϖ}`
(hence is primitive and nonzero over `U.S.OUnr`). -/
theorem stdVoronoiMinor_ratioJacDet_not_mem_span (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    ∃ μ, (rmThetaRatioJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c)
        (stdVoronoiMinor U c) (stdZetaO U c)).coeff μ ∉ Ideal.span {stdUniformizer U} := by
  by_contra h_all
  push Not at h_all
  obtain ⟨μ, hμ⟩ := stdVoronoiMinor_rawJacDet_not_mem_span U c
  apply hμ
  rw [← rmThetaNullZeroUnit_pow_mul_ratio (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (stdVoronoiMinor U c) (stdZetaO U c)]
  change ∑ pq ∈ posPairs _ μ, _ * _ ∈ Ideal.span {stdUniformizer U}
  exact Ideal.sum_mem _ fun pq _ ↦ Ideal.mul_mem_left _ _ (h_all pq.2)

theorem stdVoronoiMinor_ratioJacDet_ne_zero (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    rmThetaRatioJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c)
        (stdVoronoiMinor U c) (stdZetaO U c) ≠ 0 := by
  obtain ⟨μ, hμ⟩ := stdVoronoiMinor_ratioJacDet_not_mem_span U c
  intro h0
  apply hμ
  rw [h0, FormalQSeries.coeff_zero]
  exact Ideal.zero_mem _

end StdSignZetaVoronoi

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
