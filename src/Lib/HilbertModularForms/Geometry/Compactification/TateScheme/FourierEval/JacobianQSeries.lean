module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.ThetaZDerivSpec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# RM Theta Jacobian `q`-Series, `(2πi)^g det(w_i(e_k^*))` Normalization, and Voronoi Nonvanishing

1. `rmThetaRawJacMatrix`, `rmThetaRawJacDet`, `rmThetaRatioJacDet` in `FormalQSeries F M_hi R`.
2. `rmThetaDualBasisMatrix P he` (`w_i(e_k^*)` for the dual basis `e_k^* = e · invMulP_basis k ∈ P`)
   and `qSeriesEvalP3_rmThetaRawJacDet` / `det_fderiv_thetaRatio_eq_twoPiI_detDualBasis` (giving
   the exact `(2πi)^g det(w_i(e_k^*))` normalization with no `√N(I)` factor).
3. `rmThetaRawJacDet_voronoi_hP5`: realizes every Voronoi tuple `c` as a level-index minor `m_c`
   satisfying the leading-term and support hypotheses of `exists_rmJacobian_det_not_mem_span`.
-/

@[expose] public section

noncomputable section

open Complex Matrix NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section JacMatrixDefs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Matrix of directional `z`-derivatives `(2πi)⁻¹ ∂_{e⁻¹ b''_l} θ_{m_k}|_{z=0}` in
`FormalQSeries F (rmThetaQLattice ...) R`. -/
def rmThetaRawJacMatrix (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F))
      (FormalQSeries F (rmThetaQLattice P he.2.1
        (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R) :=
  Matrix.of fun k l ↦ rmLevelThetaZDerivQSeries P he hn hr (m k) (invMulP_dualBasis P he l).1 ζ

/-- Raw theta Jacobian determinant `det((2πi)⁻¹ ∂_{e⁻¹ b''_l} θ_{m_k}|_{z=0})`. -/
def rmThetaRawJacDet (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R :=
  (rmThetaRawJacMatrix P he hn hr m ζ).det

/-- Unit theta-null series `θ_0(0, q) ∈ (FormalQSeries F (rmThetaQLattice ...) R)ˣ`. -/
def rmThetaNullZeroUnit (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    (FormalQSeries F (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R)ˣ :=
  (isUnit_rmLevelThetaNullQSeries_zero P he hn hr ζ).unit

/-- Normalized Jacobian determinant `θ_0(0, q)⁻ᵍ · det((2πi)⁻¹ ∂_{e⁻¹ b''_l} θ_{m_k}|_{z=0})` of the
projective chart ratios `θ_{m_k} / θ_0`. -/
def rmThetaRatioJacDet (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R :=
  ((rmThetaNullZeroUnit P he hn hr ζ)⁻¹ : _) ^ Module.finrank ℚ F *
    rmThetaRawJacDet P he hn hr m ζ

theorem rmThetaNullZeroUnit_pow_mul_ratio (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    (rmLevelThetaNullQSeries P he hn hr 0 ζ) ^ Module.finrank ℚ F *
        rmThetaRatioJacDet P he hn hr m ζ =
      rmThetaRawJacDet P he hn hr m ζ := by
  rw [rmThetaRatioJacDet, ← mul_assoc, ← mul_pow]
  have h1 : rmLevelThetaNullQSeries P he hn hr 0 ζ *
      ((rmThetaNullZeroUnit P he hn hr ζ)⁻¹ : _) = 1 :=
    (isUnit_rmLevelThetaNullQSeries_zero P he hn hr ζ).mul_val_inv
  rw [h1, one_pow, one_mul]

theorem rmThetaRawJacDet_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmThetaRawJacDet P he hn hr m ζ) =
      rmThetaRawJacDet P he hn hr m (Units.map φ.toMonoidHom ζ) := by
  dsimp only [rmThetaRawJacDet]
  rw [RingHom.map_det]
  congr 1; refine Matrix.ext fun k l ↦ ?_
  exact rmLevelThetaZDerivQSeries_map P he hn hr (m k) _ φ ζ

theorem rmThetaRatioJacDet_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmThetaRatioJacDet P he hn hr m ζ) =
      rmThetaRatioJacDet P he hn hr m (Units.map φ.toMonoidHom ζ) := by
  dsimp only [rmThetaRatioJacDet]
  rw [map_mul, map_pow, rmThetaRawJacDet_map]
  congr 2
  have hleft := congrArg (TateCuspData.mapFormalQSeries φ)
    ((isUnit_rmLevelThetaNullQSeries_zero P he hn hr ζ).mul_val_inv)
  rw [map_mul, map_one, rmLevelThetaNullQSeries_map] at hleft
  let U₀ := rmThetaNullZeroUnit P he hn hr ζ
  let U₁ := rmThetaNullZeroUnit P he hn hr (Units.map φ.toMonoidHom ζ)
  have hmul1 : U₁.val * TateCuspData.mapFormalQSeries φ (U₀⁻¹).val = 1 := hleft
  change TateCuspData.mapFormalQSeries φ (U₀⁻¹).val = (U₁⁻¹).val
  calc TateCuspData.mapFormalQSeries φ (U₀⁻¹).val
      = 1 * TateCuspData.mapFormalQSeries φ (U₀⁻¹).val := (one_mul _).symm
    _ = (U₁⁻¹.val * U₁.val) * TateCuspData.mapFormalQSeries φ (U₀⁻¹).val := by
        rw [Units.inv_mul]
    _ = (U₁⁻¹).val * (U₁.val * TateCuspData.mapFormalQSeries φ (U₀⁻¹).val) :=
        mul_assoc _ _ _
    _ = (U₁⁻¹).val * 1 := by rw [hmul1]
    _ = (U₁⁻¹).val := mul_one _

end JacMatrixDefs

section DualBasisAndComplexSpec

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Period matrix `w_i(e_k^*)` of the `ℤ`-basis `e_k^* = e · invMulP_basis P he k` of `P`. -/
def rmThetaDualBasisMatrix (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ :=
  Matrix.of fun k i ↦ (realEmb (rmPlaceEquiv F i) (e * (invMulP_basis P he k).1) : ℂ)

/-- Dual matrix `w_i(e⁻¹ · invMulP_dualBasis P he l)` satisfying `E^* · W = 1`. -/
def rmThetaTraceDualMatrix (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ :=
  Matrix.of fun i l ↦ (realEmb (rmPlaceEquiv F i) (e⁻¹ * (invMulP_dualBasis P he l).1) : ℂ)

theorem rmThetaDualBasisMatrix_mul_traceDual (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    rmThetaDualBasisMatrix P he * rmThetaTraceDualMatrix P he = 1 := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let bℚ := (NumberField.basisOfFractionalIdeal F (invMulP P he)).reindex (invMulP_idxEquiv P he)
  ext k l
  rw [Matrix.mul_apply]
  have hterm (i : Fin (Module.finrank ℚ F)) :
      rmThetaDualBasisMatrix P he k i * rmThetaTraceDualMatrix P he i l =
        (realEmb (rmPlaceEquiv F i) ((invMulP_basis P he k).1 * (invMulP_dualBasis P he l).1) : ℂ) := by
    dsimp only [rmThetaDualBasisMatrix, rmThetaTraceDualMatrix, Matrix.of_apply]
    rw [← Complex.ofReal_mul, ← map_mul]
    congr 1; apply congrArg (realEmb _)
    calc e * (invMulP_basis P he k).1 * (e⁻¹ * (invMulP_dualBasis P he l).1)
        = (e * e⁻¹) * ((invMulP_basis P he k).1 * (invMulP_dualBasis P he l).1) := by ring
      _ = _ := by rw [mul_inv_cancel₀ he0, one_mul]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (rmPlaceEquiv F) _
      (fun w ↦ (realEmb w ((invMulP_basis P he k).1 * (invMulP_dualBasis P he l).1) : ℂ))
      fun _ ↦ rfl,
    ← Complex.ofReal_sum, sum_realEmb_eq_trace]
  have hb_eq : (invMulP_basis P he k).1 = bℚ k := by
    dsimp only [invMulP_basis, bℚ]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    exact (NumberField.basisOfFractionalIdeal_apply F (invMulP P he)
      ((invMulP_idxEquiv P he).symm k)).symm
  have hd_eq : (invMulP_dualBasis P he l).1 = bℚ.traceDual l := rfl
  rw [hb_eq, hd_eq, mul_comm, Module.Basis.trace_traceDual_mul]
  by_cases hkl : k = l <;> simp [hkl, Matrix.one_apply]

theorem rmThetaDualBasisMatrix_det_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    (rmThetaDualBasisMatrix P he).det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det (rmThetaDualBasisMatrix_mul_traceDual P he)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h
  exact zero_ne_one h

private lemma rmLevelThetaCoord_analyticAt_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) :
    AnalyticAt ℂ (rmLevelThetaCoord P e n r τ s) 0 := by
  let τ₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hτ₀ : τ₀ ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
  have han := rmLevelThetaCoord_scaled_joint_analyticAt P he hn hr s hτ₀ 0
  have hsec : AnalyticAt ℂ (fun z : RMComplexSpace F ↦
      (rmGaussFactor e (r * r * n) τ z)⁻¹ * rmLevelThetaCoord P e n r τ s z) 0 := by
    have hpair : AnalyticAt ℂ (fun z : RMComplexSpace F ↦ (τ₀, z)) 0 :=
      analyticAt_const.prod analyticAt_id
    refine (han.comp_of_eq hpair rfl).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w)) = τ :=
      funext fun w ↦ UpperHalfPlane.ext (by simp [τ₀])
    dsimp only [Function.comp_def]; rw [hτ_eq]
  have hgauss : AnalyticAt ℂ (rmGaussFactor e (r * r * n) τ) 0 := by
    refine AnalyticAt.cexp (Finset.analyticAt_fun_sum _ fun w _ ↦ analyticAt_const.mul ?_)
    let p_w : RMComplexSpace F →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) w
    exact (p_w.analyticAt 0).pow 2
  refine (hgauss.mul hsec).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hnz : rmGaussFactor e (r * r * n) τ z ≠ 0 := Complex.exp_ne_zero _
  field_simp [hnz]

theorem fderiv_rmLevelThetaCoord_zero_eq_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0 = 0 := by
  let v : Fin (Module.finrank ℚ F) → RMComplexSpace F :=
    fun l w ↦ (realEmb w (e⁻¹ * (invMulP_dualBasis P he l).1) : ℂ)
  have hv_zero (l : Fin (Module.finrank ℚ F)) :
      fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0 (v l) = 0 := by
    have hsum := hasSum_rmLevelThetaCoord_fderiv_zero_eq_qSeries P he hn hr τ 0
      (invMulP_dualBasis P he l).2
    rw [rmLevelThetaZDerivQSeries_zero] at hsum
    have h0 : ((2 * Real.pi * Complex.I)⁻¹ *
        fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0 (v l)) = 0 := by
      simp only [FormalQSeries.coeff_zero, zero_mul] at hsum
      exact (hasSum_zero.unique hsum).symm
    have hpi : (2 * Real.pi * Complex.I : ℂ)⁻¹ ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact (mul_eq_zero.mp h0).resolve_left hpi
  have hcomm : rmThetaTraceDualMatrix P he * rmThetaDualBasisMatrix P he = 1 := by
    rw [← Matrix.inv_eq_right_inv (rmThetaDualBasisMatrix_mul_traceDual P he)]
    exact Matrix.nonsing_inv_mul _ (Ne.isUnit (rmThetaDualBasisMatrix_det_ne_zero P he))
  have hsingle (w₀ : InfinitePlace F) :
      fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0 (Pi.single w₀ (1 : ℂ)) = 0 := by
    let i₀ := (rmPlaceEquiv F).symm w₀
    have h_eq : Pi.single w₀ (1 : ℂ) = ∑ l : Fin (Module.finrank ℚ F),
        rmThetaDualBasisMatrix P he l i₀ • v l := by
      ext w
      let i := (rmPlaceEquiv F).symm w
      rw [Finset.sum_apply, Pi.single_apply]
      have hentry := congrFun (congrFun hcomm i) i₀
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      by_cases hww₀ : w = w₀
      · subst hww₀
        simp only [i, i₀, ↓reduceIte] at hentry ⊢
        rw [← hentry]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, rmThetaDualBasisMatrix, rmThetaTraceDualMatrix,
          Matrix.of_apply, v]
        rw [(rmPlaceEquiv F).apply_symm_apply w]; ring
      · have hii₀ : i ≠ i₀ := fun h ↦ hww₀ ((rmPlaceEquiv F).symm.injective h)
        simp only [hww₀, ↓reduceIte, hii₀] at hentry ⊢
        rw [← hentry]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, rmThetaDualBasisMatrix, rmThetaTraceDualMatrix,
          Matrix.of_apply, v]
        rw [(rmPlaceEquiv F).apply_symm_apply w]; ring
    rw [h_eq, map_sum]
    change ∑ l : Fin (Module.finrank ℚ F),
      (fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0) (rmThetaDualBasisMatrix P he l i₀ • v l) = 0
    exact Finset.sum_eq_zero fun l _ ↦ by rw [map_smul, hv_zero l, smul_zero]
  ext u
  have hu : u = ∑ w : InfinitePlace F, u w • Pi.single w (1 : ℂ) := by
    ext w'; rw [Finset.sum_apply, Finset.sum_eq_single w'
      (fun w _ hw ↦ by simp [hw.symm]) (by simp),
      Pi.smul_apply, Pi.single_apply]
    simp
  rw [hu, map_sum]
  change ∑ w : InfinitePlace F,
    (fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0) (u w • Pi.single w (1 : ℂ)) = 0
  exact Finset.sum_eq_zero fun w _ ↦ by rw [map_smul, hsingle w, smul_zero]

theorem qSeriesEvalP3_rmThetaRawJacDet (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n)) :
    QSeriesEvalP3 (rmThetaRawJacDet P he hn hr m (zetaLevelComplex P e n r)) τ
      ((2 * Real.pi * Complex.I)⁻¹ ^ (Module.finrank ℚ F) *
        (rmThetaDualBasisMatrix P he).det⁻¹ *
        Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
          fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 (Pi.single (rmPlaceEquiv F i) 1))) := by
  let g := Module.finrank ℚ F
  let J_coord : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun k i ↦
    fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 (Pi.single (rmPlaceEquiv F i) 1)
  let V : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun k l ↦
    (2 * Real.pi * Complex.I)⁻¹ *
      fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0
        (fun w ↦ (realEmb w (e⁻¹ * (invMulP_dualBasis P he l).1) : ℂ))
  have hV_eq : V = ((2 * Real.pi * Complex.I)⁻¹ • J_coord) * rmThetaTraceDualMatrix P he := by
    ext k l
    rw [Matrix.mul_apply]
    have hv_dec : (fun w ↦ (realEmb w (e⁻¹ * (invMulP_dualBasis P he l).1) : ℂ)) =
        ∑ i : Fin g, rmThetaTraceDualMatrix P he i l • Pi.single (rmPlaceEquiv F i) (1 : ℂ) := by
      ext w
      rw [Finset.sum_apply, Finset.sum_eq_single ((rmPlaceEquiv F).symm w)
        (fun i _ hi ↦ by
          have hne : w ≠ rmPlaceEquiv F i := fun h ↦ hi ((rmPlaceEquiv F).symm_apply_eq.mpr h).symm
          simp [hne])
        (by simp), Pi.smul_apply, Pi.single_apply]
      simp only [(rmPlaceEquiv F).apply_symm_apply w, ↓reduceIte, smul_eq_mul, mul_one]
      change (realEmb w _ : ℂ) = (realEmb (rmPlaceEquiv F ((rmPlaceEquiv F).symm w)) _ : ℂ)
      rw [(rmPlaceEquiv F).apply_symm_apply w]
    change (2 * Real.pi * Complex.I)⁻¹ * fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 _ = _
    rw [hv_dec, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change (2 * Real.pi * Complex.I)⁻¹ * (rmThetaTraceDualMatrix P he i l * J_coord k i) =
      ((2 * Real.pi * Complex.I)⁻¹ * J_coord k i) * rmThetaTraceDualMatrix P he i l
    ring
  have hdet_eq : V.det = (2 * Real.pi * Complex.I)⁻¹ ^ g *
      (rmThetaDualBasisMatrix P he).det⁻¹ * J_coord.transpose.det := by
    rw [hV_eq, Matrix.det_mul, Matrix.det_smul, Matrix.det_transpose]
    have hdetW : (rmThetaTraceDualMatrix P he).det = (rmThetaDualBasisMatrix P he).det⁻¹ := by
      have h := congrArg Matrix.det (rmThetaDualBasisMatrix_mul_traceDual P he)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact eq_inv_of_mul_eq_one_right h
    rw [hdetW, Fintype.card_fin]; ring
  change QSeriesEvalP3 (rmThetaRawJacDet P he hn hr m (zetaLevelComplex P e n r)) τ
    ((2 * Real.pi * Complex.I)⁻¹ ^ g * (rmThetaDualBasisMatrix P he).det⁻¹ * J_coord.transpose.det)
  rw [← hdet_eq]
  exact qSeriesEvalP3_det _ V τ fun k l ↦
    qSeriesEvalP3_rmLevelThetaZDeriv P he hn hr τ (m k) (invMulP_dualBasis P he l).2

theorem det_fderiv_thetaRatio_eq_twoPiI_detDualBasis (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (m : Fin (Module.finrank ℚ F) → RMLevelIndex P e (r * r * n))
    (hθ₀ : rmLevelThetaCoord P e n r τ 0 0 ≠ 0) :
    (rmLevelThetaCoord P e n r τ 0 0) ^ (Module.finrank ℚ F) *
        Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
          fderiv ℂ (fun z ↦ rmLevelThetaCoord P e n r τ (m k) z /
            rmLevelThetaCoord P e n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1)) =
      (2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
        (rmThetaDualBasisMatrix P he).det *
        ∑' ν, (rmThetaRawJacDet P he hn hr m (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ := by
  let g := Module.finrank ℚ F
  let θ₀ := rmLevelThetaCoord P e n r τ 0 0
  have hfd_div (k : Fin g) :
      fderiv ℂ (fun z ↦ rmLevelThetaCoord P e n r τ (m k) z /
          rmLevelThetaCoord P e n r τ 0 z) 0 =
        θ₀⁻¹ • fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 := by
    have h1 : HasFDerivAt (rmLevelThetaCoord P e n r τ (m k))
        (fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0) 0 :=
      (rmLevelThetaCoord_analyticAt_zero P he hn hr τ (m k)).differentiableAt.hasFDerivAt
    have h0 : HasFDerivAt (rmLevelThetaCoord P e n r τ 0)
        (fderiv ℂ (rmLevelThetaCoord P e n r τ 0) 0) 0 :=
      (rmLevelThetaCoord_analyticAt_zero P he hn hr τ 0).differentiableAt.hasFDerivAt
    have hdiv := HasFDerivAt.mul h1 (HasFDerivAt.comp 0 (hasFDerivAt_inv hθ₀) h0)
    rw [fderiv_rmLevelThetaCoord_zero_eq_zero P he hn hr τ] at hdiv
    have hdiv' : fderiv ℂ (fun z ↦ rmLevelThetaCoord P e n r τ (m k) z *
        (rmLevelThetaCoord P e n r τ 0 z)⁻¹) 0 =
        θ₀⁻¹ • fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 := by
      change fderiv ℂ (rmLevelThetaCoord P e n r τ (m k) *
          (fun x ↦ x⁻¹) ∘ rmLevelThetaCoord P e n r τ 0) 0 = _
      rw [hdiv.fderiv]; ext v; simp [θ₀]
    simpa only [div_eq_mul_inv] using hdiv'
  let J_mat : ℂ := Matrix.det (Matrix.of fun (i k : Fin g) ↦
    fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 (Pi.single (rmPlaceEquiv F i) 1))
  have hmat_det : Matrix.det (Matrix.of fun (i k : Fin g) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord P e n r τ (m k) z /
          rmLevelThetaCoord P e n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1)) =
      θ₀⁻¹ ^ g * J_mat := by
    have hmat : (Matrix.of fun (i k : Fin g) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord P e n r τ (m k) z /
          rmLevelThetaCoord P e n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1)) =
        θ₀⁻¹ • Matrix.of fun (i k : Fin g) ↦
          fderiv ℂ (rmLevelThetaCoord P e n r τ (m k)) 0 (Pi.single (rmPlaceEquiv F i) 1) := by
      ext i k; simp [hfd_div k]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have htsum := (qSeriesEvalP3_rmThetaRawJacDet P he hn hr τ m).2.tsum_eq
  rw [htsum, hmat_det]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdet0 := rmThetaDualBasisMatrix_det_ne_zero P he
  change θ₀ ^ g * (θ₀⁻¹ ^ g * J_mat) =
    (2 * Real.pi * Complex.I) ^ g * (rmThetaDualBasisMatrix P he).det *
      ((2 * Real.pi * Complex.I)⁻¹ ^ g * (rmThetaDualBasisMatrix P he).det⁻¹ * J_mat)
  have h_theta : θ₀ ^ g * (θ₀⁻¹ ^ g * J_mat) = J_mat := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hθ₀, one_pow, one_mul]
  have h_rhs : (2 * Real.pi * Complex.I) ^ g * (rmThetaDualBasisMatrix P he).det *
      ((2 * Real.pi * Complex.I)⁻¹ ^ g * (rmThetaDualBasisMatrix P he).det⁻¹ * J_mat) = J_mat := by
    calc (2 * Real.pi * Complex.I) ^ g * (rmThetaDualBasisMatrix P he).det *
          ((2 * Real.pi * Complex.I)⁻¹ ^ g * (rmThetaDualBasisMatrix P he).det⁻¹ * J_mat)
        = ((rmThetaDualBasisMatrix P he).det * (rmThetaDualBasisMatrix P he).det⁻¹) *
            ((2 * Real.pi * Complex.I) ^ g * (2 * Real.pi * Complex.I)⁻¹ ^ g) * J_mat := by ring
      _ = 1 * 1 * J_mat := by
          rw [mul_inv_cancel₀ hdet0, ← mul_pow, mul_inv_cancel₀ h2pi, one_pow]
      _ = J_mat := by ring
  exact h_theta.trans h_rhs.symm

end DualBasisAndComplexSpec

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
