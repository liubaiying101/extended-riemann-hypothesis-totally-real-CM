module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspComplexMatch
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateCurveQExp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateComplexCoords
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateLaurentHelpers
public import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1Input
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixCusp
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open Complex Filter Topology TauCeti
open Lib.HilbertModularForms.Silliman.Dyadic

section GeneralCuspQExp

private lemma notMem_zpowers_of_qParam {h δ : ℕ} (hh : 0 < h) (z : UpperHalfPlane)
    {ω : ℂ} (hω : ‖ω‖ = 1) (h0 : δ = 0 → ω ≠ 1) (hδh : δ = 0 ∨ (δ = 1 ∧ 1 < h)) :
    let w := Function.Periodic.qParam ↑h ↑z
    let hw0 : w ≠ 0 := Function.Periodic.qParam_ne_zero _
    let hω0 : ω ≠ 0 := fun h' ↦ by simp [h'] at hω
    Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0) ∉
      Subgroup.zpowers (Units.mk0 (w ^ h) (pow_ne_zero h hw0)) := by
  intro w hw0 hω0 ⟨k, hk⟩
  have hval := congrArg Units.val hk
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at hval
  have hnorm : ‖w‖ ^ ((h : ℤ) * k) = ‖w‖ ^ (δ : ℤ) := by
    have hn := congrArg norm hval
    rw [norm_zpow, norm_pow, norm_mul, norm_pow, hω, mul_one, ← zpow_natCast ‖w‖ h,
      ← zpow_mul, ← zpow_natCast ‖w‖ δ] at hn
    exact hn
  have hw_lt : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have heq : (h : ℤ) * k = (δ : ℤ) := zpow_right_injective₀ hw_pos hw_lt.ne hnorm
  rcases hδh with rfl | ⟨rfl, hh1⟩
  · have hk0 : k = 0 := (mul_eq_zero.mp heq).resolve_left (Int.natCast_ne_zero.mpr hh.ne')
    subst hk0
    simp only [zpow_zero, pow_zero, one_mul] at hval
    exact h0 rfl hval.symm
  · have hdiv : (h : ℤ) ∣ 1 := ⟨k, by simpa using heq.symm⟩
    have hhle : h ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hdiv
    omega

private lemma cusp_point_tateNormalFormCoeffs
    {N h e δ : ℕ} (hh : 0 < h) (heh : e = h)
    {ω : ℂ} (hω : ‖ω‖ = 1) (h0ℂ : δ = 0 → ω ≠ 1) (hδh : δ = 0 ∨ (δ = 1 ∧ 1 < h))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hdenom : ∀ z : UpperHalfPlane,
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ)) γ)) ↑z / (N : ℂ) =
        (δ : ℂ) * (z : ℂ) / (h : ℂ) + (1 : ℂ) / (N : ℂ))
    (hω_exp : ω = Complex.exp (2 * Real.pi * Complex.I / N))
    (z : UpperHalfPlane) :
    let w := Function.Periodic.qParam ↑h ↑z
    let hw0 : w ≠ 0 := Function.Periodic.qParam_ne_zero _
    let hω0 : ω ≠ 0 := fun h' ↦ by simp [h'] at hω
    let q : ℂˣ := Units.mk0 (w ^ e) (pow_ne_zero e hw0)
    let t : ℂˣ := Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0)
    (UpperHalfPlane.pointedWeierstrassCurve N (γ • z)).tateNormalFormCoeffs =
      (tnfA (-5 * divisorSumAt 3 (w ^ e))
          (12⁻¹ * (-5 * divisorSumAt 3 (w ^ e) - 7 * divisorSumAt 5 (w ^ e)))
          (tateUniformizationX q t) (tateUniformizationY q t),
        tnfB (-5 * divisorSumAt 3 (w ^ e))
          (12⁻¹ * (-5 * divisorSumAt 3 (w ^ e) - 7 * divisorSumAt 5 (w ^ e)))
          (tateUniformizationX q t) (tateUniformizationY q t)) := by
  intro w hw0 hω0 q t
  rw [← UpperHalfPlane.smul_mk_weierstrassPoint_denom_div N γ z,
    PointedWeierstrassCurve.tateNormalFormCoeffs_smul]
  have hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by
    simp only [q, Units.val_mk0, w, heh, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp [hh0]
  have hvc := UpperHalfPlane.complexTateVariableChange_smul_mk_weierstrassPoint z hq
    (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
      (Int.castRingHom ℝ)) γ)) ↑z / ↑N)
  rw [← PointedWeierstrassCurve.tateNormalFormCoeffs_smul complexTateVariableChange, hvc]
  have h_exp : Complex.exp (2 * Real.pi * Complex.I *
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ)) γ)) ↑z / ↑N)) = (t : ℂ) := by
    simp only [t, Units.val_mk0]
    rw [hdenom z, mul_add, Complex.exp_add, hω_exp]
    congr 1
    · simp only [w, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    · congr 1; ring
  have hnot : t ∉ Subgroup.zpowers q := by
    simpa only [q, heh] using notMem_zpowers_of_qParam hh z hω h0ℂ hδh
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    simp only [q, Units.val_mk0, norm_pow]
    exact pow_lt_one₀ (norm_nonneg w)
      (Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos) (by omega)
  have hΔ : (complexTateCurve (q : ℂ)).Δ ≠ 0 := by
    rw [UpperHalfPlane.complexTateCurve_Δ z hq]
    exact ModularForm.discriminant_ne_zero z
  have heq_tate : (complexTateCurve (q : ℂ)).toAffine.Equation
      (tateUniformizationX q t) (tateUniformizationY q t) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [complexTateCurve_a₁, complexTateCurve_a₂, complexTateCurve_a₃,
      complexTateCurve_a₄, complexTateCurve_a₆, one_mul, zero_mul, add_zero]
    linear_combination tateUniformizationY_sq_add_mul_eq_of_notMem_zpowers q t hq_norm hnot
  have hnsC : (complexTateCurve (q : ℂ)).toAffine.Nonsingular
      (tateUniformizationX q t) (tateUniformizationY q t) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq_tate
  have hpt_eq : (z.complexTateUniformization hq)
      (Additive.ofMul ↑(Units.mk0 (Complex.exp (2 * Real.pi * Complex.I *
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
          (Int.castRingHom ℝ)) γ)) ↑z / ↑N))) (Complex.exp_ne_zero _))) =
      WeierstrassCurve.Affine.Point.some (tateUniformizationX q t) (tateUniformizationY q t) hnsC := by
    have hu : Units.mk0 (Complex.exp (2 * Real.pi * Complex.I *
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
          (Int.castRingHom ℝ)) γ)) ↑z / ↑N))) (Complex.exp_ne_zero _) = t :=
      Units.ext h_exp
    rw [hu]
    exact UpperHalfPlane.complexTateUniformization_mk_of_notMem_zpowers z hq hnot hnsC
  rw [hpt_eq, tateNormalFormCoeffs_of_tateType (complexTateCurve (q : ℂ))
    (complexTateCurve_a₁ _) (complexTateCurve_a₂ _) (complexTateCurve_a₃ _) hnsC]
  simp only [complexTateCurve_a₄, complexTateCurve_a₆, q, Units.val_mk0]
  ext <;> ring_nf

lemma cusp_yOneHom_laurentQExpansion_eq
    {O : Type} [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) [CharZero (FractionRing O)]
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    {h m e δ : ℕ} (hh : 0 < h) (hm : m ≠ 0) (heδ : δ < e) (heh : e = h) (hNmh : m * h = N)
    (ζ : Oˣ) (h0 : IsUnit (1 - PowerSeries.X ^ δ * PowerSeries.C (ζ : O)))
    (hω : ‖ιK (algebraMap O (FractionRing O) (ζ : O))‖ = 1)
    (h0ℂ : δ = 0 → ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 1)
    (hδh : δ = 0 ∨ (δ = 1 ∧ 1 < h))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hdenom : ∀ z : UpperHalfPlane,
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ)) γ)) ↑z / (N : ℂ) =
        (δ : ℂ) * (z : ℂ) / (h : ℂ) + (1 : ℂ) / (N : ℂ))
    (hι_ζ : ιK (algebraMap O (FractionRing O) (ζ : O)) = Complex.exp (2 * Real.pi * Complex.I / N))
    [DecidableEq (FractionRing (PowerSeries O))]
    (φK : FractionRing O →+* FractionRing (PowerSeries O))
    (hφK : ∀ r : O, φK (algebraMap O (FractionRing O) r) =
      algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (PowerSeries.C r))
    {W : WeierstrassCurve (FractionRing (PowerSeries O))} [W.IsElliptic]
    (hW_eq : W = (tateCurvePowO O (by omega : e ≠ 0)).map
      (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))))
    {P : W.toAffine.Point}
    (hP_eq : ∃ hns, P = WeierstrassCurve.Affine.Point.some
      (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (tateXPowO e δ heδ ζ h0))
      (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (tateYPowO e δ heδ ζ h0)) hns)
    (hWP : ({ curve := W, point := P } :
      PointedWeierstrassCurve (FractionRing (PowerSeries O))) ∈
      PointedWeierstrassCurve.exactOrder (FractionRing (PowerSeries O)) N)
    [IsDomain (yOneBaseRing (FractionRing O) N)]
    (D : (Subgroup.map sl2zToPSL2R (CongruenceSubgroup.Gamma N)).CuspDatum)
    (hD_width : (D.width : ℝ) = (N : ℝ))
    (hD_scaling : ∀ z : UpperHalfPlane, D.scaling⁻¹ • z = γ • z)
    (y : yOneBaseRing (FractionRing O) N) :
    expandLaurent m hm (powOToLaurentℂ ιK
        ((yOneHomOfExactOrder φK hN4 W P hWP).val y)) =
      (Subgroup.CompactifiedQuotient.laurentQExpansion D)
        ↑(yOneRingToFunctionFieldX1 ιK hN4 y) := by
  let ψ1 : yOneBaseRing (FractionRing O) N →+* LaurentSeries ℂ :=
    (expandLaurent m hm).comp
      ((powOToLaurentℂ ιK).comp (yOneHomOfExactOrder φK hN4 W P hWP).val)
  let ψ2 : yOneBaseRing (FractionRing O) N →+* LaurentSeries ℂ :=
    (Subgroup.CompactifiedQuotient.laurentQExpansion D).toRingHom.comp
      ((FunctionFieldX1 N).val.toRingHom.comp (yOneRingToFunctionFieldX1 ιK hN4))
  change ψ1 y = ψ2 y
  suffices h : ψ1 = ψ2 from congrArg (fun f ↦ f y) h
  have he0 : e ≠ 0 := by omega
  let fa₄ : UpperHalfPlane → ℂ := fun z ↦
    -5 * divisorSumAt 3 (Function.Periodic.qParam ↑h ↑z ^ e)
  let fa₆ : UpperHalfPlane → ℂ := fun z ↦
    12⁻¹ * (-5 * divisorSumAt 3 (Function.Periodic.qParam ↑h ↑z ^ e) -
      7 * divisorSumAt 5 (Function.Periodic.qParam ↑h ↑z ^ e))
  have hω0_outer : ιK (algebraMap O (FractionRing O) (ζ : O)) ≠ 0 := fun h' ↦ by
    rw [h', norm_zero] at hω; norm_num at hω
  let fx : UpperHalfPlane → ℂ := fun z ↦
    let w := Function.Periodic.qParam ↑h ↑z
    let ω := ιK (algebraMap O (FractionRing O) (ζ : O))
    have hw0 : w ≠ 0 := Function.Periodic.qParam_ne_zero _
    tateUniformizationX (Units.mk0 (w ^ e) (pow_ne_zero e hw0))
      (Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0_outer))
  let fy : UpperHalfPlane → ℂ := fun z ↦
    let w := Function.Periodic.qParam ↑h ↑z
    let ω := ιK (algebraMap O (FractionRing O) (ζ : O))
    have hw0 : w ≠ 0 := Function.Periodic.qParam_ne_zero _
    tateUniformizationY (Units.mk0 (w ^ e) (pow_ne_zero e hw0))
      (Units.mk0 (w ^ δ * ω) (mul_ne_zero (pow_ne_zero δ hw0) hω0_outer))
  have ha₄_mero : MeromorphicAt (UpperHalfPlane.cuspFunction ↑(m * h) fa₄) 0 :=
    meromorphicAt_cuspFunction_of_analyticOnNhd hh hm
      (analyticOnNhd_const.mul (divisorSumAt_pow_analyticOnNhd 3 he0)) fun _ ↦ rfl
  have ha₆_mero : MeromorphicAt (UpperHalfPlane.cuspFunction ↑(m * h) fa₆) 0 :=
    meromorphicAt_cuspFunction_of_analyticOnNhd hh hm
      (analyticOnNhd_const.mul ((analyticOnNhd_const.mul
        (divisorSumAt_pow_analyticOnNhd 3 he0)).sub
        (analyticOnNhd_const.mul (divisorSumAt_pow_analyticOnNhd 5 he0)))) fun _ ↦ rfl
  have hx_mero : MeromorphicAt (UpperHalfPlane.cuspFunction ↑(m * h) fx) 0 :=
    meromorphicAt_cuspFunction_of_analyticOnNhd hh hm
      (tateEvalXAnalytic_analyticOnNhd heδ hω h0ℂ) fun z ↦ by
      dsimp only [fx]
      exact (tateEvalX_eq_tateUniformizationX heδ hω (Function.Periodic.qParam_ne_zero _)
        (Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos) _).symm
  have hy_mero : MeromorphicAt (UpperHalfPlane.cuspFunction ↑(m * h) fy) 0 :=
    meromorphicAt_cuspFunction_of_analyticOnNhd hh hm
      (tateEvalYAnalytic_analyticOnNhd heδ hω h0ℂ) fun z ↦ by
      dsimp only [fy]
      exact (tateEvalY_eq_tateUniformizationY heδ hω (Function.Periodic.qParam_ne_zero _)
        (Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos) _).symm
  have hW1 : W.a₁ = 1 := by
    rw [hW_eq, WeierstrassCurve.map_a₁, tateCurvePowO, WeierstrassCurve.map_a₁, tateCurve_a₁,
      map_one, map_one]
  have hW2 : W.a₂ = 0 := by
    rw [hW_eq, WeierstrassCurve.map_a₂, tateCurvePowO, WeierstrassCurve.map_a₂, tateCurve_a₂,
      map_zero, map_zero]
  have hW3 : W.a₃ = 0 := by
    rw [hW_eq, WeierstrassCurve.map_a₃, tateCurvePowO, WeierstrassCurve.map_a₃, tateCurve_a₃,
      map_zero, map_zero]
  have hW4 : W.a₄ = algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
      (tateCurvePowO O he0).a₄ := by rw [hW_eq]; rfl
  have hW6 : W.a₆ = algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
      (tateCurvePowO O he0).a₆ := by rw [hW_eq]; rfl
  obtain ⟨hns, rfl⟩ := hP_eq
  refine yOneBaseRing_ringHom_ext (K₀ := FractionRing O) hN4 ?_ ?_ ?_
  · intro r
    obtain ⟨a, c, _, rfl⟩ := IsFractionRing.div_surjective (A := O) r
    have h1 : ψ1 (baseToYOneRingHom (FractionRing O) N
        (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c)) =
        algebraMap ℂ (LaurentSeries ℂ)
          (ιK (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c)) := by
      dsimp only [ψ1, RingHom.comp_apply]
      rw [(yOneHomOfExactOrder φK hN4 W _ hWP).prop.1, map_div₀, hφK a, hφK c]
      simp only [map_div₀, powOToLaurentℂ_algebraMap, PowerSeries.map_C]
      change expandLaurent m hm ((PowerSeries.C (ιK (algebraMap O (FractionRing O) a)) :
          PowerSeries ℂ) : LaurentSeries ℂ) /
        expandLaurent m hm ((PowerSeries.C (ιK (algebraMap O (FractionRing O) c)) :
          PowerSeries ℂ) : LaurentSeries ℂ) = _
      rw [expandLaurent_powerSeries, expandLaurent_powerSeries, PowerSeries.expand_C,
        PowerSeries.expand_C]
      rfl
    have h2 : ψ2 (baseToYOneRingHom (FractionRing O) N
        (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c)) =
        algebraMap ℂ (LaurentSeries ℂ)
          (ιK (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c)) := by
      have hy_eq := yOneToFunctionFieldX1_baseToYOne ιK hN4
        (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c)
      rw [yOneToFunctionFieldX1_algebraMap] at hy_eq
      change (Subgroup.CompactifiedQuotient.laurentQExpansion D)
          ↑(yOneRingToFunctionFieldX1 ιK hN4 (baseToYOneRingHom (FractionRing O) N _)) = _
      rw [hy_eq]
      change (Subgroup.CompactifiedQuotient.laurentQExpansion D)
          (algebraMap ℂ _ (ιK (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c))) = _
      rw [AlgHom.commutes]
    exact h1.trans h2.symm
  · have h1 : ψ1 (yOneTateHom (FractionRing O) hN4
        (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))) =
        tnfA (UpperHalfPlane.laurentQExpansion ↑(m * h) fa₄)
          (UpperHalfPlane.laurentQExpansion ↑(m * h) fa₆)
          (UpperHalfPlane.laurentQExpansion ↑(m * h) fx)
          (UpperHalfPlane.laurentQExpansion ↑(m * h) fy) := by
      dsimp only [ψ1, RingHom.comp_apply]
      rw [yOneHomOfExactOrder_tateA, tateNormalFormCoeffs_of_tateType W hW1 hW2 hW3 hns, hW4, hW6,
        map_tnfA, map_tnfA,
        ← tateCurvePowO_a4_qExp ιK hh hm he0, ← tateCurvePowO_a6_qExp ιK hh hm he0,
        ← tateXPowO_qExp ιK hh hm heδ ζ h0 hω h0ℂ, ← tateYPowO_qExp ιK hh hm heδ ζ h0 hω h0ℂ]
    have h2 : ψ2 (yOneTateHom (FractionRing O) hN4
        (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))) =
        UpperHalfPlane.laurentQExpansion ↑(m * h)
          (fun z ↦ tnfA (fa₄ z) (fa₆ z) (fx z) (fy z)) := by
      have htA := yOneToFunctionFieldX1_tateA ιK hN4
      rw [yOneToFunctionFieldX1_algebraMap] at htA
      change (Subgroup.CompactifiedQuotient.laurentQExpansion D)
          ↑(yOneRingToFunctionFieldX1 ιK hN4 _) = _
      rw [htA, Subgroup.CompactifiedQuotient.laurentQExpansion_apply, hD_width,
        show (N : ℝ) = ↑(m * h) from by exact_mod_cast hNmh.symm]
      congr 1
      ext z
      rw [hD_scaling z]
      change (holoEval (γ • z)) ⟨tateAMero hN4, (tateAH N hN4).property⟩ =
        tnfA (fa₄ z) (fa₆ z) (fx z) (fy z)
      rw [holoEval_tateA]
      exact congrArg Prod.fst
        (cusp_point_tateNormalFormCoeffs hh heh hω h0ℂ hδh γ hdenom hι_ζ z)
    rw [h1, h2, laurentQExpansion_tnfA ha₄_mero ha₆_mero hx_mero hy_mero]
  · have h1 : ψ1 (yOneTateHom (FractionRing O) hN4
        (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))) =
        tnfB (UpperHalfPlane.laurentQExpansion ↑(m * h) fa₄)
          (UpperHalfPlane.laurentQExpansion ↑(m * h) fa₆)
          (UpperHalfPlane.laurentQExpansion ↑(m * h) fx)
          (UpperHalfPlane.laurentQExpansion ↑(m * h) fy) := by
      dsimp only [ψ1, RingHom.comp_apply]
      rw [yOneHomOfExactOrder_tateB, tateNormalFormCoeffs_of_tateType W hW1 hW2 hW3 hns, hW4, hW6,
        map_tnfB, map_tnfB,
        ← tateCurvePowO_a4_qExp ιK hh hm he0, ← tateCurvePowO_a6_qExp ιK hh hm he0,
        ← tateXPowO_qExp ιK hh hm heδ ζ h0 hω h0ℂ, ← tateYPowO_qExp ιK hh hm heδ ζ h0 hω h0ℂ]
    have h2 : ψ2 (yOneTateHom (FractionRing O) hN4
        (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))) =
        UpperHalfPlane.laurentQExpansion ↑(m * h)
          (fun z ↦ tnfB (fa₄ z) (fa₆ z) (fx z) (fy z)) := by
      have htB := yOneToFunctionFieldX1_tateB ιK hN4
      rw [yOneToFunctionFieldX1_algebraMap] at htB
      change (Subgroup.CompactifiedQuotient.laurentQExpansion D)
          ↑(yOneRingToFunctionFieldX1 ιK hN4 _) = _
      rw [htB, Subgroup.CompactifiedQuotient.laurentQExpansion_apply, hD_width,
        show (N : ℝ) = ↑(m * h) from by exact_mod_cast hNmh.symm]
      congr 1
      ext z
      rw [hD_scaling z]
      change (holoEval (γ • z)) ⟨tateBMero hN4, (tateBH N hN4).property⟩ =
        tnfB (fa₄ z) (fa₆ z) (fx z) (fy z)
      rw [holoEval_tateB]
      exact congrArg Prod.snd
        (cusp_point_tateNormalFormCoeffs hh heh hω h0ℂ hδh γ hdenom hι_ζ z)
    rw [h1, h2, laurentQExpansion_tnfB ha₄_mero ha₆_mero hx_mero hy_mero]

end GeneralCuspQExp

end Lib.HilbertModularForms.Geometry.Classical.X1
