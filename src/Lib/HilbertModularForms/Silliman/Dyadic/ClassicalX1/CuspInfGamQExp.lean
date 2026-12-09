module

public import Lib.HilbertModularForms.Geometry.Classical.X1.ModularRatioCusp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspComplexMatch
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspTateCurveQExp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateCuspMaps
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspComplexQExp
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open Complex TauCeti
open Lib.HilbertModularForms.Silliman.Dyadic

def xOneFieldCast {K₀ : Type} [Field K₀] {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (h : N₁ = N₂) :
    xOneField K₀ N₁ ≃+* xOneField K₀ N₂ := by
  subst h; exact RingEquiv.refl _

private lemma norm_exp_two_pi_I_div (N : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) = ↑(2 * Real.pi / (N : ℝ)) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exp_two_pi_I_div_ne_one {N : ℕ} (hN4 : 4 ≤ N) :
    Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  rw [show 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) = ↑(2 * Real.pi / (N : ℝ)) * Complex.I by
      push_cast; ring,
    show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = ↑((k : ℝ) * (2 * Real.pi)) * Complex.I by
      push_cast; ring] at hk
  have hre := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one] at hre
  have h1 : (1 : ℝ) / (N : ℝ) = (k : ℝ) := by
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    exact mul_right_cancel₀ h2pi (by linear_combination hre)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt : (0 : ℝ) < (k : ℝ) := by rw [← h1]; positivity
  have hk_lt : (k : ℝ) < 1 := by
    rw [← h1, div_lt_one hNpos]
    exact_mod_cast (by omega : 1 < N)
  have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp hk_gt
  have hk0 : (k : ℤ) < 1 := Int.cast_lt.mp (by simpa using hk_lt)
  omega

private lemma tateCurvePowO_baseChange_isElliptic (O : Type) [CommRing O] [IsDomain O]
    {e : ℕ} (he : e ≠ 0) :
    ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  change ((tateCurvePowO O he).map (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)))).Δ ≠ 0
  rw [WeierstrassCurve.map_Δ, tateCurvePowO, WeierstrassCurve.map_Δ]
  have hne : powSubstRingHom O he tateCurve.Δ ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff e) h0
    rw [coeff_powSubstRingHom, map_zero] at hc
    simp only [dvd_refl, ↓reduceIte, Nat.div_self (Nat.pos_of_ne_zero he),
      coeff_one_tateCurve_Δ, Int.cast_one] at hc
    exact one_ne_zero hc
  exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries O) _)).mpr hne

private lemma cusp_frac_of_yOneHom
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
    (qFrac : xOneField (FractionRing O) N →+* FractionRing (PowerSeries O))
    (hq_ext : ∀ y : yOneBaseRing (FractionRing O) N,
      qFrac (algebraMap _ _ y) = (yOneHomOfExactOrder φK hN4 W P hWP).val y)
    (x : xOneField (FractionRing O) N) :
    expandLaurent m hm (powOToLaurentℂ ιK (qFrac x)) =
      (Subgroup.CompactifiedQuotient.laurentQExpansion D)
        ↑(yOneToFunctionFieldX1 ιK hN4 x) := by
  let fL : xOneField (FractionRing O) N →+* LaurentSeries ℂ :=
    (expandLaurent m hm).comp ((powOToLaurentℂ ιK).comp qFrac)
  let fR : xOneField (FractionRing O) N →+* LaurentSeries ℂ :=
    (Subgroup.CompactifiedQuotient.laurentQExpansion D).toRingHom.comp
      ((FunctionFieldX1 N).val.toRingHom.comp (yOneToFunctionFieldX1 ιK hN4))
  change fL x = fR x
  suffices h : fL = fR from congrArg (fun f ↦ f x) h
  refine IsFractionRing.ringHom_ext (A := yOneBaseRing (FractionRing O) N) fun y ↦ ?_
  dsimp only [fL, fR, RingHom.comp_apply]
  rw [hq_ext y, yOneToFunctionFieldX1_algebraMap]
  exact cusp_yOneHom_laurentQExpansion_eq ιK hN4 hh hm heδ heh hNmh ζ h0 hω h0ℂ hδh γ hdenom
    hι_ζ φK hφK hW_eq hP_eq hWP D hD_width hD_scaling y

private lemma inf_qL_comp_cast
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ) [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M'))
    (h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ))
    {N : ℕ} [NeZero N] (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N) :
    ∃ (W : WeierstrassCurve (FractionRing (PowerSeries O))) (_ : W.IsElliptic)
      (P : W.toAffine.Point)
      (hWP : ({ curve := W, point := P } :
        PointedWeierstrassCurve (FractionRing (PowerSeries O))) ∈
        PointedWeierstrassCurve.exactOrder (FractionRing (PowerSeries O)) N),
      W = (tateCurvePowO O one_ne_zero).map
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))) ∧
      (∃ hns, P = WeierstrassCurve.Affine.Point.some
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
          (tateXPowO 1 0 one_pos
            (hζ.isUnit (Nat.mul_pos (pow_pos two_pos b) (NeZero.pos M')).ne').unit h0))
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
          (tateYPowO 1 0 one_pos
            (hζ.isUnit (Nat.mul_pos (pow_pos two_pos b) (NeZero.pos M')).ne').unit h0))
        hns) ∧
      ∀ y : yOneBaseRing (FractionRing O) N,
        ((infCuspEval O hb hM'5 hM' hϖ hζ h0).q_L.comp
          (lOfEquiv O hb (by omega : 4 ≤ M')).symm.toRingHom).comp
          (xOneFieldCast hN_eq).toRingHom (algebraMap _ _ y) =
        (yOneHomOfExactOrder (k0ToFracPowO O) hN4 W P hWP).val y := by
  subst hN_eq
  let F := FractionRing (PowerSeries O)
  let E := (tateCurvePowO O one_ne_zero).baseChange F
  let _ : E.IsElliptic := tateCurvePowO_baseChange_isElliptic O one_ne_zero
  obtain ⟨hns, hWP⟩ := infTateExactOrder O hb hM'5 hζ h0
  refine ⟨E, inferInstance, WeierstrassCurve.Affine.Point.some _ _ hns, hWP, rfl, ⟨hns, rfl⟩,
    fun y ↦ ?_⟩
  have h1 := (infCuspEval O hb hM'5 hM' hϖ hζ h0).hq_y1 y
  dsimp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    xOneFieldCast, RingEquiv.refl_apply]
  rw [h1]
  rfl

private lemma gam_qL_comp_cast
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ) [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M'))
    (h0 : IsUnit (1 - PowerSeries.X ^ 1 * PowerSeries.C ζ))
    {N : ℕ} [NeZero N] (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N) :
    ∃ (W : WeierstrassCurve (FractionRing (PowerSeries O))) (_ : W.IsElliptic)
      (P : W.toAffine.Point)
      (hWP : ({ curve := W, point := P } :
        PointedWeierstrassCurve (FractionRing (PowerSeries O))) ∈
        PointedWeierstrassCurve.exactOrder (FractionRing (PowerSeries O)) N),
      W = (tateCurvePowO O (by omega : M' ≠ 0)).map
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))) ∧
      (∃ (hns : _), P = WeierstrassCurve.Affine.Point.some
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
          (tateXPowO M' 1 (Nat.lt_of_lt_of_le (by decide) hM'5)
            (hζ.isUnit (Nat.mul_pos (pow_pos two_pos b) (NeZero.pos M')).ne').unit h0))
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))
          (tateYPowO M' 1 (Nat.lt_of_lt_of_le (by decide) hM'5)
            (hζ.isUnit (Nat.mul_pos (pow_pos two_pos b) (NeZero.pos M')).ne').unit h0))
        hns) ∧
      ∀ y : yOneBaseRing (FractionRing O) N,
        ((gamCuspEval O hb hM'5 hM' hϖ hζ h0).q_L.comp
          (lOfEquiv O hb (by omega : 4 ≤ M')).symm.toRingHom).comp
          (xOneFieldCast hN_eq).toRingHom (algebraMap _ _ y) =
        (yOneHomOfExactOrder (k0ToFracPowO O) hN4 W P hWP).val y := by
  subst hN_eq
  let F := FractionRing (PowerSeries O)
  let E := (tateCurvePowO O (by omega : M' ≠ 0)).baseChange F
  let _ : E.IsElliptic := tateCurvePowO_baseChange_isElliptic O (by omega : M' ≠ 0)
  obtain ⟨hns, hWP⟩ := gamTateExactOrder O hb hM'5 hζ h0
  refine ⟨E, inferInstance, WeierstrassCurve.Affine.Point.some _ _ hns, hWP, rfl, ⟨hns, rfl⟩,
    fun y ↦ ?_⟩
  have h1 := (gamCuspEval O hb hM'5 hM' hϖ hζ h0).hq_y1 y
  dsimp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    xOneFieldCast, RingEquiv.refl_apply]
  rw [h1]
  rfl

private lemma xOneFieldCast_symm_cancel {K : Type} [Field K] {N M : ℕ} [NeZero N] [NeZero M]
    (h : N = M) (x : xOneField K M) :
    xOneFieldCast h (xOneFieldCast h.symm x) = x := by
  subst h; rfl

theorem cuspInf_laurentQExpansion_eq
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (ιK : FractionRing O →+* ℂ)
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M'))
    (h0_inf : IsUnit (1 - ζ))
    (hι_ζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / ↑(2 ^ b * M')))
    {N : ℕ} [NeZero N] (hN_eq : N = 2 ^ b * M')
    (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing (FractionRing O) N)]
    (x : LOf O hb (by omega : 4 ≤ M')) :
    let h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ) := by
      simpa only [pow_zero, one_mul, map_sub, map_one] using h0_inf.map PowerSeries.C
    let inf := infCuspEval O hb hM'5 hM' hϖ hζ h0
    expandLaurent N (NeZero.ne N) (powOToLaurentℂ ιK (inf.q_L x)) =
      (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma N))
        ↑(yOneToFunctionFieldX1 ιK hN4
          (xOneFieldCast hN_eq.symm (lOfEquiv O hb (by omega : 4 ≤ M') x))) := by
  intro h0 inf
  have _ : CharZero (FractionRing O) := RingHom.charZero ιK
  let ζu : Oˣ := (hζ.isUnit (Nat.mul_pos (pow_pos two_pos b) (NeZero.pos M')).ne').unit
  have hζu : (ζu : O) = ζ := rfl
  have hω : ‖ιK (algebraMap O (FractionRing O) (ζu : O))‖ = 1 := by
    rw [hζu, hι_ζ]; exact norm_exp_two_pi_I_div (2 ^ b * M')
  have h0ℂ : (0 : ℕ) = 0 → ιK (algebraMap O (FractionRing O) (ζu : O)) ≠ 1 := fun _ ↦ by
    rw [hζu, hι_ζ]; exact exp_two_pi_I_div_ne_one (by rw [← hN_eq]; exact hN4)
  have hdenom : ∀ z : UpperHalfPlane,
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ)) (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ))) ↑z / (N : ℂ) =
        ((0 : ℕ) : ℂ) * (z : ℂ) / ((1 : ℕ) : ℂ) + (1 : ℂ) / (N : ℂ) := fun z ↦ by
    simp [UpperHalfPlane.denom]
  have hι_ζ' : ιK (algebraMap O (FractionRing O) (ζu : O)) =
      Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [hζu, hι_ζ, hN_eq]
  have hcusp_eq :
      (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma N))
        ↑(yOneToFunctionFieldX1 ιK hN4
          (xOneFieldCast hN_eq.symm (lOfEquiv O hb (by omega : 4 ≤ M') x))) =
      (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumGamma N 1))
        ↑(yOneToFunctionFieldX1 ιK hN4
          (xOneFieldCast hN_eq.symm (lOfEquiv O hb (by omega : 4 ≤ M') x))) := by
    rw [TauCeti.laurentQExpansion_cuspDatumInftyGamma,
      Subgroup.CompactifiedQuotient.laurentQExpansion_apply]
    simp [cuspDatumGamma]
  rw [hcusp_eq]
  obtain ⟨W, hW_ell, P, hWP, hW_eq, hP_eq, h_ext⟩ :=
    inf_qL_comp_cast O hb hM'5 hM' hϖ hζ h0 hN_eq hN4
  have hres := cusp_frac_of_yOneHom ιK hN4 one_pos (NeZero.ne N) one_pos rfl (mul_one N)
    ζu h0 hω h0ℂ (Or.inl rfl) 1 hdenom hι_ζ' (k0ToFracPowO O)
    (fun r ↦ k0ToFracPowO_algebraMap O r) hW_eq hP_eq hWP (cuspDatumGamma N 1) rfl
    (fun z ↦ by simp [cuspDatumGamma])
    ((inf.q_L.comp (lOfEquiv O hb (by omega)).symm.toRingHom).comp
      (xOneFieldCast hN_eq).toRingHom) h_ext
    (xOneFieldCast hN_eq.symm (lOfEquiv O hb (by omega : 4 ≤ M') x))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    xOneFieldCast_symm_cancel, RingEquiv.symm_apply_apply] at hres
  exact hres

theorem cuspGam_laurentQExpansion_eq
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (ιK : FractionRing O →+* ℂ)
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M'))
    (hι_ζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / ↑(2 ^ b * M')))
    {N : ℕ} [NeZero N] (hN_eq : N = 2 ^ b * M')
    (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing (FractionRing O) N)]
    (x : LOf O hb (by omega : 4 ≤ M')) :
    let h0 : IsUnit (1 - PowerSeries.X ^ 1 * PowerSeries.C ζ) := by
      simpa only [pow_one] using PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    let gam := gamCuspEval O hb hM'5 hM' hϖ hζ h0
    expandLaurent (2 ^ b) (pow_ne_zero b two_ne_zero) (powOToLaurentℂ ιK (gam.q_L x)) =
      (Subgroup.CompactifiedQuotient.laurentQExpansion
          (cuspDatumGamma N (gammaLowerTwoPow b)))
        ↑(yOneToFunctionFieldX1 ιK hN4
          (xOneFieldCast hN_eq.symm (lOfEquiv O hb (by omega : 4 ≤ M') x))) := by
  intro h0 gam
  have _ : CharZero (FractionRing O) := RingHom.charZero ιK
  let ζu : Oˣ := (hζ.isUnit (Nat.mul_pos (pow_pos two_pos b) (NeZero.pos M')).ne').unit
  have hζu : (ζu : O) = ζ := rfl
  have hω : ‖ιK (algebraMap O (FractionRing O) (ζu : O))‖ = 1 := by
    rw [hζu, hι_ζ]; exact norm_exp_two_pi_I_div (2 ^ b * M')
  have h0ℂ : (1 : ℕ) = 0 → ιK (algebraMap O (FractionRing O) (ζu : O)) ≠ 1 := fun h ↦ by omega
  have hdenom : ∀ z : UpperHalfPlane,
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ)) (gammaLowerTwoPow b))) ↑z / (N : ℂ) =
        ((1 : ℕ) : ℂ) * (z : ℂ) / (M' : ℂ) + (1 : ℂ) / (N : ℂ) := fun z ↦ by
    have hN' : (N : ℂ) = (2 : ℂ) ^ b * (M' : ℂ) := by exact_mod_cast hN_eq
    simp [UpperHalfPlane.denom, gammaLowerTwoPow, Matrix.SpecialLinearGroup.map, hN']
    field_simp
  have hι_ζ' : ιK (algebraMap O (FractionRing O) (ζu : O)) =
      Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [hζu, hι_ζ, hN_eq]
  obtain ⟨W, hW_ell, P, hWP, hW_eq, hP_eq, h_ext⟩ :=
    gam_qL_comp_cast O hb hM'5 hM' hϖ hζ h0 hN_eq hN4
  have hres := cusp_frac_of_yOneHom ιK hN4 (by omega) (pow_ne_zero b two_ne_zero)
    (by omega) rfl hN_eq.symm ζu h0 hω h0ℂ (Or.inr ⟨rfl, by omega⟩) (gammaLowerTwoPow b)
    hdenom hι_ζ' (k0ToFracPowO O) (fun r ↦ k0ToFracPowO_algebraMap O r) hW_eq hP_eq hWP
    (cuspDatumGamma N (gammaLowerTwoPow b)) rfl
    (fun z ↦ by simp [cuspDatumGamma])
    ((gam.q_L.comp (lOfEquiv O hb (by omega)).symm.toRingHom).comp
      (xOneFieldCast hN_eq).toRingHom) h_ext
    (xOneFieldCast hN_eq.symm (lOfEquiv O hb (by omega : 4 ≤ M') x))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    xOneFieldCast_symm_cancel, RingEquiv.symm_apply_apply] at hres
  exact hres

end Lib.HilbertModularForms.Geometry.Classical.X1
