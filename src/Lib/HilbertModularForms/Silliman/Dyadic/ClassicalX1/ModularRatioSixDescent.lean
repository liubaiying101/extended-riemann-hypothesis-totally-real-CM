module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspInfGamQExp
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSix
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Descent of `modularRatioSix` from `ℂ(X₁(N))` to `LOf` and `integralClosure A₀ LOf`

Establishes:
- `yOneFieldEmb`: embedding `LOf O hb hM'4 →+* FunctionFieldX1 N` mapping `jUniv` to `JMeromorphic N`
  and hitting `frickeMeromorphicFunction ![0, 1]`.
- `exists_descent_of_laurentQExpansion_range`: `q`-expansion descent to `LOf`.
- `exists_clear_denom_integral_of_map`: DVR denominator-cleared integral closure descent to
  `integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Filter
  Matrix.SpecialLinearGroup ModularForm OnePoint PowerSeries Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped MatrixGroups TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FieldEmbedding

/-- Embedding `LOf O hb hM'4 →+* FunctionFieldX1 N` induced by `ιK : FractionRing O →+* ℂ`. -/
def yOneFieldEmb (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)] :
    LOf O hb hM'4 →+* FunctionFieldX1 N :=
  (yOneToFunctionFieldX1 ιK hN4).comp
    ((xOneFieldCast hN_eq.symm).toRingHom.comp (lOfEquiv O hb hM'4).toRingHom)

lemma yOneFieldEmb_injective (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)] :
    Function.Injective (yOneFieldEmb O ιK hb hM'4 hN_eq hN4) :=
  RingHom.injective _

/-- Base field homomorphism `FractionRing O →+* LOf O hb hM'4`. -/
def lOfBaseHom (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') :
    FractionRing O →+* LOf O hb hM'4 :=
  letI := dyadicMul_neZero b M'
  have hN4 : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
    isIntegral_yOne_fracBase O hN4
  (lOfEquiv O hb hM'4).symm.toRingHom.comp
    ((algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M'))
      (xOneField (FractionRing O) (2 ^ b * M'))).comp
      (baseToYOneRingHom (FractionRing O) (2 ^ b * M')))

lemma yOneFieldEmb_lOfBaseHom (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)] (r : FractionRing O) :
    yOneFieldEmb O ιK hb hM'4 hN_eq hN4 (lOfBaseHom O hb hM'4 r) =
      algebraMap ℂ (FunctionFieldX1 N) (ιK r) := by
  dsimp only [yOneFieldEmb, lOfBaseHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [RingEquiv.apply_symm_apply]
  have hcast : ∀ s : FractionRing O,
      xOneFieldCast hN_eq.symm
          (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M'))
            (xOneField (FractionRing O) (2 ^ b * M'))
            (baseToYOneRingHom (FractionRing O) (2 ^ b * M') s)) =
        algebraMap (yOneBaseRing (FractionRing O) N) (xOneField (FractionRing O) N)
          (baseToYOneRingHom (FractionRing O) N s) := by
    intro s; subst hN_eq; rfl
  rw [hcast r, yOneToFunctionFieldX1_baseToYOne]

lemma j_mem_fx1 (N : ℕ) [NeZero N] :
    JMeromorphic N ∈ FunctionFieldX1 N :=
  fun ⟨_, ⟨γ, _, rfl⟩⟩ ↦ unop_modularFunctionAction_compactifiedQuotientComap γ _

lemma fricke_zero_one_mem_fx1 (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N) ∈ FunctionFieldX1 N := by
  rw [← adjoin_j_fricke_zero_one_eq_functionFieldX1 N hN]
  exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)

private lemma tateΔ_mul_tateΔInvH (N : ℕ) [NeZero N] (hN : 4 ≤ N) :
    (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ * tateΔInvH N hN = 1 := by
  apply eq_of_holoY1Eval_eq N; intro z
  rw [map_mul, map_one]
  have hz1 : (holoY1Eval N z).toRingHom
        (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).Δ =
      (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ := by
    rw [← WeierstrassCurve.map_Δ
        (W := WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN))
        (holoY1Eval N z).toRingHom, WeierstrassCurve.map_tateNormalForm]
    congr 2
    · exact holoEval_tateA hN z
    · exact holoEval_tateB hN z
  have hz2 : holoY1Eval N z (tateΔInvH N hN) =
      (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ⁻¹ := holoEval_tateΔInv hN z
  have hnz : (WeierstrassCurve.tateNormalForm (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2).Δ ≠ 0 := by
    rw [← hz1]
    exact ((isUnit_tateNormalForm_Δ_holo N hN).map (holoY1Eval N z).toRingHom).ne_zero
  change (holoY1Eval N z).toRingHom _ * holoY1Eval N z (tateΔInvH N hN) = 1
  rw [hz1, hz2, mul_inv_cancel₀ hnz]

private lemma tate_curve_isUnit_Δ :
    IsUnit WeierstrassCurve.UniversalTate.curve.Δ := by
  rw [show WeierstrassCurve.UniversalTate.curve =
      WeierstrassCurve.UniversalTate.polyCurve.map
        (algebraMap (MvPolynomial (Fin 2) ℤ) WeierstrassCurve.UniversalTate.Ring) from rfl,
    WeierstrassCurve.map_Δ (W := WeierstrassCurve.UniversalTate.polyCurve)]
  exact IsLocalization.Away.algebraMap_isUnit _

private lemma yOneTateHom_j (K₀ : Type) [Field K₀] [CharZero K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    yOneTateHom K₀ hN4 WeierstrassCurve.UniversalTate.curve.j = jUniv K₀ N := by
  obtain ⟨gK, hgK, h0K, _⟩ := yOneBase_pullback_universalTate (Spec (.of K₀)) hN4
  let fK := (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫
    Limits.prod.snd ≫ UniversalTate.yOneι N
  have hj : fK.appTop.hom UniversalTate.curveGeom.{0}.j = jUniv K₀ N :=
    EllipticCurveGeom.appTop_j_of_isPullback hgK h0K
  have hULj : WeierstrassCurve.UniversalTate.curveULift.{0}.j =
      ULift.up WeierstrassCurve.UniversalTate.curve.j := by
    have hΔeq : (WeierstrassCurve.UniversalTate.curveULift.{0}.Δ' :
        ULift.{0} WeierstrassCurve.UniversalTate.Ring) =
        ⟨(WeierstrassCurve.UniversalTate.curve.Δ' :
          WeierstrassCurve.UniversalTate.Ring)⟩ := by
      simp only [WeierstrassCurve.coe_Δ']
      rw [WeierstrassCurve.UniversalTate.curveULift_eq, WeierstrassCurve.map_Δ]; rfl
    have hc4eq : WeierstrassCurve.UniversalTate.curveULift.{0}.c₄ =
        ⟨WeierstrassCurve.UniversalTate.curve.c₄⟩ := by
      rw [WeierstrassCurve.UniversalTate.curveULift_eq, WeierstrassCurve.map_c₄]; rfl
    have hcurve : (WeierstrassCurve.UniversalTate.curve.Δ' : WeierstrassCurve.UniversalTate.Ring) *
        WeierstrassCurve.UniversalTate.curve.j = WeierstrassCurve.UniversalTate.curve.c₄ ^ 3 := by
      rw [WeierstrassCurve.j, ← mul_assoc, Units.mul_inv, one_mul]
    have hmul : (WeierstrassCurve.UniversalTate.curveULift.{0}.Δ' :
          ULift.{0} WeierstrassCurve.UniversalTate.Ring) *
        WeierstrassCurve.UniversalTate.curveULift.{0}.j =
        (WeierstrassCurve.UniversalTate.curveULift.{0}.Δ' :
          ULift.{0} WeierstrassCurve.UniversalTate.Ring) *
        ⟨WeierstrassCurve.UniversalTate.curve.j⟩ := by
      rw [WeierstrassCurve.j, ← mul_assoc, Units.mul_inv, one_mul, hc4eq, hΔeq]
      exact congrArg ULift.up hcurve.symm
    exact WeierstrassCurve.UniversalTate.curveULift.{0}.Δ'.isUnit.mul_left_cancel hmul
  have hjg : UniversalTate.curveGeom.{0}.j =
      (Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv
        (ULift.up WeierstrassCurve.UniversalTate.curve.j) := by
    rw [WeierstrassCurve.j_toEllipticCurveGeom, hULj]
  have hspec : tateULiftIso.hom =
      Spec.map (CommRingCat.ofHom tateRingEquivULift.symm.toRingHom) := rfl
  have hinner (x : WeierstrassCurve.UniversalTate.Ring) :
      CommRingCat.Hom.hom tateULiftIso.hom.appTop
        ((Scheme.ΓSpecIso (.of TateRing)).inv (tateRingEquiv x)) =
        (Scheme.ΓSpecIso (.of (ULift.{0} WeierstrassCurve.UniversalTate.Ring))).inv ⟨x⟩ := by
    rw [hspec, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    rfl
  rw [← hj, hjg]
  dsimp only [yOneTateHom, fK, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [← Category.assoc (Limits.prod.snd), Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  erw [hinner]
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]

private lemma yOneTateHom_tate_eq {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] :
    (WeierstrassCurve.UniversalTate.curve.map
      ((yOneRingToFunctionFieldX1 ιK hN4).comp (yOneTateHom K₀ hN4))) =
    (WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).map
      (holoY1Subalgebra N).val.toRingHom := by
  have hA : yOneRingToFunctionFieldX1 ιK hN4
      (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))) =
      (tateAH N hN4 : FunctionFieldX1 N) := by
    simpa only [yOneToFunctionFieldX1_algebraMap] using yOneToFunctionFieldX1_tateA ιK hN4
  have hB : yOneRingToFunctionFieldX1 ιK hN4
      (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))) =
      (tateBH N hN4 : FunctionFieldX1 N) := by
    simpa only [yOneToFunctionFieldX1_algebraMap] using yOneToFunctionFieldX1_tateB ιK hN4
  have hhom : (yOneRingToFunctionFieldX1 ιK hN4).comp (yOneTateHom K₀ hN4) =
      (holoY1Subalgebra N).val.toRingHom.comp
        (WeierstrassCurve.UniversalTate.lift (isUnit_tateNormalForm_Δ_holo N hN4)) := by
    refine WeierstrassCurve.UniversalTate.Ring.ringHom_ext ?_ ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        WeierstrassCurve.UniversalTate.lift_algebraMap_X_zero]
      exact hA.trans rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        WeierstrassCurve.UniversalTate.lift_algebraMap_X_one]
      exact hB.trans rfl
  rw [hhom, ← WeierstrassCurve.map_map, WeierstrassCurve.UniversalTate.map_lift]

lemma yOneRingToFunctionFieldX1_jUniv {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] :
    yOneRingToFunctionFieldX1 ιK hN4 (jUniv K₀ N) = ⟨JMeromorphic N, j_mem_fx1 N⟩ := by
  rw [← yOneTateHom_j K₀ hN4]
  have hcurve_j : WeierstrassCurve.UniversalTate.curve.j *
      WeierstrassCurve.UniversalTate.curve.Δ =
      WeierstrassCurve.UniversalTate.curve.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, mul_right_comm]
    change ((WeierstrassCurve.UniversalTate.curve.Δ'⁻¹ : WeierstrassCurve.UniversalTate.Ringˣ) : _) *
        (WeierstrassCurve.UniversalTate.curve.Δ' : WeierstrassCurve.UniversalTate.Ring) *
        WeierstrassCurve.UniversalTate.curve.c₄ ^ 3 = _
    rw [Units.inv_mul, one_mul]
  have hmap := congrArg (fun x ↦ yOneRingToFunctionFieldX1 ιK hN4 (yOneTateHom K₀ hN4 x)) hcurve_j
  rw [map_mul, map_mul, map_pow, map_pow] at hmap
  have hΔ_img : yOneRingToFunctionFieldX1 ιK hN4
      (yOneTateHom K₀ hN4 WeierstrassCurve.UniversalTate.curve.Δ) =
      ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).Δ : FunctionFieldX1 N) := by
    change ((yOneRingToFunctionFieldX1 ιK hN4).comp (yOneTateHom K₀ hN4))
      WeierstrassCurve.UniversalTate.curve.Δ = _
    rw [← WeierstrassCurve.map_Δ, yOneTateHom_tate_eq, WeierstrassCurve.map_Δ]; rfl
  have hc4_img : yOneRingToFunctionFieldX1 ιK hN4
      (yOneTateHom K₀ hN4 WeierstrassCurve.UniversalTate.curve.c₄) =
      ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).c₄ : FunctionFieldX1 N) := by
    change ((yOneRingToFunctionFieldX1 ιK hN4).comp (yOneTateHom K₀ hN4))
      WeierstrassCurve.UniversalTate.curve.c₄ = _
    rw [← WeierstrassCurve.map_c₄, yOneTateHom_tate_eq, WeierstrassCurve.map_c₄]; rfl
  rw [hΔ_img, hc4_img] at hmap
  have hmul_inv := congrArg (· * (tateΔInvH N hN4 : FunctionFieldX1 N)) hmap
  have h1 : ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).Δ : FunctionFieldX1 N) *
      (tateΔInvH N hN4 : FunctionFieldX1 N) = 1 :=
    congrArg Subtype.val (tateΔ_mul_tateΔInvH N hN4)
  rw [mul_assoc, h1, mul_one] at hmul_inv
  rw [hmul_inv]
  refine Subtype.ext ?_
  change _ = Subgroup.compactifiedQuotientComap
    (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    ModularGroup.jMeromorphicFunction
  rw [jMeromorphicFunction_eq_poly hN4]
  let φH : holoY1Subalgebra N →+*
      MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (FunctionFieldX1 N).val.toRingHom.comp (holoY1Subalgebra N).val.toRingHom
  change φH ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).c₄ ^ 3 *
    tateΔInvH N hN4) = _
  rw [map_mul, map_pow, ← WeierstrassCurve.map_c₄, WeierstrassCurve.map_tateNormalForm]
  rfl

lemma exists_fricke_preimage (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)] :
    ∃ f₀₁_L : LOf O hb hM'4,
      yOneFieldEmb O ιK hb hM'4 hN_eq hN4 f₀₁_L =
        ⟨frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N),
          fricke_zero_one_mem_fx1 N (by omega)⟩ := by
  let K₀ := FractionRing O
  obtain ⟨u, hu⟩ := tate_curve_isUnit_Δ
  let W_K := WeierstrassCurve.UniversalTate.curve.map (yOneTateHom K₀ hN4)
  let c_K : yOneBaseRing K₀ N :=
    baseToYOneRingHom K₀ N (-(12 * (N : K₀) ^ 2)⁻¹) * W_K.b₂ * W_K.c₄ * W_K.c₆ *
      yOneTateHom K₀ hN4 ((u⁻¹ : WeierstrassCurve.UniversalTate.Ringˣ) : _)
  refine ⟨(lOfEquiv O hb hM'4).symm ((xOneFieldCast hN_eq) (algebraMap _ _ c_K)), ?_⟩
  have hcast : ∀ y : xOneField K₀ N,
      (xOneFieldCast hN_eq.symm) (lOfEquiv O hb hM'4
        ((lOfEquiv O hb hM'4).symm (xOneFieldCast hN_eq y))) = y := fun y ↦ by
    rw [RingEquiv.apply_symm_apply]; subst hN_eq; rfl
  dsimp only [yOneFieldEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [hcast, yOneToFunctionFieldX1_algebraMap]
  have hΔ_img : yOneRingToFunctionFieldX1 ιK hN4
      (yOneTateHom K₀ hN4 WeierstrassCurve.UniversalTate.curve.Δ) =
      ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).Δ : FunctionFieldX1 N) := by
    change ((yOneRingToFunctionFieldX1 ιK hN4).comp (yOneTateHom K₀ hN4))
      WeierstrassCurve.UniversalTate.curve.Δ = _
    rw [← WeierstrassCurve.map_Δ, yOneTateHom_tate_eq, WeierstrassCurve.map_Δ]; rfl
  have hu_inv : yOneRingToFunctionFieldX1 ιK hN4
      (yOneTateHom K₀ hN4 ((u⁻¹ : WeierstrassCurve.UniversalTate.Ringˣ) : _)) =
      (tateΔInvH N hN4 : FunctionFieldX1 N) := by
    have hm : (u : WeierstrassCurve.UniversalTate.Ring) * (u⁻¹ : _) = 1 := Units.mul_inv u
    have hm' := congrArg (fun x ↦ yOneRingToFunctionFieldX1 ιK hN4 (yOneTateHom K₀ hN4 x)) hm
    rw [map_mul, map_mul, map_one, map_one, hu, hΔ_img] at hm'
    have h1 : ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).Δ : FunctionFieldX1 N) *
        (tateΔInvH N hN4 : FunctionFieldX1 N) = 1 :=
      congrArg Subtype.val (tateΔ_mul_tateΔInvH N hN4)
    have hnz : ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).Δ :
        FunctionFieldX1 N) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hnz (hm'.trans h1.symm)
  have hb2 : yOneRingToFunctionFieldX1 ιK hN4 W_K.b₂ =
      ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).b₂ : FunctionFieldX1 N) := by
    change (yOneRingToFunctionFieldX1 ιK hN4)
      ((WeierstrassCurve.UniversalTate.curve.map (yOneTateHom K₀ hN4)).b₂) = _
    rw [← WeierstrassCurve.map_b₂, WeierstrassCurve.map_map, yOneTateHom_tate_eq,
      WeierstrassCurve.map_b₂]; rfl
  have hc4 : yOneRingToFunctionFieldX1 ιK hN4 W_K.c₄ =
      ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).c₄ : FunctionFieldX1 N) := by
    change (yOneRingToFunctionFieldX1 ιK hN4)
      ((WeierstrassCurve.UniversalTate.curve.map (yOneTateHom K₀ hN4)).c₄) = _
    rw [← WeierstrassCurve.map_c₄, WeierstrassCurve.map_map, yOneTateHom_tate_eq,
      WeierstrassCurve.map_c₄]; rfl
  have hc6 : yOneRingToFunctionFieldX1 ιK hN4 W_K.c₆ =
      ((WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).c₆ : FunctionFieldX1 N) := by
    change (yOneRingToFunctionFieldX1 ιK hN4)
      ((WeierstrassCurve.UniversalTate.curve.map (yOneTateHom K₀ hN4)).c₆) = _
    rw [← WeierstrassCurve.map_c₆, WeierstrassCurve.map_map, yOneTateHom_tate_eq,
      WeierstrassCurve.map_c₆]; rfl
  have hc_base : yOneRingToFunctionFieldX1 ιK hN4
      (baseToYOneRingHom K₀ N (-(12 * (N : K₀) ^ 2)⁻¹)) =
      algebraMap ℂ (FunctionFieldX1 N) (-(12 * (N : ℂ) ^ 2)⁻¹) := by
    rw [← yOneToFunctionFieldX1_algebraMap (ιK := ιK) (hN4 := hN4), yOneToFunctionFieldX1_baseToYOne]
    simp [map_neg, map_inv₀, map_mul, map_pow, map_ofNat, map_natCast]
  dsimp only [c_K]
  simp only [map_mul, hu_inv, hb2, hc4, hc6, hc_base]
  refine Subtype.ext ?_
  dsimp only
  rw [frickeMeromorphicFunction_zero_one_eq_poly hN4]
  dsimp only
  let φH : holoY1Subalgebra N →+*
      MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (FunctionFieldX1 N).val.toRingHom.comp (holoY1Subalgebra N).val.toRingHom
  change φH (algebraMap ℂ (holoY1Subalgebra N) (-(12 * (N : ℂ) ^ 2)⁻¹) *
    (WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).b₂ *
    (WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).c₄ *
    (WeierstrassCurve.tateNormalForm (tateAH N hN4) (tateBH N hN4)).c₆ *
    tateΔInvH N hN4) = _
  rw [map_mul, map_mul, map_mul, map_mul, ← WeierstrassCurve.map_b₂, ← WeierstrassCurve.map_c₄,
    ← WeierstrassCurve.map_c₆, WeierstrassCurve.map_tateNormalForm]
  rfl

lemma a₀ToLOf_jUniv (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4 : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4
    a₀ToLOf O hb hM'4 hM'
      ⟨((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M'),
        isIntegral_algebraMap (R := Algebra.adjoin O
          {((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M')})
          (x := ⟨_, Algebra.subset_adjoin rfl⟩)⟩ =
      ((lOfEquiv O hb hM'4).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
        (jUniv (FractionRing O) (2 ^ b * M'))) - 1728)⁻¹ := by
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4 : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
    isIntegral_yOne_fracBase O hN4
  let uInv : A₀Of O hM'4 hM' :=
    ⟨((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M'),
      isIntegral_algebraMap (R := Algebra.adjoin O
        {((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M')})
        (x := ⟨_, Algebra.subset_adjoin rfl⟩)⟩
  have hu : (algebraMap (A₀Of O hM'4 hM') (xOneField O M') uInv) *
      algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' - 1728) = 1 := by
    change (((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M')) *
      (xOneGenCoord O hM'4 hM' : xOneField O M') = 1
    exact Units.inv_mul _
  have huL := congrArg (fun x ↦ (lOfEquiv O hb hM'4).symm
    (fracForgetDyadicRingHom O hb hM'4 ((baseChangeFracIso O hM'4 hM') x))) hu
  rw [map_mul, map_mul, map_mul, map_one, map_one, map_one] at huL
  have hj_img : (lOfEquiv O hb hM'4).symm (fracForgetDyadicRingHom O hb hM'4
      ((baseChangeFracIso O hM'4 hM')
        (algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' - 1728)))) =
      (lOfEquiv O hb hM'4).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
        (jUniv (FractionRing O) (2 ^ b * M'))) - 1728 := by
    rw [baseChangeFracIso_algebraMap, fracForgetDyadicRingHom_algebraMap,
      map_sub, map_ofNat, baseChangeYOneRingHom_jUniv,
      map_sub, map_ofNat, yOneForgetDyadicRingHom_jUniv,
      map_sub, map_ofNat, map_sub, map_ofNat]
  rw [hj_img] at huL
  exact eq_inv_of_mul_eq_one_left huL

end FieldEmbedding

end Lib.HilbertModularForms.Geometry.Classical.X1
