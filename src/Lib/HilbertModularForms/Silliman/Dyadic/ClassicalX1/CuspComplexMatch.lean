module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateCuspHom
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneBaseExt
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneRingExt
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

def yOneRingToFunctionFieldX1 {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    yOneBaseRing K₀ N →+* ↥(FunctionFieldX1 N) :=
  let _ : Algebra ℂ ↑Γ(yOneComplexProd N, ⊤) :=
    ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  ((holoY1Subalgebra N).val.toRingHom.comp (evY1Complex N hN4).toRingHom).comp
    ((CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop).comp
      (baseChangeYOneRingHom ιK hN4))

lemma yOneRingToFunctionFieldX1_injective {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    Function.Injective (yOneRingToFunctionFieldX1 ιK hN4) := by
  have hinj_eℂ :
      Function.Injective (CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop) := by
    intro a b hab
    have h' := congrArg (CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv.appTop) hab
    simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop] at h'
    simpa using h'
  let _ : Algebra ℂ ↑Γ(yOneComplexProd N, ⊤) :=
    ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  exact (Subtype.val_injective.comp (evY1Complex_injective N hN4)).comp
    (hinj_eℂ.comp (baseChangeYOneRingHom_injective ιK hN4))

def yOneToFunctionFieldX1 {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] :
    xOneField K₀ N →+* ↥(FunctionFieldX1 N) :=
  IsFractionRing.lift (A := yOneBaseRing K₀ N) (K := xOneField K₀ N)
    (yOneRingToFunctionFieldX1_injective ιK hN4)

lemma yOneToFunctionFieldX1_injective {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] :
    Function.Injective (yOneToFunctionFieldX1 ιK hN4) :=
  let _ : Field (xOneField K₀ N) := inferInstanceAs (Field (FractionRing (yOneBaseRing K₀ N)))
  (yOneToFunctionFieldX1 ιK hN4).injective

@[simp]
lemma yOneToFunctionFieldX1_algebraMap {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] (x : yOneBaseRing K₀ N) :
    yOneToFunctionFieldX1 ιK hN4 (algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N) x) =
      yOneRingToFunctionFieldX1 ιK hN4 x :=
  IsFractionRing.lift_algebraMap (A := yOneBaseRing K₀ N) (K := xOneField K₀ N)
    (yOneRingToFunctionFieldX1_injective ιK hN4) x

lemma yOneToFunctionFieldX1_baseToYOne {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] (r : K₀) :
    yOneToFunctionFieldX1 ιK hN4
        (algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N) (baseToYOneRingHom K₀ N r)) =
      algebraMap ℂ ↥(FunctionFieldX1 N) (ιK r) := by
  rw [yOneToFunctionFieldX1_algebraMap]
  have hstrK : (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom ≫
      (EllObj.yOne (Spec (.of K₀)) N).structureMap =
      (Limits.prod.fst : Spec (.of K₀) ⨯ UniversalTate.yOne N ⟶ Spec (.of K₀)) :=
    ((yOneObjIsoProd (Spec (.of K₀)) hN4).hom).base_structureMap
  have hc : (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom ≫
      (yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv ≫
        Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 (UniversalTate.yOne N)) ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom ≫
        (EllObj.yOne (Spec (.of K₀)) N).structureMap =
      (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)) ≫
        Spec.map (CommRingCat.ofHom ιK) := by
    rw [hstrK]
    simp
  have hc_app :
      (EllObj.yOne (Spec (.of K₀)) N).structureMap.appTop ≫
        ((yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv ≫
          Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 (UniversalTate.yOne N)) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop =
      (Spec.map (CommRingCat.ofHom ιK)).appTop ≫
        (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop hc
  have hnat_ap := congrArg (fun m ↦ CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ιK))
  have happ : CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop
      (baseChangeYOneRingHom ιK hN4 (baseToYOneRingHom K₀ N r)) =
      CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop) (ιK r) := by
    change CommRingCat.Hom.hom ((EllObj.yOne (Spec (.of K₀)) N).structureMap.appTop ≫
        ((yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv ≫
          Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 (UniversalTate.yOne N)) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop) ((Scheme.ΓSpecIso (.of K₀)).inv r) = _
    rw [hc_app]
    change CommRingCat.Hom.hom (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop
        (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of K₀)).inv ≫
          (Spec.map (CommRingCat.ofHom ιK)).appTop) r) = _
    rw [← hnat_ap]
    rfl
  dsimp only [yOneRingToFunctionFieldX1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [happ]
  let _ : Algebra ℂ ↑Γ(yOneComplexProd N, ⊤) :=
    ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  have halg : CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ)).appTop) (ιK r) =
      algebraMap ℂ ↑Γ(yOneComplexProd N, ⊤) (ιK r) := rfl
  rw [halg, AlgHom.commutes, AlgHom.commutes]

lemma yOneRingToFunctionFieldX1_tate {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) (Q : WeierstrassCurve.UniversalTate.Ring) :
    yOneRingToFunctionFieldX1 ιK hN4 (yOneTateHom K₀ hN4 Q) =
      (holoY1Subalgebra N).val (tateToHoloAlgHom N hN4 ((1 : ℂ) ⊗ₜ[ℤ] tateRingEquiv Q)) := by
  have hcomp_mor :
      (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom ≫
        ((yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv ≫
          Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 (UniversalTate.yOne N)) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom) ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫
        Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom =
      (Limits.prod.snd : yOneComplexProd N ⟶ UniversalTate.yOne N) ≫
        UniversalTate.yOneι N ≫ tateULiftIso.hom := by
    simp [Category.assoc]
  have hcomp :
      (Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop ≫
        ((yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv ≫
          Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 (UniversalTate.yOne N)) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop =
      ((Limits.prod.snd : yOneComplexProd N ⟶ UniversalTate.yOne N) ≫
        UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop hcomp_mor
  let incR := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ) (B := TateRing)).toRingHom
  have h_snd_tate : yOneToTateComplex N ≫ Spec.map incR =
      (Limits.prod.snd : yOneComplexProd N ⟶ UniversalTate.yOne N) ≫
        UniversalTate.yOneι N ≫ tateULiftIso.hom := by
    dsimp [yOneToTateComplex]; rw [Category.assoc]
    have hp2 : (prodSpecIso ℂ TateRing).hom ≫ Spec.map incR = Limits.prod.snd := by
      dsimp [prodSpecIso]; rw [Category.assoc]
      have hpb_snd : (pullbackSpecIso ℤ ℂ TateRing).hom ≫ Spec.map incR = Limits.pullback.snd _ _ := by
        rw [← Iso.eq_inv_comp]; dsimp [pullbackSpecIso]; rw [Limits.limit.isoLimitCone_inv_π]; rfl
      rw [hpb_snd]; simp
    rw [hp2]; simp
  have hy1 : CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop
      (baseChangeYOneRingHom ιK hN4 (yOneTateHom K₀ hN4 Q)) =
      tateToY1ComplexAlgHom N ((1 : ℂ) ⊗ₜ[ℤ] tateRingEquiv Q) := by
    change CommRingCat.Hom.hom ((Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop ≫
        ((yOneBaseIsoProd (Spec (.of ℂ)) hN4).inv ≫
          Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 (UniversalTate.yOne N)) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of ℂ)) hN4).hom.appTop)
        ((Scheme.ΓSpecIso (.of TateRing)).inv (tateRingEquiv Q)) =
      CommRingCat.Hom.hom (incR ≫ (Scheme.ΓSpecIso (.of (ℂ ⊗[ℤ] TateRing))).inv ≫
        (yOneToTateComplex N).appTop) (tateRingEquiv Q)
    rw [hcomp, Scheme.ΓSpecIso_inv_naturality_assoc incR, ← Scheme.Hom.comp_appTop, h_snd_tate]
    rfl
  dsimp only [yOneRingToFunctionFieldX1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [hy1, evY1Complex_comp]

lemma yOneToFunctionFieldX1_tateA {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] :
    yOneToFunctionFieldX1 ιK hN4 (algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N)
        (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0)))) =
      (tateAH N hN4).val := by
  rw [yOneToFunctionFieldX1_algebraMap, yOneRingToFunctionFieldX1_tate]
  change Subtype.val ((tateToHoloAlgHom N hN4) _) = Subtype.val (tateAH N hN4)
  refine congrArg Subtype.val ?_
  dsimp only [tateToHoloAlgHom]
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, RingHom.toIntAlgHom_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    tateRingEquiv.symm_apply_apply]
  exact WeierstrassCurve.UniversalTate.lift_algebraMap_X_zero (isUnit_tateNormalForm_Δ_holo N hN4)

lemma yOneToFunctionFieldX1_tateB {K₀ : Type} [Field K₀] [CharZero K₀] (ιK : K₀ →+* ℂ)
    {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) [IsDomain (yOneBaseRing K₀ N)] :
    yOneToFunctionFieldX1 ιK hN4 (algebraMap (yOneBaseRing K₀ N) (xOneField K₀ N)
        (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1)))) =
      (tateBH N hN4).val := by
  rw [yOneToFunctionFieldX1_algebraMap, yOneRingToFunctionFieldX1_tate]
  change Subtype.val ((tateToHoloAlgHom N hN4) _) = Subtype.val (tateBH N hN4)
  refine congrArg Subtype.val ?_
  dsimp only [tateToHoloAlgHom]
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, RingHom.toIntAlgHom_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    tateRingEquiv.symm_apply_apply]
  exact WeierstrassCurve.UniversalTate.lift_algebraMap_X_one (isUnit_tateNormalForm_Δ_holo N hN4)

private lemma yOneHomOfExactOrder_tate_gen {K₀ F : Type} [Field K₀] [Field F] [DecidableEq F]
    (φK : K₀ →+* F) {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (hWP : ({ curve := W, point := P } : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F N)
    (Q : WeierstrassCurve.UniversalTate.Ring) :
    ∃ (h : IsUnit (WeierstrassCurve.tateNormalForm
        ({ curve := W, point := P } : PointedWeierstrassCurve F).tateNormalFormCoeffs.1
        ({ curve := W, point := P } : PointedWeierstrassCurve F).tateNormalFormCoeffs.2).Δ),
      (yOneHomOfExactOrder φK hN4 W P hWP).val (yOneTateHom K₀ hN4 Q) =
        WeierstrassCurve.UniversalTate.lift h Q := by
  have hmem : ({ curve := W, point := P } : PointedWeierstrassCurve F).tateNormalFormCoeffs ∈
      PointedWeierstrassCurve.tateNormalFormExactOrder F N :=
    PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN4 hWP
  refine ⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder hmem, ?_⟩
  let p : PointedWeierstrassCurve.tateNormalFormExactOrder F N := ⟨_, hmem⟩
  have hcomp :
      (Limits.prod.lift (Spec.map (CommRingCat.ofHom φK))
        ((UniversalTate.yOnePointsEquiv F N).symm p) ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom) ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫
        Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom =
      ((UniversalTate.yOnePointsEquiv F N).symm p ≫ UniversalTate.yOneι N) ≫
        tateULiftIso.hom := by
    simp [Category.assoc]
  have hcomp_app :
      (Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop ≫
        (Limits.prod.lift (Spec.map (CommRingCat.ofHom φK))
          ((UniversalTate.yOnePointsEquiv F N).symm p) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom).appTop =
      tateULiftIso.hom.appTop ≫
        ((UniversalTate.yOnePointsEquiv F N).symm p ≫ UniversalTate.yOneι N).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      Category.assoc, hcomp, Scheme.Hom.comp_appTop]
  have hpt := UniversalTate.yOnePointsEquiv_symm_comp_yOneι p
  change CommRingCat.Hom.hom
      (((Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop ≫
        (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop ≫
        (Limits.prod.lift (Spec.map (CommRingCat.ofHom φK))
          ((UniversalTate.yOnePointsEquiv F N).symm p) ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom).appTop) ≫
        (Scheme.ΓSpecIso (.of F)).hom)
      ((Scheme.ΓSpecIso (.of TateRing)).inv (tateRingEquiv Q)) = _
  rw [hcomp_app, hpt]
  have htate_spec : tateULiftIso.hom =
      Spec.map (CommRingCat.ofHom tateRingEquivULift.symm.toRingHom) := rfl
  rw [htate_spec, ← Scheme.Hom.comp_appTop, ← Spec.map_comp, ← CommRingCat.comp_apply,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  exact WeierstrassCurve.UniversalTate.liftULift_apply _ (tateRingEquivULift.symm (tateRingEquiv Q))

lemma yOneHomOfExactOrder_tateA {K₀ F : Type} [Field K₀] [Field F] [DecidableEq F]
    (φK : K₀ →+* F) {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (hWP : ({ curve := W, point := P } : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F N) :
    (yOneHomOfExactOrder φK hN4 W P hWP).val
        (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))) =
      ({ curve := W, point := P } : PointedWeierstrassCurve F).tateNormalFormCoeffs.1 := by
  obtain ⟨h, hq⟩ := yOneHomOfExactOrder_tate_gen φK hN4 W P hWP
    (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))
  rw [hq, WeierstrassCurve.UniversalTate.lift_algebraMap_X_zero]

lemma yOneHomOfExactOrder_tateB {K₀ F : Type} [Field K₀] [Field F] [DecidableEq F]
    (φK : K₀ →+* F) {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (hWP : ({ curve := W, point := P } : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F N) :
    (yOneHomOfExactOrder φK hN4 W P hWP).val
        (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))) =
      ({ curve := W, point := P } : PointedWeierstrassCurve F).tateNormalFormCoeffs.2 := by
  obtain ⟨h, hq⟩ := yOneHomOfExactOrder_tate_gen φK hN4 W P hWP
    (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))
  rw [hq, WeierstrassCurve.UniversalTate.lift_algebraMap_X_one]

end Lib.HilbertModularForms.Geometry.Classical.X1
