module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliHelpers
import Mathlib.RingTheory.Henselian

/-!
# Moduli Criterion `hmod` at the Cusp Charts of `X₁(M')`

Proves `range_yOneBaseRing_of_variableChange` using uniqueness of the universal `Y₁(M')`
pullback (`EllipticCurveGeom.existsUnique_yOne`), and packages `cusp_hmod_of_equiv` for
`CuspTateDescent` in `XOneCuspSmooth`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

theorem range_yOneBaseRing_of_variableChange (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    {A K Ω : Type} [CommRing A] [Field K] [Field Ω] [Algebra A K] [Algebra A Ω]
    [Algebra K Ω] [IsScalarTower A K Ω] (E : WeierstrassCurve A)
    (φ₅ : yOneFiveRing O →+* K) (gY : yOneBaseRing O M' →+* Ω)
    (hcompat : gY.comp (yOneFiveToYOneRingHom O h5M hM') = (algebraMap K Ω).comp φ₅)
    (C : WeierstrassCurve.VariableChange K)
    (hCE : C • (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map φ₅ =
      E.baseChange K)
    (htors : ∀ (P : ↥(Submodule.torsionBy ℤ (E.baseChange Ω).toAffine.Point ↑M')),
      ∃ Q : (E.baseChange K).toAffine.Point,
        WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q = P) :
    ∀ y : yOneBaseRing O M', gY y ∈ Set.range (algebraMap K Ω) := by
  have hM'_ge4 : 4 ≤ M' := by
    have hpos := NeZero.pos M'
    obtain ⟨k, hk⟩ := h5M
    omega
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
  let W₀ := WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)
  let pt_Ω : Spec ↧Ω ⟶ (EllObj.yOne (Spec (.of O)) M').base :=
    Spec.map (CommRingCat.ofHom gY) ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv
  let f_KΩ : Spec ↧Ω ⟶ Spec ↧K := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let E_K := E.baseChange K
  let E_Ω := E.baseChange Ω
  have hW₀_ell : W₀.IsElliptic := isElliptic_yOneFiveCurve O
  have hW₅_ell : (W₀.map φ₅).IsElliptic := inferInstance
  have hEK_ell : E_K.IsElliptic := by dsimp only [E_K]; rw [← hCE]; infer_instance
  let C_Ω := C.map (algebraMap K Ω)
  have heq₂ : C_Ω • W₀.map ((algebraMap K Ω).comp φ₅) = E_Ω := by
    dsimp only [C_Ω, E_Ω, WeierstrassCurve.baseChange]
    rw [← WeierstrassCurve.map_map (f := φ₅) (g := algebraMap K Ω),
      WeierstrassCurve.map_variableChange, hCE]
    dsimp only [WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_map, IsScalarTower.algebraMap_eq A K Ω]
  have hEΩ_ell : E_Ω.IsElliptic := by rw [← heq₂]; infer_instance
  obtain ⟨e_pt_Ω, he_pt_Ω_str, he_pt_Ω_zero⟩ :=
    exists_omega_yOne_iso O h5M hM' E_Ω φ₅ gY hcompat C_Ω heq₂
  obtain ⟨g_U, hg_U, h0_U, hP_U⟩ := yOneBase_pullback_universalTate (Spec (.of O)) hM'_ge4
  let f_Y := (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).inv ≫ prod.snd
  let g_pb := ((EllObj.yOne (Spec (.of O)) M').curve.baseChangeIso pt_Ω).hom ≫ pullback.fst _ _
  have hg_pb : IsPullback g_pb ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap
      (EllObj.yOne (Spec (.of O)) M').curve.structureMap pt_Ω :=
    (EllObj.yOne (Spec (.of O)) M').curve.isPullback_baseChange pt_Ω
  have h0_pb : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).zero ≫ g_pb =
      pt_Ω ≫ (EllObj.yOne (Spec (.of O)) M').curve.zero := by
    dsimp only [g_pb]
    rw [← Category.assoc, (EllObj.yOne (Spec (.of O)) M').curve.zero_baseChangeIso_hom,
      Limits.pullbackSection_fst]
  have hpb_Ω_pt : IsPullback e_pt_Ω.inv E_Ω.toEllipticCurveGeom.structureMap
      ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap (𝟙 (Spec ↧Ω)) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he_pt_Ω_str.symm⟩
  have h0_Ω_pt : E_Ω.toEllipticCurveGeom.zero ≫ e_pt_Ω.inv =
      𝟙 (Spec ↧Ω) ≫ ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).zero := by
    rw [Category.id_comp, Iso.comp_inv_eq]; exact he_pt_Ω_zero.symm
  let g_Ω_Y := e_pt_Ω.inv ≫ g_pb
  have hpb_Ω_Y : IsPullback g_Ω_Y E_Ω.toEllipticCurveGeom.structureMap
      (EllObj.yOne (Spec (.of O)) M').curve.structureMap pt_Ω := by
    simpa [g_Ω_Y] using hpb_Ω_pt.paste_horiz hg_pb
  have h0_Ω_Y : E_Ω.toEllipticCurveGeom.zero ≫ g_Ω_Y =
      pt_Ω ≫ (EllObj.yOne (Spec (.of O)) M').curve.zero := by
    dsimp only [g_Ω_Y]; rw [← Category.assoc, h0_Ω_pt, Category.id_comp, h0_pb]
  let g_ΩU := g_Ω_Y ≫ g_U
  have hpb_ΩU : IsPullback g_ΩU E_Ω.toEllipticCurveGeom.structureMap
      UniversalTate.curveGeom.{0}.structureMap ((pt_Ω ≫ f_Y) ≫ UniversalTate.yOneι M') := by
    simpa [g_ΩU, f_Y, Category.assoc] using hpb_Ω_Y.paste_horiz hg_U
  have h0_ΩU : E_Ω.toEllipticCurveGeom.zero ≫ g_ΩU =
      ((pt_Ω ≫ f_Y) ≫ UniversalTate.yOneι M') ≫ UniversalTate.curveGeom.{0}.zero := by
    dsimp only [g_ΩU]; rw [← Category.assoc, h0_Ω_Y, Category.assoc, h0_U]
    dsimp only [f_Y, pt_Ω]; simp only [Category.assoc]
  let P_Ω := EllipticCurveGeom.pointsPullback hpb_Ω_Y h0_Ω_Y
    (EllObj.yOnePoint (B := Spec (.of O)) (N := M'))
  have hP_Ω_left : P_Ω.left ≫ g_ΩU =
      ((pt_Ω ≫ f_Y) ≫ UniversalTate.yOneι M') ≫ UniversalTate.pointHom.{0}.left := by
    dsimp only [g_ΩU, P_Ω]
    rw [← Category.assoc, EllipticCurveGeom.pointsPullback_left_comp, Category.assoc, hP_U]
    dsimp only [f_Y, pt_Ω]; simp only [Category.assoc]
  have hord_yOne := EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of O)) (N := M')
  have hP_Ω_ord : E_Ω.toEllipticCurveGeom.IsOfNaiveExactOrder P_Ω M' := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff]
    refine ⟨by rw [← map_pow, hord_yOne.pow_eq_one, map_one], fun d hd hdM ↦ ?_⟩
    rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
    apply field_point_ne_zero_of_ne_one E_Ω (P_Ω ^ d)
    exact isOfExactOrder_pullback_field hord_yOne pt_Ω hpb_Ω_Y h0_Ω_Y hd hdM
  let P_aff := (E_Ω.toEllipticCurveGeomPointsMulEquiv P_Ω).toAdd
  have hP_aff_tor : P_aff ∈ Submodule.torsionBy ℤ E_Ω.toAffine.Point ↑M' := by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    have h1 := congrArg E_Ω.toEllipticCurveGeomPointsMulEquiv hP_Ω_ord.pow_eq_one
    rw [map_pow, map_one, ← ofAdd_zero] at h1
    exact Multiplicative.ofAdd.injective (h1 : Multiplicative.ofAdd (M' • P_aff) = Multiplicative.ofAdd 0)
  obtain ⟨Q, hQ⟩ := htors ⟨P_aff, hP_aff_tor⟩
  have hP_aff_ne0 : P_aff ≠ 0 := by
    intro h0
    have hP1 : P_Ω ^ 1 = 1 := by
      apply E_Ω.toEllipticCurveGeomPointsMulEquiv.injective
      rw [pow_one, map_one]; exact h0
    exact isOfExactOrder_pullback_field hord_yOne pt_Ω hpb_Ω_Y h0_Ω_Y (one_dvd M') (by omega) hP1
  have hQ0 : Q ≠ 0 := by
    intro h0; subst h0; simp only [map_zero] at hQ; exact hP_aff_ne0 hQ.symm
  cases hQ_cases : Q with
  | zero => exact (hQ0 hQ_cases).elim
  | some x_Q y_Q hQ_ns =>
    have hmap_KK : E_K.baseChange K = E_K := WeierstrassCurve.map_id E_K
    have hmap_KΩ : E_K.baseChange Ω = E_Ω := by
      dsimp only [E_K, E_Ω, WeierstrassCurve.baseChange]
      rw [WeierstrassCurve.map_map, IsScalarTower.algebraMap_eq A K Ω]
    have hQ_ns' : (E_K.baseChange K).toAffine.Nonsingular x_Q y_Q := by
      rw [show (E_K.baseChange K).toAffine = E_K.toAffine from
        congrArg WeierstrassCurve.toAffine hmap_KK]
      exact hQ_ns
    let Q' : (E_K.baseChange K).toAffine.Point := WeierstrassCurve.Affine.Point.some x_Q y_Q hQ_ns'
    have hQ'0 : Q' ≠ 0 := by simp [Q']
    obtain ⟨hpb_0, h0_0, hP_0⟩ := baseChange_section_pullback (A := K) (K := K) (Ω := Ω) E_K Q' hQ'0
    let e_K := geomIsoOfEq hmap_KK.symm
    let e_Ω' := geomIsoOfEq hmap_KΩ.symm
    let g_0 : (E_K.baseChange Ω).toEllipticCurveGeom.carrier ⟶
        (E_K.baseChange K).toEllipticCurveGeom.carrier :=
      (E_K.baseChange Ω).toEllipticCurveGeomIso.hom ≫
        (eqToIso (congrArg WeierstrassCurve.projModel
          (by dsimp only [WeierstrassCurve.baseChange]
              rw [WeierstrassCurve.map_map]; congr 1))).hom ≫
        (E_K.baseChange K).projModelBaseChange (algebraMap K Ω) ≫
        (E_K.baseChange K).toEllipticCurveGeomIso.inv
    let g_KΩ := e_Ω'.hom ≫ g_0 ≫ e_K.inv
    have hpb_KΩ : IsPullback g_KΩ E_Ω.toEllipticCurveGeom.structureMap
        E_K.toEllipticCurveGeom.structureMap f_KΩ := by
      have hp1 : IsPullback e_Ω'.hom E_Ω.toEllipticCurveGeom.structureMap
          (E_K.baseChange Ω).toEllipticCurveGeom.structureMap (𝟙 (Spec ↧Ω)) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, geomIsoOfEq_hom_str]⟩
      have hp3 : IsPullback e_K.inv (E_K.baseChange K).toEllipticCurveGeom.structureMap
          E_K.toEllipticCurveGeom.structureMap (𝟙 (Spec ↧K)) :=
        IsPullback.of_horiz_isIso
          ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact (geomIsoOfEq_hom_str _).symm⟩
      simpa only [g_KΩ, g_0, f_KΩ, Category.id_comp, Category.comp_id, Category.assoc] using
        (hp1.paste_horiz hpb_0).paste_horiz hp3
    have h0_KΩ : E_Ω.toEllipticCurveGeom.zero ≫ g_KΩ = f_KΩ ≫ E_K.toEllipticCurveGeom.zero := by
      have h0_0' : (E_K.baseChange Ω).toEllipticCurveGeom.zero ≫ g_0 =
          f_KΩ ≫ (E_K.baseChange K).toEllipticCurveGeom.zero := by
        simpa only [g_0, f_KΩ] using h0_0
      dsimp only [g_KΩ]
      rw [← Category.assoc, geomIsoOfEq_zero, ← Category.assoc _ g_0 e_K.inv, h0_0', Category.assoc,
        (Iso.comp_inv_eq e_K).mpr (geomIsoOfEq_zero _).symm]
    let P_K := E_K.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q)
    have hPK_left : P_K.left ≫ e_K.hom =
        ((E_K.baseChange K).toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q')).left := by
      change (E_K.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q)).left ≫ e_K.hom = _
      rw [hQ_cases]; exact geomIsoOfEq_some hmap_KK.symm hQ_ns hQ_ns'
    have hQ_eq := WeierstrassCurve.Affine.Point.map_some (R := A) (S := K) (W' := E.toAffine)
      (Algebra.ofId K Ω) hQ_ns
    have hQ'_eq := WeierstrassCurve.Affine.Point.map_some (R := K) (S := K) (W' := E_K.toAffine)
      (Algebra.ofId K Ω) hQ_ns'
    cases h_pt1 : WeierstrassCurve.Affine.Point.map (R := A) (S := K) (W' := E.toAffine)
        (Algebra.ofId K Ω) (WeierstrassCurve.Affine.Point.some x_Q y_Q hQ_ns) with
    | zero => rw [hQ_eq] at h_pt1; cases h_pt1
    | some x₁ y₁ hns₁ =>
      cases h_pt2 : WeierstrassCurve.Affine.Point.map (R := K) (S := K) (W' := E_K.toAffine)
          (Algebra.ofId K Ω) Q' with
      | zero => rw [hQ'_eq] at h_pt2; cases h_pt2
      | some x₂ y₂ hns₂ =>
        have h1 : x₁ = algebraMap K Ω x_Q ∧ y₁ = algebraMap K Ω y_Q := by
          rw [hQ_eq] at h_pt1; cases h_pt1; exact ⟨rfl, rfl⟩
        have h2 : x₂ = algebraMap K Ω x_Q ∧ y₂ = algebraMap K Ω y_Q := by
          rw [hQ'_eq] at h_pt2; cases h_pt2; exact ⟨rfl, rfl⟩
        rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        have hP_aff_eq : P_aff = WeierstrassCurve.Affine.Point.some
            (algebraMap K Ω x_Q) (algebraMap K Ω y_Q) hns₁ := by
          rw [← h_pt1, ← hQ_cases]; exact hQ.symm
        have hPΩ_left : P_Ω.left ≫ e_Ω'.hom =
            ((E_K.baseChange Ω).toEllipticCurveGeomPointsMulEquiv.symm
              (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.map
                (Algebra.ofId K Ω) Q'))).left := by
          have hPΩ_eq : P_Ω = E_Ω.toEllipticCurveGeomPointsMulEquiv.symm
              (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some
                (algebraMap K Ω x_Q) (algebraMap K Ω y_Q) hns₁)) := by
            apply E_Ω.toEllipticCurveGeomPointsMulEquiv.injective
            rw [MulEquiv.apply_symm_apply, ← hP_aff_eq]; rfl
          rw [hPΩ_eq, h_pt2]
          exact geomIsoOfEq_some hmap_KΩ.symm hns₁ hns₂
        have hP_KΩ : P_Ω.left ≫ g_KΩ = f_KΩ ≫ P_K.left := by
          have hP_0' : ((E_K.baseChange Ω).toEllipticCurveGeomPointsMulEquiv.symm
              (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q'))).left ≫
              g_0 =
              f_KΩ ≫ ((E_K.baseChange K).toEllipticCurveGeomPointsMulEquiv.symm
                (Multiplicative.ofAdd Q')).left := by
            simpa only [g_0, f_KΩ] using hP_0
          dsimp only [g_KΩ]
          rw [← Category.assoc, hPΩ_left, ← Category.assoc _ g_0 e_K.inv, hP_0', Category.assoc,
            (Iso.comp_inv_eq e_K).mpr hPK_left.symm]
        have hPK_ord : E_K.toEllipticCurveGeom.IsOfNaiveExactOrder P_K M' := by
          have hPΩ_ord' : (E.baseChange Ω).toEllipticCurveGeom.IsOfNaiveExactOrder
              ((E.baseChange Ω).toEllipticCurveGeomPointsMulEquiv.symm
                (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.map
                  (Algebra.ofId K Ω) Q))) M' := by
            have heq_P : (E.baseChange Ω).toEllipticCurveGeomPointsMulEquiv.symm
                (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.map
                  (Algebra.ofId K Ω) Q)) = P_Ω := by
              apply (E.baseChange Ω).toEllipticCurveGeomPointsMulEquiv.injective
              rw [MulEquiv.apply_symm_apply]; exact congrArg Multiplicative.ofAdd hQ
            rwa [heq_P]
          exact isOfNaiveExactOrder_of_field_pullback E Q hPΩ_ord'
        have hlt_K := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hPK_ord).2
        let hex_K := EllipticCurveGeom.existsUnique_yOne hM'_ge4 hPK_ord.pow_eq_one
          fun k hk0 hkM ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hlt_K k hk0 hkM)
        let f_KU := (Classical.choose hex_K).1
        let g_KU := (Classical.choose hex_K).2
        obtain ⟨hg_KU, h0_KU, hP_KU⟩ := (Classical.choose_spec hex_K).1
        have hlt_Ω := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hP_Ω_ord).2
        let hex_Ω := EllipticCurveGeom.existsUnique_yOne hM'_ge4 hP_Ω_ord.pow_eq_one
          fun k hk0 hkM ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hlt_Ω k hk0 hkM)
        have hf_uniq : pt_Ω ≫ f_Y = f_KΩ ≫ f_KU := by
          have h1 := (Classical.choose_spec hex_Ω).2 ⟨pt_Ω ≫ f_Y, g_ΩU⟩
            ⟨hpb_ΩU, h0_ΩU, hP_Ω_left⟩
          have h2 := (Classical.choose_spec hex_Ω).2 ⟨f_KΩ ≫ f_KU, g_KΩ ≫ g_KU⟩
            ⟨by simpa only [f_KU, g_KU, Category.assoc] using hpb_KΩ.paste_horiz hg_KU,
             by rw [← Category.assoc, h0_KΩ, Category.assoc, h0_KU]
                dsimp only [f_KU]; simp only [Category.assoc],
             by rw [← Category.assoc, hP_KΩ, Category.assoc, hP_KU]
                dsimp only [f_KU]; simp only [Category.assoc]⟩
          exact congrArg Prod.fst (h1.trans h2.symm)
        let s_K : Spec ↧K ⟶ (EllObj.yOne (Spec (.of O)) M').base :=
          prod.lift (Spec.map (CommRingCat.ofHom (φ₅.comp (algebraMap O (yOneFiveRing O))))) f_KU ≫
            (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).hom
        refine mem_range_of_specMap_comp hM' gY s_K ?_
        have hs_inv : s_K ≫ (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).inv =
            prod.lift (Spec.map (CommRingCat.ofHom (φ₅.comp (algebraMap O (yOneFiveRing O)))))
              f_KU := by
          dsimp only [s_K]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        apply (cancel_mono (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).inv).mp
        change pt_Ω ≫ (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).inv =
          (f_KΩ ≫ s_K) ≫ (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).inv
        rw [Category.assoc f_KΩ s_K _, hs_inv]
        apply prod.hom_ext
        · have hfst_Y : (yOneBaseIsoProd (Spec (.of O)) hM'_ge4).inv ≫ prod.fst =
              (EllObj.yOne (Spec (.of O)) M').structureMap :=
            (yOneObjIsoProd (Spec (.of O)) hM'_ge4).inv.base_structureMap
          rw [Category.assoc, hfst_Y, Category.assoc f_KΩ _ prod.fst, prod.lift_fst]
          dsimp only [pt_Ω, f_KΩ]
          rw [Category.assoc, yOne_structureMap_spec h5M hM', ← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; ext o
          exact congrFun (congrArg DFunLike.coe hcompat) (algebraMap O (yOneFiveRing O) o)
        · rw [Category.assoc f_KΩ _ prod.snd, prod.lift_snd]
          exact hf_uniq

theorem cusp_hmod_of_equiv (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    (R Rf : Type) [CommRing R] [Algebra O R] [CommRing Rf] [Algebra R Rf] [Algebra O Rf]
    [IsScalarTower O R Rf] (f : R) [IsLocalization.Away f Rf]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    (e_loc : yOneFiveRing O ≃ₐ[O] Rf)
    (E₀ : WeierstrassCurve R) (C_var : WeierstrassCurve.VariableChange Rf)
    (hCE₀ : C_var • (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
      e_loc.toRingHom = E₀.map (algebraMap R Rf))
    [Algebra R (yOneBaseRing O M')]
    (hR_compat : ∀ r : R, algebraMap R (yOneBaseRing O M') r =
      yOneFiveToYOneRingHom O h5M hM' (e_loc.symm (algebraMap R Rf r)))
    (A K Ω : Type) [CommRing A] [Algebra R A] [Field K] [Field Ω] [IsAlgClosed Ω]
    [Algebra A K] [Algebra A Ω] [Algebra K Ω] [IsScalarTower A K Ω]
    (g : TensorProduct R A (yOneBaseRing O M') →ₐ[A] Ω)
    (htors : ∀ (P : ↥(Submodule.torsionBy ℤ ((E₀.map (algebraMap R A)).baseChange Ω).toAffine.Point ↑M')),
      ∃ Q : ((E₀.map (algebraMap R A)).baseChange K).toAffine.Point,
        WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q = P) :
    ∀ s : TensorProduct R A (yOneBaseRing O M'), g s ∈ Set.range (algebraMap K Ω) := by
  let gY : yOneBaseRing O M' →+* Ω :=
    g.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := yOneBaseRing O M')).toRingHom
  let φ_R : R →+* K := (algebraMap A K).comp (algebraMap R A)
  have hgY_R : gY.comp (algebraMap R (yOneBaseRing O M')) = (algebraMap K Ω).comp φ_R := by
    ext r
    simp only [gY, φ_R, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [Algebra.algebraMap_eq_smul_one r,
      ← TensorProduct.smul_tmul (r := r) (1 : A) (1 : yOneBaseRing O M'),
      Algebra.smul_def, mul_one]
    conv_lhs =>
      rw [← RingHom.id_apply (algebraMap R A r), ← Algebra.algebraMap_self (R := A),
        ← Algebra.TensorProduct.algebraMap_apply (R := R) (S := A) (A := A)
          (B := yOneBaseRing O M')]
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A K Ω]
  have hf_unit : IsUnit (φ_R f) := by
    have hu : IsUnit (algebraMap R (yOneBaseRing O M') f) := by
      rw [hR_compat]
      exact (IsLocalization.Away.algebraMap_isUnit f).map
        ((yOneFiveToYOneRingHom O h5M hM').comp e_loc.symm.toRingHom)
    have huΩ : IsUnit ((algebraMap K Ω) (φ_R f)) := by
      have := congrArg (fun x ↦ x f) hgY_R
      simp only [RingHom.coe_comp, Function.comp_apply] at this
      rw [← this]
      exact hu.map gY
    exact isUnit_iff_ne_zero.mpr (fun h0 ↦ by rw [h0, map_zero] at huΩ; exact not_isUnit_zero huΩ)
  let φ_Rf : Rf →+* K := IsLocalization.Away.lift f hf_unit
  have hφ_Rf_comp : φ_Rf.comp (algebraMap R Rf) = φ_R := by
    ext r; exact IsLocalization.Away.lift_eq f hf_unit r
  let φ₅ : yOneFiveRing O →+* K := φ_Rf.comp e_loc.toRingHom
  have hcompat : gY.comp (yOneFiveToYOneRingHom O h5M hM') = (algebraMap K Ω).comp φ₅ := by
    suffices h : (gY.comp (yOneFiveToYOneRingHom O h5M hM')).comp e_loc.symm.toRingHom =
        ((algebraMap K Ω).comp φ₅).comp e_loc.symm.toRingHom by
      ext x
      have := congrArg (fun (fn : Rf →+* Ω) ↦ fn (e_loc x)) h
      simpa using this
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext r
    change gY (yOneFiveToYOneRingHom O h5M hM' (e_loc.symm (algebraMap R Rf r))) =
      (algebraMap K Ω) (φ_Rf (e_loc (e_loc.symm (algebraMap R Rf r))))
    rw [← hR_compat r, AlgEquiv.apply_symm_apply]
    have := congrArg (fun (fn : R →+* Ω) ↦ fn r) hgY_R
    have h2 := congrArg (fun (fn : R →+* K) ↦ algebraMap K Ω (fn r)) hφ_Rf_comp
    exact this.trans h2.symm
  let E_A := E₀.map (algebraMap R A)
  have hCE : C_var.map φ_Rf •
      (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map φ₅ =
      E_A.baseChange K := by
    dsimp only [φ₅, E_A, WeierstrassCurve.baseChange]
    rw [← WeierstrassCurve.map_map (f := e_loc.toRingHom) (g := φ_Rf),
      WeierstrassCurve.map_variableChange, hCE₀, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map, hφ_Rf_comp]
  have hy_range : ∀ y : yOneBaseRing O M', gY y ∈ Set.range (algebraMap K Ω) :=
    range_yOneBaseRing_of_variableChange O h5M hM' E_A φ₅ gY hcompat (C_var.map φ_Rf) hCE htors
  intro s
  induction s using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨k, hk⟩ := hy_range y
    refine ⟨algebraMap A K a * k, ?_⟩
    calc (algebraMap K Ω) (algebraMap A K a * k)
        = (algebraMap A Ω) a * gY y := by
            rw [map_mul, ← IsScalarTower.algebraMap_apply A K Ω, hk]
      _ = g (algebraMap A (TensorProduct R A (yOneBaseRing O M')) a) * g (1 ⊗ₜ[R] y) := by
            rw [AlgHom.commutes]; rfl
      _ = g ((a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y)) := by
            rw [map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
              RingHom.id_apply]
      _ = g (a ⊗ₜ[R] y) := by simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add _ _ hx hy =>
    obtain ⟨kx, hkx⟩ := hx; obtain ⟨ky, hky⟩ := hy
    exact ⟨kx + ky, by rw [map_add, hkx, hky, map_add]⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
