module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtaleDesc
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliHelpers
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Base Curve and Pullback Isomorphisms for `tateJCurve`

Defines `tateJCurve O : WeierstrassCurve (cuspBaseJ O)`, verifies its invariants (`c₄`, `c₆`, `Δ`, `j`),
and constructs `exists_omega_yOne_iso_of_j` matching `Y₁(M')_O` over `Ω` with any elliptic curve of
the same `j`-invariant (without assuming `5 ∣ M'`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section TateJCurve

/-- Explicit elliptic curve over `cuspBaseJ O = O[t, (1 + 1728t)⁻¹]` with `j = (1 + 1728t)/t`
and `Δ = t(1 + 1728t)²`. -/
def tateJCurve (O : Type) [CommRing O] : WeierstrassCurve (cuspBaseJ O) :=
  ⟨1, 0, 0, -36 * cuspParamJ O, -cuspParamJ O⟩

lemma tateJCurve_c4 (O : Type) [CommRing O] :
    (tateJCurve O).c₄ = 1 + 1728 * cuspParamJ O := by
  dsimp only [tateJCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma tateJCurve_c6 (O : Type) [CommRing O] :
    (tateJCurve O).c₆ = -(1 + 1728 * cuspParamJ O) := by
  dsimp only [tateJCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma tateJCurve_delta (O : Type) [CommRing O] :
    (tateJCurve O).Δ = (1 + 1728 * cuspParamJ O) ^ 2 * cuspParamJ O := by
  dsimp only [tateJCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma isUnit_one_add_1728_cuspParamJ (O : Type) [CommRing O] :
    IsUnit (1 + 1728 * cuspParamJ O) := by
  have h : (1 + 1728 * cuspParamJ O) =
      algebraMap (Polynomial O) (cuspBaseJ O) (1 + 1728 * X) := by
    simp only [map_add, map_one, map_mul, map_ofNat]; rfl
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_tateJCurve_c4 (O : Type) [CommRing O] : IsUnit (tateJCurve O).c₄ := by
  rw [tateJCurve_c4]; exact isUnit_one_add_1728_cuspParamJ O

lemma isUnit_tateJCurve_c6 (O : Type) [CommRing O] : IsUnit (tateJCurve O).c₆ := by
  rw [tateJCurve_c6]; exact (isUnit_one_add_1728_cuspParamJ O).neg

lemma tateJCurve_map_isElliptic (O : Type) [CommRing O] {K : Type} [Field K]
    (φ : cuspBaseJLoc O →+* K) :
    ((tateJCurve O).map (φ.comp (algebraMap (cuspBaseJ O) (cuspBaseJLoc O)))).IsElliptic := by
  let ψ := φ.comp (algebraMap (cuspBaseJ O) (cuspBaseJLoc O))
  have ht_unit : IsUnit (ψ (cuspParamJ O)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := cuspBaseJLoc O) (cuspParamJ O)).map φ
  have h1 : IsUnit (1 + 1728 * ψ (cuspParamJ O)) := by
    have hu := (isUnit_one_add_1728_cuspParamJ O).map ψ
    simpa only [map_add, map_one, map_mul, map_ofNat] using hu
  refine ⟨?_⟩
  rw [WeierstrassCurve.map_Δ, tateJCurve_delta, map_mul, map_pow, map_add, map_one, map_mul,
    map_ofNat]
  exact (h1.pow 2).mul ht_unit

lemma tateJCurve_map_j (O : Type) [CommRing O] {K : Type} [Field K]
    (φ : cuspBaseJLoc O →+* K)
    [(((tateJCurve O).map (φ.comp (algebraMap (cuspBaseJ O) (cuspBaseJLoc O))))).IsElliptic] :
    ((tateJCurve O).map (φ.comp (algebraMap (cuspBaseJ O) (cuspBaseJLoc O)))).j =
      1728 + φ (cuspBaseJLoc_tj_inv O) := by
  let ψ := φ.comp (algebraMap (cuspBaseJ O) (cuspBaseJLoc O))
  let E_K := (tateJCurve O).map ψ
  have ht_unit : IsUnit (ψ (cuspParamJ O)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := cuspBaseJLoc O) (cuspParamJ O)).map φ
  have hΔ_eq : E_K.Δ = (1 + 1728 * ψ (cuspParamJ O)) ^ 2 * ψ (cuspParamJ O) := by
    rw [WeierstrassCurve.map_Δ, tateJCurve_delta, map_mul, map_pow, map_add, map_one, map_mul,
      map_ofNat]
  have hΔ_unit : IsUnit E_K.Δ := WeierstrassCurve.IsElliptic.isUnit (W := E_K)
  have ht_ne : ψ (cuspParamJ O) ≠ 0 := ht_unit.ne_zero
  have h1_ne : 1 + 1728 * ψ (cuspParamJ O) ≠ 0 := by
    intro h0
    have h1 : (1 + 1728 * ψ (cuspParamJ O)) ^ 2 * ψ (cuspParamJ O) = 0 := by
      rw [h0, zero_pow two_ne_zero, zero_mul]
    rw [← hΔ_eq] at h1
    exact hΔ_unit.ne_zero h1
  have hinv_eq : φ (cuspBaseJLoc_tj_inv O) = (ψ (cuspParamJ O))⁻¹ := by
    apply mul_left_cancel₀ ht_ne
    rw [mul_inv_cancel₀ ht_ne]
    have hmul : algebraMap (cuspBaseJ O) (cuspBaseJLoc O) (cuspParamJ O) * cuspBaseJLoc_tj_inv O = 1 := by
      change cuspBaseJLoc_tj O * ((isUnit_cuspBaseJLoc_tj O).unit⁻¹ : (cuspBaseJLoc O)ˣ) = 1
      exact Units.mul_inv (isUnit_cuspBaseJLoc_tj O).unit
    have h2 := congrArg φ hmul
    rwa [map_mul, map_one] at h2
  rw [WeierstrassCurve.j_eq E_K, WeierstrassCurve.map_c₄, tateJCurve_c4, map_add, map_one,
    map_mul, map_ofNat, hΔ_eq, hinv_eq]
  field_simp [ht_ne, h1_ne]
  ring

end TateJCurve

section BasePullback

lemma specMap_baseToYOneRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (hM' : IsUnit (M' : O)) :
    let _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
    (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
        (EllObj.yOne (Spec (.of O)) M').structureMap =
      Spec.map (CommRingCat.ofHom (baseToYOneRingHom O M')) := by
  intro _
  let f := (EllObj.yOne (Spec (.of O)) M').structureMap
  have h1 : (Scheme.ΓSpecIso (.of O)).inv ≫ f.appTop =
      CommRingCat.ofHom (baseToYOneRingHom O M') := rfl
  rw [← h1, Spec.map_comp]
  have hnat := Scheme.isoSpec_hom_naturality f
  have hinv : f ≫ (Spec (.of O)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv = f := by
    have hss : (Spec (.of O)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv = 𝟙 _ := by
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    rw [hss, Category.comp_id]
  calc (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫ f
      = (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
          (f ≫ (Spec (.of O)).isoSpec.hom) ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv := by
            rw [Category.assoc, hinv]
    _ = (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
          ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom ≫ Spec.map f.appTop) ≫
            Spec.map (Scheme.ΓSpecIso (.of O)).inv := by rw [← hnat]
    _ = Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

lemma exists_omega_yOne_iso_of_j (O : Type) {Ω : Type} [CommRing O] [IsDomain O]
    [CharZero O] {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [Field Ω] [IsAlgClosed Ω] (E_Ω : WeierstrassCurve Ω) [E_Ω.IsElliptic]
    (gY : yOneBaseRing O M' →+* Ω) (hj : E_Ω.j = gY (jUniv O M')) :
    let _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
    let pt_Ω : Spec ↧Ω ⟶ (EllObj.yOne (Spec (.of O)) M').base :=
      Spec.map (CommRingCat.ofHom gY) ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv
    ∃ (e_pt_Ω : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).carrier ≅
        E_Ω.toEllipticCurveGeom.carrier),
      e_pt_Ω.hom ≫ E_Ω.toEllipticCurveGeom.structureMap =
        ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap ∧
      ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).zero ≫ e_pt_Ω.hom =
        E_Ω.toEllipticCurveGeom.zero := by
  intro _ pt_Ω
  obtain ⟨g_U, hg_U, h0_U, _⟩ := yOneBase_pullback_universalTate (Spec (.of O)) hM'4
  let f_Y := (yOneBaseIsoProd (Spec (.of O)) hM'4).inv ≫ prod.snd
  let f_Tate : Spec ↧Ω ⟶ Spec (.of (ULift.{0} UniversalTate.Ring)) :=
    pt_Ω ≫ f_Y ≫ UniversalTate.yOneι M'
  let φ_U : ULift.{0} UniversalTate.Ring →+* Ω := (Scheme.Spec.preimage f_Tate).unop.hom
  have hf_Tate : Spec.map (CommRingCat.ofHom φ_U) = f_Tate := by
    change Scheme.Spec.map (CommRingCat.ofHom φ_U).op = f_Tate
    have hpre : (CommRingCat.ofHom φ_U).op = Scheme.Spec.preimage f_Tate := rfl
    rw [hpre, Scheme.Spec.map_preimage]
  let W_Ω := UniversalTate.curveULift.{0}.map φ_U
  have _ : W_Ω.IsElliptic := inferInstance
  have hW_j : W_Ω.j = E_Ω.j := by
    rw [hj, WeierstrassCurve.map_j]
    have hU_j : (f_Y ≫ UniversalTate.yOneι M').appTop.hom
        UniversalTate.curveGeom.{0}.j = jUniv O M' :=
      EllipticCurveGeom.appTop_j_of_isPullback hg_U h0_U
    have hU_geom : UniversalTate.curveGeom.{0}.j =
        (Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv UniversalTate.curveULift.{0}.j :=
      WeierstrassCurve.j_toEllipticCurveGeom UniversalTate.curveULift.{0}
    have spec_appTop {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) :
        (Spec.map (CommRingCat.ofHom g)).appTop =
          (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom g ≫ (Scheme.ΓSpecIso (.of S)).inv := by
      calc (Spec.map (CommRingCat.ofHom g)).appTop
          = ((Spec.map (CommRingCat.ofHom g)).appTop ≫ (Scheme.ΓSpecIso (.of S)).hom) ≫
              (Scheme.ΓSpecIso (.of S)).inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = ((Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom g) ≫
              (Scheme.ΓSpecIso (.of S)).inv := by
            rw [Scheme.ΓSpecIso_naturality]
        _ = (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom g ≫
              (Scheme.ΓSpecIso (.of S)).inv := Category.assoc _ _ _
    have hf_app : f_Tate.appTop =
        (Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).hom ≫
          CommRingCat.ofHom φ_U ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
      rw [← hf_Tate]; exact spec_appTop φ_U
    have hpt_hom : pt_Ω ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom =
        Spec.map (CommRingCat.ofHom gY) := by
      dsimp only [pt_Ω]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hpt_app : (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom.appTop ≫ pt_Ω.appTop =
        (Scheme.ΓSpecIso (.of (yOneBaseRing O M'))).hom ≫ CommRingCat.ofHom gY ≫
          (Scheme.ΓSpecIso (.of Ω)).inv := by
      rw [← Scheme.Hom.comp_appTop, hpt_hom]; exact spec_appTop gY
    have hiso_app : (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom.appTop =
        (Scheme.ΓSpecIso (.of (yOneBaseRing O M'))).hom :=
      Scheme.toSpecΓ_appTop _
    have hpt_eq : pt_Ω.appTop = CommRingCat.ofHom gY ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
      rw [hiso_app] at hpt_app
      exact (cancel_epi (Scheme.ΓSpecIso (.of (yOneBaseRing O M'))).hom).mp hpt_app
    have hΓ_inj : Function.Injective (Scheme.ΓSpecIso (.of Ω)).inv.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of Ω)).inv |>.1
    apply hΓ_inj
    have h1 : (Scheme.ΓSpecIso (.of Ω)).inv.hom (φ_U UniversalTate.curveULift.{0}.j) =
        f_Tate.appTop.hom ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv.hom
          UniversalTate.curveULift.{0}.j) := by
      rw [hf_app]
      have hid : ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
            (Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).hom)
          UniversalTate.curveULift.{0}.j = UniversalTate.curveULift.{0}.j := by
        rw [Iso.inv_hom_id]; rfl
      change _ = (Scheme.ΓSpecIso (.of Ω)).inv.hom (φ_U (((Scheme.ΓSpecIso
        (.of (ULift.{0} UniversalTate.Ring))).inv ≫
        (Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).hom) UniversalTate.curveULift.{0}.j))
      rw [hid]
    have h2 : f_Tate.appTop.hom ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv.hom
          UniversalTate.curveULift.{0}.j) =
        pt_Ω.appTop.hom ((f_Y ≫ UniversalTate.yOneι M').appTop.hom UniversalTate.curveGeom.{0}.j) := by
      dsimp only [f_Tate]; rw [Scheme.Hom.comp_appTop, hU_geom]; rfl
    have h3 : pt_Ω.appTop.hom (jUniv O M') = (Scheme.ΓSpecIso (.of Ω)).inv.hom (gY (jUniv O M')) := by
      rw [hpt_eq]; rfl
    exact (h1.trans h2).trans (by rw [hU_j, h3])
  obtain ⟨C_Ω, hCE⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W_Ω E_Ω hW_j
  let g_pb := ((EllObj.yOne (Spec (.of O)) M').curve.baseChangeIso pt_Ω).hom ≫ pullback.fst _ _
  have hg_pb : IsPullback g_pb ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap
      (EllObj.yOne (Spec (.of O)) M').curve.structureMap pt_Ω :=
    (EllObj.yOne (Spec (.of O)) M').curve.isPullback_baseChange pt_Ω
  have h0_pb : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).zero ≫ g_pb =
      pt_Ω ≫ (EllObj.yOne (Spec (.of O)) M').curve.zero := by
    dsimp only [g_pb]
    rw [← Category.assoc, (EllObj.yOne (Spec (.of O)) M').curve.zero_baseChangeIso_hom,
      Limits.pullbackSection_fst]
  let g_tate := g_pb ≫ g_U
  let hg_tate' : IsPullback g_tate ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap
      UniversalTate.curveGeom.{0}.structureMap f_Tate := hg_pb.paste_horiz hg_U
  let hg_tate : IsPullback g_tate ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap
      UniversalTate.curveGeom.{0}.structureMap (Spec.map (CommRingCat.ofHom φ_U)) :=
    hf_Tate ▸ hg_tate'
  have h0_tate : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).zero ≫ g_tate =
      Spec.map (CommRingCat.ofHom φ_U) ≫ UniversalTate.curveGeom.{0}.zero := by
    rw [hf_Tate]; dsimp only [g_tate]
    rw [← Category.assoc, h0_pb, Category.assoc, h0_U, ← Category.assoc]
  let W_pt := UniversalTate.curveGeom.{0}.baseChange (Spec.map (CommRingCat.ofHom φ_U))
  let e_pb : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).carrier ≅ W_pt.carrier :=
    hg_tate.isoIsPullback _ _ (UniversalTate.curveGeom.{0}.isPullback_baseChange _)
  have he_pb_str : e_pb.hom ≫ W_pt.structureMap =
      ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).structureMap :=
    hg_tate.isoIsPullback_hom_snd _ _ (UniversalTate.curveGeom.{0}.isPullback_baseChange _)
  have he_pb_zero : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt_Ω).zero ≫ e_pb.hom = W_pt.zero := by
    apply (UniversalTate.curveGeom.{0}.isPullback_baseChange _).hom_ext
    · rw [Category.assoc, hg_tate.isoIsPullback_hom_fst, h0_tate,
        UniversalTate.curveGeom.{0}.zero_baseChangeIso_hom_assoc, Limits.pullbackSection_fst]
    · rw [Category.assoc, he_pb_str]
      exact ((1 : 𝟙_ (Over (Spec ↧Ω)) ⟶ Over.mk _).w).trans
        ((1 : 𝟙_ (Over (Spec ↧Ω)) ⟶ Over.mk W_pt.structureMap).w).symm
  let e_W : W_pt.carrier ≅ W_Ω.toEllipticCurveGeom.carrier :=
    (UniversalTate.curveULift.{0}.toEllipticCurveGeomBaseChangeIso φ_U) ≪≫
      W_Ω.toEllipticCurveGeomIso.symm
  have he_W_str : e_W.hom ≫ W_Ω.toEllipticCurveGeom.structureMap = W_pt.structureMap := by
    dsimp only [e_W, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, W_Ω.toEllipticCurveGeomIso.inv_comp_eq.mpr
      W_Ω.toEllipticCurveGeomIso_hom_projModelOver.symm]
    exact UniversalTate.curveULift.{0}.toEllipticCurveGeomBaseChangeIso_hom_projModelOver φ_U
  have he_W_zero : W_pt.zero ≫ e_W.hom = W_Ω.toEllipticCurveGeom.zero := by
    dsimp only [e_W, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, UniversalTate.curveULift.{0}.zero_toEllipticCurveGeomBaseChangeIso_hom φ_U,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨hIso_C, hpb_C, h0_C⟩ := variableChange_iso_elliptic W_Ω C_Ω
  have _ := hIso_C
  let iso_C := asIso
    ((C_Ω • W_Ω).toEllipticCurveGeomIso.hom ≫ (W_Ω.projModelVariableChangeIso C_Ω).hom ≫
      W_Ω.toEllipticCurveGeomIso.inv)
  let e_pt_Ω := e_pb ≪≫ e_W ≪≫ iso_C.symm ≪≫ geomIsoOfEq hCE
  refine ⟨e_pt_Ω, ?_, ?_⟩
  · dsimp only [e_pt_Ω, Iso.trans_hom, Iso.symm_hom]
    have hpb_iso : iso_C.inv ≫ (C_Ω • W_Ω).toEllipticCurveGeom.structureMap =
        W_Ω.toEllipticCurveGeom.structureMap := by
      rw [Iso.inv_comp_eq]; simpa [iso_C] using hpb_C.w.symm
    rw [Category.assoc, Category.assoc, Category.assoc, geomIsoOfEq_hom_str hCE, hpb_iso,
      he_W_str, he_pb_str]
  · dsimp only [e_pt_Ω, Iso.trans_hom, Iso.symm_hom]
    have hC_0 : W_Ω.toEllipticCurveGeom.zero ≫ iso_C.inv =
        (C_Ω • W_Ω).toEllipticCurveGeom.zero := by
      rw [Iso.comp_inv_eq, ← Category.id_comp (W_Ω.toEllipticCurveGeom.zero), ← h0_C]; rfl
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, he_pb_zero, he_W_zero, hC_0,
      geomIsoOfEq_zero hCE]

end BasePullback

end Lib.HilbertModularForms.Geometry.Classical.X1
