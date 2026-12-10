module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneBaseIso
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Moduli Pullback Building Blocks for `X₁(M')` Cusp Charts

Provides `etale_yOneFiveToYOneRingHom`, `yOneBase_pullback_universalTate`, `yOneM_pullback_yOneFive`,
`baseChange_section_pullback`, and `variableChange_iso_elliptic` for `XOneCuspModuli`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma isAffine_yOneBase (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (hM' : IsUnit (M' : O)) :
    IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
  EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')

lemma specMap_yOneFiveToYOneRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    let h5 : IsUnit (5 : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h5M) hM'
    have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
    Spec.map (CommRingCat.ofHom (yOneFiveToYOneRingHom O h5M hM')) =
      (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
        (yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O h5).hom) := by
  intro h5 _
  let f := (yOneForgetFive (Spec (.of O)) h5M) ≫ (yOneFiveIso O h5).hom
  have h1 : (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫ f.appTop =
      CommRingCat.ofHom (yOneFiveToYOneRingHom O h5M hM') := rfl
  rw [← h1, Spec.map_comp]
  have hnat := Scheme.isoSpec_hom_naturality f
  have hinv : f ≫ (Spec (.of (yOneFiveRing O))).isoSpec.hom ≫
      Spec.map (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv = f := by
    have hss : (Spec (.of (yOneFiveRing O))).isoSpec.hom ≫
        Spec.map (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv = 𝟙 _ := by
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    rw [hss, Category.comp_id]
  calc Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv
      = (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
          ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom ≫ Spec.map f.appTop) ≫
            Spec.map (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv := by simp
    _ = (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
          (f ≫ (Spec (.of (yOneFiveRing O))).isoSpec.hom) ≫
            Spec.map (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv := by rw [← hnat]
    _ = (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫ f := by
          rw [Category.assoc _ (Spec (.of (yOneFiveRing O))).isoSpec.hom _, hinv]

lemma etale_yOneFiveToYOneRingHom (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra (yOneFiveRing O) (yOneBaseRing O M') := (yOneFiveToYOneRingHom O h5M hM').toAlgebra
    Algebra.Etale (yOneFiveRing O) (yOneBaseRing O M') := by
  intro _
  have h5 : IsUnit (5 : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h5M) hM'
  have hN := spec_residueField_ne_zero_of_isUnit hM'
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
  have he : Etale (yOneForgetFive (Spec (.of O)) h5M) :=
    (isFinite_and_etale_yOneForgetFive (Spec (.of O)) h5M hN).2
  have he2 : Etale ((yOneForgetFive (Spec (.of O)) h5M) ≫ (yOneFiveIso O h5).hom) :=
    MorphismProperty.comp_mem @Etale _ _ he (MorphismProperty.of_isIso @Etale _)
  have he3 : Etale (Spec.map (CommRingCat.ofHom (yOneFiveToYOneRingHom O h5M hM'))) := by
    rw [specMap_yOneFiveToYOneRingHom O h5M hM']
    exact MorphismProperty.comp_mem @Etale _ _ (MorphismProperty.of_isIso @Etale _) he2
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp he3

lemma yOneBase_pullback_universalTate (B : Scheme.{0}) {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    ∃ (g : (EllObj.yOne B N).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier),
      let f := (yOneBaseIsoProd B hN).inv ≫ prod.snd
      IsPullback g (EllObj.yOne B N).curve.structureMap UniversalTate.curveGeom.{0}.structureMap
        (f ≫ UniversalTate.yOneι N) ∧
      (EllObj.yOne B N).curve.zero ≫ g =
        (f ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.{0}.zero ∧
      Over.Hom.left (EllObj.yOnePoint (B := B) (N := N)) ≫ g =
        (f ≫ UniversalTate.yOneι N) ≫ Over.Hom.left UniversalTate.pointHom.{0} := by
  have hord := EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := N)
  have hlt := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2
  let hex := EllipticCurveGeom.existsUnique_yOne hN hord.pow_eq_one
    fun k hk0 hkN ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hlt k hk0 hkN)
  obtain ⟨hpb, h0, hP⟩ := (Classical.choose_spec hex).1
  refine ⟨(Classical.choose hex).2, ?_⟩
  have hf : (yOneBaseIsoProd B hN).inv ≫ prod.snd = (Classical.choose hex).1 := by
    dsimp only [yOneBaseIsoProd]
    rw [← EllObj.homProdCurveEquiv_apply_fst (yOneObjIsoProd B hN).inv]
    dsimp only [yOneObjIsoProd]
    rw [Equiv.apply_symm_apply]
  rw [hf]; exact ⟨hpb, h0, hP⟩

lemma isOfExactOrder_pullback_field {Y : Scheme} {E : EllipticCurveGeom Y}
    {P : 𝟙_ (Over Y) ⟶ Over.mk E.structureMap} {N : ℕ} (hN : E.IsOfNaiveExactOrder P N)
    {Ω : Type} [Field Ω] (pt : Spec ↧Ω ⟶ Y) {E' : EllipticCurveGeom (Spec ↧Ω)}
    {g : E'.carrier ⟶ E.carrier} (hg : IsPullback g E'.structureMap E.structureMap pt)
    (h0 : E'.zero ≫ g = pt ≫ E.zero) {d : ℕ} (hd : d ∣ N) (hdN : d ≠ N) :
    (EllipticCurveGeom.pointsPullback hg h0 P) ^ d ≠ 1 := by
  intro heq
  have h1 : (EllipticCurveGeom.pointsPullback hg h0) (P ^ d) =
      (EllipticCurveGeom.pointsPullback hg h0) 1 := by
    rw [map_pow, map_one, heq]
  have hleft : pt ≫ Over.Hom.left (P ^ d) =
      pt ≫ Over.Hom.left (1 : 𝟙_ (Over Y) ⟶ Over.mk E.structureMap) := by
    have a := EllipticCurveGeom.pointsPullback_left_comp hg h0 (P ^ d)
    have b := EllipticCurveGeom.pointsPullback_left_comp hg h0 1
    rw [← a, ← b, h1]
  have hlt := (EllipticCurveGeom.isOfNaiveExactOrder_iff.mp hN).2 d hd hdN
  let pt' : Over.mk pt ⟶ 𝟙_ (Over Y) := Over.homMk pt (Category.comp_id pt)
  have heq' : pt' ≫ P ^ d = pt' ≫ (1 : _) := CommaMorphism.ext hleft rfl
  exact hlt.false ((equalizer.lift pt' heq').left ⟨⊥, Ideal.isPrime_bot⟩)

private lemma projModelPointsEquiv_symm_map_id {K : Type} [Field K]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (e : W' = W)
    {x y : K} (h' : W'.toAffine.Nonsingular x y) (h : W.toAffine.Nonsingular x y) :
    (W'.projModelPointsEquiv.symm (WeierstrassCurve.Affine.Point.some x y h') :
      Spec ↧K ⟶ W'.projModel) ≫ eqToHom (congrArg WeierstrassCurve.projModel e) =
      (W.projModelPointsEquiv.symm (WeierstrassCurve.Affine.Point.some x y h) :
        Spec ↧K ⟶ W.projModel) := by
  subst e; simp

lemma projModelPointsEquiv_symm_some_eq {K : Type} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] {x y : K} (h : W.toAffine.Nonsingular x y) :
    (W.projModelPointsEquiv.symm (WeierstrassCurve.Affine.Point.some x y h) :
      Spec ↧K ⟶ W.projModel) = W.projModelAffinePoint h.1 := by
  have h1 := W.projModelPointsEquiv_symm_some_projModelBaseChange (RingHom.id K) (x := x) (y := y)
    (by simpa [WeierstrassCurve.map_id] using h)
  rw [W.projModelBaseChange_id,
    projModelPointsEquiv_symm_map_id W (W.map (RingHom.id K)) (WeierstrassCurve.map_id W) _ h] at h1
  rw [h1, W.projModelAffinePoint_def h.1, W.projModelPoint_eq_projModelPoint_iff]
  refine ⟨rfl, 1, by simp⟩

private lemma projModel_eqToIso_over {Ω : Type} [Field Ω] {W₁ W₂ : WeierstrassCurve Ω}
    (h : W₁ = W₂) :
    (eqToIso (congrArg WeierstrassCurve.projModel h)).hom ≫ W₂.projModelOver = W₁.projModelOver := by
  subst h; simp

private lemma projModel_eqToIso_zero {Ω : Type} [Field Ω] {W₁ W₂ : WeierstrassCurve Ω}
    (h : W₁ = W₂) :
    W₁.projModelZero ≫ (eqToIso (congrArg WeierstrassCurve.projModel h)).hom = W₂.projModelZero := by
  subst h; simp

private lemma projModel_eqToIso_affinePoint {Ω : Type} [Field Ω] {W₁ W₂ : WeierstrassCurve Ω}
    (h : W₁ = W₂) {x y : Ω} (hx₁ : W₁.toAffine.Equation x y) (hx₂ : W₂.toAffine.Equation x y) :
    W₁.projModelAffinePoint hx₁ ≫ (eqToIso (congrArg WeierstrassCurve.projModel h)).hom =
      W₂.projModelAffinePoint hx₂ := by
  subst h; simp

lemma baseChange_section_pullback {A K Ω : Type} [CommRing A] [Field K] [Field Ω]
    [DecidableEq K] [DecidableEq Ω] [Algebra A K] [Algebra A Ω] [Algebra K Ω]
    [IsScalarTower A K Ω] (E : WeierstrassCurve A) [E.IsElliptic]
    (Q : (E.baseChange K).toAffine.Point) (hQ0 : Q ≠ 0) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    let E_K := E.baseChange K
    let E_Ω := E.baseChange Ω
    let P_K := E_K.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q)
    let P_Ω := E_Ω.toEllipticCurveGeomPointsMulEquiv.symm
      (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q))
    let g_KΩ : E_Ω.toEllipticCurveGeom.carrier ⟶ E_K.toEllipticCurveGeom.carrier :=
      E_Ω.toEllipticCurveGeomIso.hom ≫
        (eqToIso (congrArg WeierstrassCurve.projModel
          (by dsimp only [E_Ω, E_K, WeierstrassCurve.baseChange]
              rw [WeierstrassCurve.map_map, IsScalarTower.algebraMap_eq A K Ω]))).hom ≫
        E_K.projModelBaseChange (algebraMap K Ω) ≫ E_K.toEllipticCurveGeomIso.inv
    IsPullback g_KΩ E_Ω.toEllipticCurveGeom.structureMap E_K.toEllipticCurveGeom.structureMap f ∧
      E_Ω.toEllipticCurveGeom.zero ≫ g_KΩ = f ≫ E_K.toEllipticCurveGeom.zero ∧
      P_Ω.left ≫ g_KΩ = f ≫ P_K.left := by
  intro f E_K E_Ω P_K P_Ω g_KΩ
  let φ := algebraMap K Ω
  have hmap : E_Ω = E_K.map φ := by
    dsimp only [E_K, E_Ω, WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_map, IsScalarTower.algebraMap_eq A K Ω]
  let e_eq : E_Ω.projModel ≅ (E_K.map φ).projModel := eqToIso (congrArg WeierstrassCurve.projModel hmap)
  let e_iso : E_Ω.toEllipticCurveGeom.carrier ≅ (E_K.toEllipticCurveGeom.baseChange f).carrier :=
    E_Ω.toEllipticCurveGeomIso ≪≫ e_eq ≪≫ (E_K.toEllipticCurveGeomBaseChangeIso φ).symm
  have he_str : e_iso.hom ≫ (E_K.toEllipticCurveGeom.baseChange f).structureMap =
      E_Ω.toEllipticCurveGeom.structureMap := by
    dsimp only [e_iso, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, (E_K.toEllipticCurveGeomBaseChangeIso φ).inv_comp_eq.mpr
      (E_K.toEllipticCurveGeomBaseChangeIso_hom_projModelOver φ).symm,
      projModel_eqToIso_over hmap]
    exact E_Ω.toEllipticCurveGeomIso_hom_projModelOver
  have hg_eq : g_KΩ = e_iso.hom ≫ (E_K.toEllipticCurveGeom.baseChangeIso f).hom ≫
      pullback.fst E_K.toEllipticCurveGeom.structureMap f := by
    dsimp only [g_KΩ, e_iso, Iso.trans_hom, Iso.symm_hom, e_eq]
    simp only [Category.assoc]
    refine congrArg (E_Ω.toEllipticCurveGeomIso.hom ≫ (eqToIso _).hom ≫ ·) ?_
    rw [(E_K.toEllipticCurveGeomBaseChangeIso φ).eq_inv_comp, ← Category.assoc,
      E_K.toEllipticCurveGeomBaseChangeIso_hom_projModelBaseChange φ,
      Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hpb : IsPullback g_KΩ E_Ω.toEllipticCurveGeom.structureMap
      E_K.toEllipticCurveGeom.structureMap f := by
    rw [hg_eq]
    exact (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, he_str]⟩).paste_horiz
      (E_K.toEllipticCurveGeom.isPullback_baseChange f)
  refine ⟨hpb, ?_, ?_⟩
  · dsimp only [g_KΩ]
    calc E_Ω.toEllipticCurveGeom.zero ≫ E_Ω.toEllipticCurveGeomIso.hom ≫ e_eq.hom ≫
          E_K.projModelBaseChange φ ≫ E_K.toEllipticCurveGeomIso.inv
        = (E_Ω.toEllipticCurveGeom.zero ≫ E_Ω.toEllipticCurveGeomIso.hom) ≫ e_eq.hom ≫
            E_K.projModelBaseChange φ ≫ E_K.toEllipticCurveGeomIso.inv := by simp only [Category.assoc]
      _ = (E_Ω.projModelZero ≫ e_eq.hom) ≫
            E_K.projModelBaseChange φ ≫ E_K.toEllipticCurveGeomIso.inv := by
            rw [WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]; simp only [Category.assoc]
      _ = ((E_K.map φ).projModelZero ≫ E_K.projModelBaseChange φ) ≫
            E_K.toEllipticCurveGeomIso.inv := by rw [projModel_eqToIso_zero hmap]; simp only [Category.assoc]
      _ = (f ≫ E_K.projModelZero) ≫ E_K.toEllipticCurveGeomIso.inv := by
            rw [E_K.projModelZero_projModelBaseChange]
      _ = f ≫ E_K.toEllipticCurveGeom.zero := by
            rw [Category.assoc, ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom,
              Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · cases Q with
    | zero => exact (hQ0 rfl).elim
    | some x y hQ =>
      have hQ_eq := WeierstrassCurve.Affine.Point.map_some (R := A) (S := K)
        (W' := E.toAffine) (Algebra.ofId K Ω) hQ
      cases h_pt : WeierstrassCurve.Affine.Point.map (R := A) (S := K)
          (W' := E.toAffine) (Algebra.ofId K Ω) (WeierstrassCurve.Affine.Point.some x y hQ) with
      | zero => rw [hQ_eq] at h_pt; cases h_pt
      | some x' y' hQ_ns =>
        have hxy : x' = φ x ∧ y' = φ y := by
          rw [hQ_eq] at h_pt; cases h_pt; exact ⟨rfl, rfl⟩
        rcases hxy with ⟨rfl, rfl⟩
        dsimp only [P_K, P_Ω, g_KΩ]
        rw [h_pt, WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left,
          WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left]
        simp only [toAdd_ofAdd, Category.assoc]
        rw [Iso.inv_hom_id_assoc, projModelPointsEquiv_symm_some_eq,
          projModelPointsEquiv_symm_some_eq]
        have hx₂ : (E_K.map φ).toAffine.Equation (φ x) (φ y) := by rw [← hmap]; exact hQ_ns.1
        have hmid := projModel_eqToIso_affinePoint hmap hQ_ns.1 hx₂
        rw [← Category.assoc _ (eqToIso _).hom _, hmid, ← Category.assoc,
          E_K.projModelAffinePoint_projModelBaseChange φ hQ.1, Category.assoc]

lemma variableChange_iso_elliptic {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) :
    let g_C : (C • W).toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier :=
      (C • W).toEllipticCurveGeomIso.hom ≫ (W.projModelVariableChangeIso C).hom ≫
        W.toEllipticCurveGeomIso.inv
    IsIso g_C ∧
      IsPullback g_C (C • W).toEllipticCurveGeom.structureMap W.toEllipticCurveGeom.structureMap
        (𝟙 (Spec ↧K)) ∧
      (C • W).toEllipticCurveGeom.zero ≫ g_C = 𝟙 (Spec ↧K) ≫ W.toEllipticCurveGeom.zero := by
  intro g_C
  have hIso : IsIso g_C := inferInstance
  have hstr : g_C ≫ W.toEllipticCurveGeom.structureMap = (C • W).toEllipticCurveGeom.structureMap := by
    dsimp only [g_C]
    rw [Category.assoc, Category.assoc, W.toEllipticCurveGeomIso.inv_comp_eq.mpr
        W.toEllipticCurveGeomIso_hom_projModelOver.symm,
      W.projModelVariableChangeIso_hom_projModelOver]
    exact (C • W).toEllipticCurveGeomIso_hom_projModelOver
  have hpb : IsPullback g_C (C • W).toEllipticCurveGeom.structureMap W.toEllipticCurveGeom.structureMap
      (𝟙 (Spec ↧K)) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hstr]⟩
  have h0 : (C • W).toEllipticCurveGeom.zero ≫ g_C = 𝟙 (Spec ↧K) ≫ W.toEllipticCurveGeom.zero := by
    dsimp only [g_C]
    calc (C • W).toEllipticCurveGeom.zero ≫ (C • W).toEllipticCurveGeomIso.hom ≫
          (W.projModelVariableChangeIso C).hom ≫ W.toEllipticCurveGeomIso.inv
        = ((C • W).toEllipticCurveGeom.zero ≫ (C • W).toEllipticCurveGeomIso.hom) ≫
            (W.projModelVariableChangeIso C).hom ≫ W.toEllipticCurveGeomIso.inv := by simp only [Category.assoc]
      _ = ((C • W).projModelZero ≫ (W.projModelVariableChangeIso C).hom) ≫
            W.toEllipticCurveGeomIso.inv := by
            rw [WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]; simp only [Category.assoc]
      _ = W.projModelZero ≫ W.toEllipticCurveGeomIso.inv := by
            rw [WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom]
      _ = 𝟙 (Spec ↧K) ≫ W.toEllipticCurveGeom.zero := by
            rw [Category.id_comp, ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom,
              Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨hIso, hpb, h0⟩

lemma yOneM_pullback_yOneFive (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    (Ω : Type) [Field Ω] (gY : yOneBaseRing O M' →+* Ω) :
    let _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
    let pt : Spec ↧Ω ⟶ (EllObj.yOne (Spec (.of O)) M').base :=
      Spec.map (CommRingCat.ofHom gY) ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv
    let φ₅ : yOneFiveRing O →+* Ω := gY.comp (yOneFiveToYOneRingHom O h5M hM')
    let W₀ : WeierstrassCurve (yOneFiveRing O) :=
      WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)
    have _ : W₀.IsElliptic := isElliptic_yOneFiveCurve O
    ∃ (e_Ω : ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt).carrier ≅
        (W₀.map φ₅).toEllipticCurveGeom.carrier),
      e_Ω.hom ≫ (W₀.map φ₅).toEllipticCurveGeom.structureMap =
        ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt).structureMap ∧
      ((EllObj.yOne (Spec (.of O)) M').curve.baseChange pt).zero ≫ e_Ω.hom =
        (W₀.map φ₅).toEllipticCurveGeom.zero := by
  intro _ pt φ₅ W₀ _
  have h5 : IsUnit (5 : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h5M) hM'
  have hex5 : ∃ k : yOneFiveEllObj O ⟶ EllObj.yOne (Spec (.of O)) 5,
      k.base = (yOneFiveIso O h5).inv := by
    dsimp only [yOneFiveIso, yOneFiveOverIso, Over.forget]; exact ⟨_, rfl⟩
  let k₅ : yOneFiveEllObj O ⟶ EllObj.yOne (Spec (.of O)) 5 := Classical.choose hex5
  have hk₅ : k₅.base = (yOneFiveIso O h5).inv := Classical.choose_spec hex5
  let kM' := yOneForgetFiveObj (Spec (.of O)) h5M
  let pt₅ : Spec ↧Ω ⟶ Spec ↧(yOneFiveRing O) := Spec.map (CommRingCat.ofHom φ₅)
  have hpt₅ : pt₅ ≫ k₅.base = pt ≫ kM'.base := by
    dsimp only [pt₅, φ₅, pt]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, specMap_yOneFiveToYOneRingHom O h5M hM']
    simp only [Category.assoc, hk₅, Iso.hom_inv_id, Category.comp_id]; rfl
  let E₅ := (EllObj.yOne (Spec (.of O)) 5).curve
  let E_pt := (EllObj.yOne (Spec (.of O)) M').curve.baseChange pt
  let W_pt := W₀.toEllipticCurveGeom.baseChange pt₅
  let g₁ : E_pt.carrier ⟶ E₅.carrier :=
    ((EllObj.yOne (Spec (.of O)) M').curve.baseChangeIso pt).hom ≫
      pullback.fst _ _ ≫ kM'.total
  let g₂ : W_pt.carrier ⟶ E₅.carrier :=
    (W₀.toEllipticCurveGeom.baseChangeIso pt₅).hom ≫
      pullback.fst _ _ ≫ k₅.total
  have hg₁ : IsPullback g₁ E_pt.structureMap E₅.structureMap (pt ≫ kM'.base) :=
    ((EllObj.yOne (Spec (.of O)) M').curve.isPullback_baseChange pt).paste_horiz kM'.isPullback
  have hg₂ : IsPullback g₂ W_pt.structureMap E₅.structureMap (pt₅ ≫ k₅.base) :=
    (W₀.toEllipticCurveGeom.isPullback_baseChange pt₅).paste_horiz k₅.isPullback
  let hg₂' : IsPullback g₂ W_pt.structureMap E₅.structureMap (pt ≫ kM'.base) := hpt₅ ▸ hg₂
  let e₁₂ : E_pt.carrier ≅ W_pt.carrier := hg₁.isoIsPullback _ _ hg₂'
  have he₁₂_hom : e₁₂.hom ≫ g₂ = g₁ := hg₁.isoIsPullback_hom_fst _ _ hg₂'
  have h0₁ : E_pt.zero ≫ g₁ = (pt ≫ kM'.base) ≫ E₅.zero := by
    dsimp only [g₁, E_pt]
    rw [← Category.assoc, (EllObj.yOne (Spec (.of O)) M').curve.zero_baseChangeIso_hom,
      Limits.pullbackSection_fst_assoc, Category.assoc, kM'.zero_total, ← Category.assoc]
  have h0₂ : W_pt.zero ≫ g₂ = (pt ≫ kM'.base) ≫ E₅.zero := by
    rw [← hpt₅]; dsimp only [g₂, W_pt]
    rw [← Category.assoc, W₀.toEllipticCurveGeom.zero_baseChangeIso_hom,
      Limits.pullbackSection_fst_assoc, Category.assoc, k₅.zero_total, ← Category.assoc]
  have he₁₂_str : e₁₂.hom ≫ W_pt.structureMap = E_pt.structureMap :=
    hg₁.isoIsPullback_hom_snd _ _ hg₂'
  have he₁₂_zero : E_pt.zero ≫ e₁₂.hom = W_pt.zero := by
    apply hg₂'.hom_ext
    · rw [Category.assoc, he₁₂_hom, h0₁, ← h0₂]
    · rw [Category.assoc, he₁₂_str]
      exact ((1 : 𝟙_ (Over (Spec ↧Ω)) ⟶ Over.mk E_pt.structureMap).w).trans
        ((1 : 𝟙_ (Over (Spec ↧Ω)) ⟶ Over.mk W_pt.structureMap).w).symm
  let e₂₃ : W_pt.carrier ≅ (W₀.map φ₅).toEllipticCurveGeom.carrier :=
    (W₀.toEllipticCurveGeomBaseChangeIso φ₅) ≪≫ (W₀.map φ₅).toEllipticCurveGeomIso.symm
  have he₂₃_str : e₂₃.hom ≫ (W₀.map φ₅).toEllipticCurveGeom.structureMap = W_pt.structureMap := by
    dsimp only [e₂₃, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, (W₀.map φ₅).toEllipticCurveGeomIso.inv_comp_eq.mpr
      (W₀.map φ₅).toEllipticCurveGeomIso_hom_projModelOver.symm]
    exact W₀.toEllipticCurveGeomBaseChangeIso_hom_projModelOver φ₅
  have he₂₃_zero : W_pt.zero ≫ e₂₃.hom = (W₀.map φ₅).toEllipticCurveGeom.zero := by
    dsimp only [e₂₃, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, W₀.zero_toEllipticCurveGeomBaseChangeIso_hom φ₅,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨e₁₂ ≪≫ e₂₃, ?_, ?_⟩
  · change e₁₂.hom ≫ e₂₃.hom ≫ (W₀.map φ₅).toEllipticCurveGeom.structureMap = E_pt.structureMap
    rw [he₂₃_str, he₁₂_str]
  · change (E_pt.zero ≫ e₁₂.hom) ≫ e₂₃.hom = (W₀.map φ₅).toEllipticCurveGeom.zero
    rw [he₁₂_zero, he₂₃_zero]

end Lib.HilbertModularForms.Geometry.Classical.X1
