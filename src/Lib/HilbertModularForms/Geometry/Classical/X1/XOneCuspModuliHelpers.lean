module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma

/-!
# Helper Lemmas for `XOneCuspModuli`

Contains `geomIsoOfEq`, field-point zero-section separation (`field_point_ne_zero_of_ne_one`),
naive exact order descent (`isOfNaiveExactOrder_of_field_pullback`), `yOne_structureMap_spec`,
`mem_range_of_specMap_comp`, and `exists_omega_yOne_iso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

def geomIsoOfEq {R : Type} [Field R] {W₁ W₂ : WeierstrassCurve R}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.toEllipticCurveGeom.carrier ≅ W₂.toEllipticCurveGeom.carrier :=
  W₁.toEllipticCurveGeomIso ≪≫ eqToIso (congrArg WeierstrassCurve.projModel h) ≪≫
    W₂.toEllipticCurveGeomIso.symm

lemma geomIsoOfEq_hom_str {R : Type} [Field R] {W₁ W₂ : WeierstrassCurve R}
    [inst₁ : W₁.IsElliptic] [inst₂ : W₂.IsElliptic] (h : W₁ = W₂) :
    (geomIsoOfEq h).hom ≫ W₂.toEllipticCurveGeom.structureMap =
      W₁.toEllipticCurveGeom.structureMap := by
  subst h
  obtain rfl := Subsingleton.elim inst₁ inst₂
  simp [geomIsoOfEq]

lemma geomIsoOfEq_zero {R : Type} [Field R] {W₁ W₂ : WeierstrassCurve R}
    [inst₁ : W₁.IsElliptic] [inst₂ : W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.toEllipticCurveGeom.zero ≫ (geomIsoOfEq h).hom = W₂.toEllipticCurveGeom.zero := by
  subst h
  obtain rfl := Subsingleton.elim inst₁ inst₂
  simp [geomIsoOfEq]

lemma geomIsoOfEq_some {R : Type} [Field R] {W₁ W₂ : WeierstrassCurve R}
    [inst₁ : W₁.IsElliptic] [inst₂ : W₂.IsElliptic] (h : W₁ = W₂) {x y : R}
    (h₁ : W₁.toAffine.Nonsingular x y) (h₂ : W₂.toAffine.Nonsingular x y) :
    Over.Hom.left (W₁.toEllipticCurveGeomPointsMulEquiv.symm
        (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h₁))) ≫ (geomIsoOfEq h).hom =
      Over.Hom.left (W₂.toEllipticCurveGeomPointsMulEquiv.symm
        (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y h₂))) := by
  subst h
  obtain rfl := Subsingleton.elim inst₁ inst₂
  simp [geomIsoOfEq]

lemma field_point_ne_zero_of_ne_one {K : Type} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (Q : 𝟙_ (Over (Spec ↧K)) ⟶ Over.mk W.toEllipticCurveGeom.structureMap)
    (hQ1 : Q ≠ 1) (s : Spec ↧K) :
    (Over.Hom.left Q) s ≠ W.toEllipticCurveGeom.zero s := by
  intro heq
  cases hpt : (W.toEllipticCurveGeomPointsMulEquiv Q).toAdd with
  | zero =>
    apply hQ1
    apply W.toEllipticCurveGeomPointsMulEquiv.injective
    rw [map_one]
    exact hpt
  | some x y hns =>
    have hQ_eq : Q = W.toEllipticCurveGeomPointsMulEquiv.symm
        (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.some x y hns)) := by
      apply W.toEllipticCurveGeomPointsMulEquiv.injective
      rw [MulEquiv.apply_symm_apply, ← hpt, ofAdd_toAdd]
    have hleft : Over.Hom.left Q = W.projModelAffinePoint hns.1 ≫ W.toEllipticCurveGeomIso.inv := by
      rw [hQ_eq, WeierstrassCurve.toEllipticCurveGeomPointsMulEquiv_symm_apply_left, toAdd_ofAdd,
        projModelPointsEquiv_symm_some_eq]
    have hzero : W.toEllipticCurveGeom.zero = W.projModelZero ≫ W.toEllipticCurveGeomIso.inv := by
      rw [← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hleft, hzero] at heq
    have hbase := congrArg W.toEllipticCurveGeomIso.hom.base heq
    change (W.projModelAffinePoint hns.1 ≫ W.toEllipticCurveGeomIso.inv ≫
        W.toEllipticCurveGeomIso.hom).base s =
      (W.projModelZero ≫ W.toEllipticCurveGeomIso.inv ≫
        W.toEllipticCurveGeomIso.hom).base s at hbase
    rw [Iso.inv_hom_id, Category.comp_id, Category.comp_id] at hbase
    have hmem := WeierstrassCurve.projModelAffinePoint_mem_basicOpen hns.1 s
    rw [hbase, WeierstrassCurve.projModelZero_mem_basicOpen_iff] at hmem
    omega

lemma isOfNaiveExactOrder_of_field_pullback {A K Ω : Type} [CommRing A] [Field K] [Field Ω]
    [Algebra A K] [Algebra A Ω] [Algebra K Ω]
    [IsScalarTower A K Ω] (E : WeierstrassCurve A) [(E.baseChange K).IsElliptic]
    [(E.baseChange Ω).IsElliptic] (Q : (E.baseChange K).toAffine.Point) {M' : ℕ} [NeZero M']
    (hord : ((E.baseChange Ω).toEllipticCurveGeom).IsOfNaiveExactOrder
      ((E.baseChange Ω).toEllipticCurveGeomPointsMulEquiv.symm
        (Multiplicative.ofAdd (WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q))) M') :
    ((E.baseChange K).toEllipticCurveGeom).IsOfNaiveExactOrder
      ((E.baseChange K).toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q)) M' := by
  let E_K := E.baseChange K
  let E_Ω := E.baseChange Ω
  let P_K := E_K.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q)
  let Q_Ω := WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q
  let P_Ω := E_Ω.toEllipticCurveGeomPointsMulEquiv.symm (Multiplicative.ofAdd Q_Ω)
  have map_inj : ∀ {R : E_K.toAffine.Point},
      WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) R = 0 → R = 0 := by
    intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      rw [WeierstrassCurve.Affine.Point.map_some (R := A) (S := K) (W' := E.toAffine)
        (Algebra.ofId K Ω) h] at hR
      cases hR
  have hMQ : M' • Q = 0 := by
    apply map_inj
    have h1 := congrArg E_Ω.toEllipticCurveGeomPointsMulEquiv hord.pow_eq_one
    rw [map_pow, MulEquiv.apply_symm_apply, map_one, ← ofAdd_nsmul, ← ofAdd_zero] at h1
    simpa [Q_Ω, map_nsmul] using Multiplicative.ofAdd.injective h1
  have hPK_pow : P_K ^ M' = 1 := by
    apply E_K.toEllipticCurveGeomPointsMulEquiv.injective
    rw [map_pow, MulEquiv.apply_symm_apply, map_one, ← ofAdd_nsmul, hMQ, ofAdd_zero]
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt]
  refine ⟨hPK_pow, fun k hk0 hkM ↦ ?_⟩
  rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
  apply field_point_ne_zero_of_ne_one E_K (P_K ^ k)
  intro hPk1
  have hkQ : k • Q = 0 := by
    have h1 := congrArg E_K.toEllipticCurveGeomPointsMulEquiv hPk1
    rw [map_pow, MulEquiv.apply_symm_apply, map_one, ← ofAdd_nsmul, ← ofAdd_zero] at h1
    exact Multiplicative.ofAdd.injective h1
  have hPkΩ : P_Ω ^ k = 1 := by
    apply E_Ω.toEllipticCurveGeomPointsMulEquiv.injective
    rw [map_pow, MulEquiv.apply_symm_apply, map_one, ← ofAdd_nsmul, ← map_nsmul, hkQ, map_zero,
      ofAdd_zero]
  have hlt := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 k hk0 hkM
  rw [EllipticCurveGeom.isEmpty_equalizer_one_iff] at hlt
  have s₀ : ↥(𝟙_ (Over (Spec ↧Ω))).left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
  have hzero_eq : (Over.Hom.left (P_Ω ^ k)) s₀ = E_Ω.toEllipticCurveGeom.zero s₀ := by
    rw [hPkΩ]; rfl
  exact hlt s₀ hzero_eq

lemma mem_range_of_specMap_comp {O K Ω : Type} [CommRing O] [IsDomain O] [CharZero O]
    [Field K] [Field Ω] [Algebra K Ω] {M' : ℕ} [NeZero M'] (hM' : IsUnit (M' : O))
    (gY : yOneBaseRing O M' →+* Ω) (s_K : Spec ↧K ⟶ (EllObj.yOne (Spec (.of O)) M').base)
    (hcomp :
      let _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
      Spec.map (CommRingCat.ofHom gY) ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv =
        Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ s_K) :
    ∀ y : yOneBaseRing O M', gY y ∈ Set.range (algebraMap K Ω) := by
  intro y
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
  let t := s_K ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom
  have ht : Spec.map (CommRingCat.ofHom gY) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ t := by
    have := congrArg (· ≫ (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom) hcomp
    simpa [t, Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  let φ_K : yOneBaseRing O M' →+* K := (Scheme.Spec.preimage t).unop.hom
  have ht_spec : t = Spec.map (CommRingCat.ofHom φ_K) := by
    change t = Scheme.Spec.map (CommRingCat.ofHom φ_K).op
    have hpre : (CommRingCat.ofHom φ_K).op = Scheme.Spec.preimage t := rfl
    rw [hpre, Scheme.Spec.map_preimage]
  rw [ht_spec, ← Spec.map_comp] at ht
  have hring : gY = (algebraMap K Ω).comp φ_K :=
    congrArg CommRingCat.Hom.hom (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective ht))
  rw [hring]
  exact ⟨φ_K y, rfl⟩

lemma yOne_structureMap_spec {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    let _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
    (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
        (EllObj.yOne (Spec (.of O)) M').structureMap =
      Spec.map (CommRingCat.ofHom
        ((yOneFiveToYOneRingHom O h5M hM').comp (algebraMap O (yOneFiveRing O)))) := by
  intro _
  have h5 : IsUnit (5 : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h5M) hM'
  have hfor := (yOneForgetFiveObj (Spec (.of O)) h5M).base_structureMap
  have h5_str : (yOneFiveIso O h5).hom ≫ (yOneFiveEllObj O).structureMap =
      (EllObj.yOne (Spec (.of O)) 5).structureMap := by
    dsimp only [yOneFiveIso, yOneFiveOverIso, Over.forget]
    exact Over.w (yOneFiveOverIso O h5).hom
  have hstr_5 : (yOneFiveEllObj O).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap O (yOneFiveRing O))) := rfl
  rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_yOneFiveToYOneRingHom O h5M hM']
  simp only [Category.assoc]
  rw [← hstr_5, h5_str]
  change _ = (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
    (yOneForgetFiveObj (Spec (.of O)) h5M).base ≫ (EllObj.yOne (Spec (.of O)) 5).structureMap
  rw [hfor]

lemma exists_omega_yOne_iso (O : Type) {K Ω : Type} [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    [Field K] [Field Ω] [Algebra K Ω]
    (E_Ω : WeierstrassCurve Ω) (φ₅ : yOneFiveRing O →+* K) (gY : yOneBaseRing O M' →+* Ω)
    (hcompat : gY.comp (yOneFiveToYOneRingHom O h5M hM') = (algebraMap K Ω).comp φ₅)
    (C_Ω : WeierstrassCurve.VariableChange Ω)
    (heq₂ : C_Ω • (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
      ((algebraMap K Ω).comp φ₅) = E_Ω)
    [E_Ω.IsElliptic] :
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
  let W₀ := WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)
  have _ : W₀.IsElliptic := isElliptic_yOneFiveCurve O
  have _ : (W₀.map ((algebraMap K Ω).comp φ₅)).IsElliptic := inferInstance
  have _ : (W₀.map (gY.comp (yOneFiveToYOneRingHom O h5M hM'))).IsElliptic := inferInstance
  obtain ⟨e_Ω, he_Ω_str, he_Ω_zero⟩ := yOneM_pullback_yOneFive O h5M hM' Ω gY
  have heq₁ : W₀.map (gY.comp (yOneFiveToYOneRingHom O h5M hM')) =
      W₀.map ((algebraMap K Ω).comp φ₅) := by rw [hcompat]
  obtain ⟨hIso_C, hpb_C, h0_C⟩ :=
    variableChange_iso_elliptic (W₀.map ((algebraMap K Ω).comp φ₅)) C_Ω
  have _ := hIso_C
  let iso_C := asIso
    ((C_Ω • W₀.map ((algebraMap K Ω).comp φ₅)).toEllipticCurveGeomIso.hom ≫
      ((W₀.map ((algebraMap K Ω).comp φ₅)).projModelVariableChangeIso C_Ω).hom ≫
      (W₀.map ((algebraMap K Ω).comp φ₅)).toEllipticCurveGeomIso.inv)
  let e_pt_Ω := e_Ω ≪≫ geomIsoOfEq heq₁ ≪≫ iso_C.symm ≪≫ geomIsoOfEq heq₂
  refine ⟨e_pt_Ω, ?_, ?_⟩
  · dsimp only [e_pt_Ω, Iso.trans_hom, Iso.symm_hom]
    have hpb_iso : iso_C.inv ≫ (C_Ω • W₀.map ((algebraMap K Ω).comp φ₅)).toEllipticCurveGeom.structureMap =
        (W₀.map ((algebraMap K Ω).comp φ₅)).toEllipticCurveGeom.structureMap := by
      rw [Iso.inv_comp_eq]; simpa [iso_C] using hpb_C.w.symm
    rw [Category.assoc, Category.assoc, Category.assoc, geomIsoOfEq_hom_str heq₂, hpb_iso,
      geomIsoOfEq_hom_str heq₁, he_Ω_str]
  · dsimp only [e_pt_Ω, Iso.trans_hom, Iso.symm_hom]
    have hC_0 : (W₀.map ((algebraMap K Ω).comp φ₅)).toEllipticCurveGeom.zero ≫ iso_C.inv =
        (C_Ω • W₀.map ((algebraMap K Ω).comp φ₅)).toEllipticCurveGeom.zero := by
      rw [Iso.comp_inv_eq, ← Category.id_comp ((W₀.map _).toEllipticCurveGeom.zero), ← h0_C]; rfl
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, he_Ω_zero, geomIsoOfEq_zero heq₁,
      hC_0, geomIsoOfEq_zero heq₂]

end Lib.HilbertModularForms.Geometry.Classical.X1
