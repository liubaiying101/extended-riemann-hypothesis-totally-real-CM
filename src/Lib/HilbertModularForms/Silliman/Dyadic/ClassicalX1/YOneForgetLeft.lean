module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.BaseHelpers
import Lib.HilbertModularForms.Geometry.Classical.X1.YOnePullbackHelpers
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison

/-!
# Finiteness and Étaleness of `Y₁(5 * M')_B ⟶ Y₁(M')_B`

Proves `isFinite_and_etale_yOneForgetLeft`: when `5 * M'` is invertible on `B` and `4 ≤ M'`,
`yOneForgetLeft B hM'4 : (EllObj.yOne B (5 * M')).base ⟶ (EllObj.yOne B M').base` is finite and
étale.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- `yOneForgetLeft B hM'4 : Y₁(5 * M')_B ⟶ Y₁(M')_B` is finite and étale when `5` and `M'` are
invertible on `B`. -/
theorem isFinite_and_etale_yOneForgetLeft (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M')
    (hres5 : ∀ b : B, ((5 : ℕ) : B.residueField b) ≠ 0)
    (hresM' : ∀ b : B, (M' : B.residueField b) ≠ 0) :
    let : NeZero (5 * M') := neZero_five_mul M'
    IsFinite (yOneForgetLeft B hM'4) ∧ Etale (yOneForgetLeft B hM'4) := by
  let : NeZero (5 * M') := neZero_five_mul M'
  let X₅ := EllObj.yOne B (5 * M')
  let X := EllObj.yOne B M'
  let kL := yOneForgetLeftObj B hM'4
  have hkL_pb : EllipticCurveGeom.pointsPullback (kL ≫ EllObj.yOneι B M').isPullback
      (kL ≫ EllObj.yOneι B M').zero_total (EllObj.universalTatePoint B) =
      EllObj.yOnePoint (B := B) (N := 5 * M') ^ 5 :=
    yOneForgetLeftObj_pullback B hM'4
  let Z : Over X.base := X.curve.exactOrderScheme (5 * M')
  let hresX_5 : ∀ s : X.base, ((5 : ℕ) : X.base.residueField s) ≠ 0 :=
    residueField_natCast_ne_zero B X.structureMap hres5
  let hresX_M' : ∀ s : X.base, (M' : X.base.residueField s) ≠ 0 :=
    residueField_natCast_ne_zero B X.structureMap hresM'
  have hresX_5M' : ∀ s : X.base, ((5 * M' : ℕ) : X.base.residueField s) ≠ 0 := fun s ↦ by
    push_cast; exact mul_ne_zero (hresX_5 s) (hresX_M' s)
  have hZ_fin : IsFinite Z.hom := EllipticCurveGeom.isFinite_exactOrderScheme_hom X.curve (5 * M')
  have hZ_et : Etale Z.hom := EllipticCurveGeom.etale_exactOrderScheme_hom X.curve (5 * M') hresX_5M'
  let eZ := baseChangeOverIso X Z
  let E_Z := X.baseChangeFunctor.obj Z
  let hZ_hom := X.baseChangeFunctorHom Z
  let P_Z_sub := (X.curve.exactOrderPointsEquivOfIsPullback (5 * M')
    hZ_hom.isPullback hZ_hom.zero_total).symm eZ.hom
  let P_Z := P_Z_sub.val
  let hresE_Z_5M' : ∀ s : E_Z.base, ((5 * M' : ℕ) : E_Z.base.residueField s) ≠ 0 :=
    residueField_natCast_ne_zero B (hZ_hom.base ≫ X.structureMap) (fun b ↦ by
      rw [Nat.cast_mul]; exact mul_ne_zero (hres5 b) (hresM' b))
  have hP_Z_ord : E_Z.curve.IsOfNaiveExactOrder P_Z (5 * M') :=
    isOfExactOrder_to_naive hresE_Z_5M' P_Z_sub.property
  let Q₁ : 𝟙_ (Over E_Z.base) ⟶ Over.mk E_Z.curve.structureMap := P_Z ^ 5
  let Q₂ : 𝟙_ (Over E_Z.base) ⟶ Over.mk E_Z.curve.structureMap :=
    EllipticCurveGeom.pointsPullback hZ_hom.isPullback hZ_hom.zero_total EllObj.yOnePoint
  have hQ₁_ord : E_Z.curve.IsOfNaiveExactOrder Q₁ M' := by
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hP_Z_ord ⊢
    refine ⟨by rw [← pow_mul]; exact hP_Z_ord.1, fun k hk0 hkM ↦ ?_⟩
    rw [← pow_mul]; exact hP_Z_ord.2 (5 * k) (by positivity) (by omega)
  have hQ₂_ord : E_Z.curve.IsOfNaiveExactOrder Q₂ M' :=
    isOfNaiveExactOrder_pointsPullback_self hZ_hom.isPullback hZ_hom.zero_total
      EllObj.isOfNaiveExactOrder_yOnePoint
  let hresZ_M' : ∀ s : E_Z.base, (M' : E_Z.base.residueField s) ≠ 0 :=
    residueField_natCast_ne_zero B (hZ_hom.base ≫ X.structureMap) hresM'
  let q₁ : Over.mk hZ_hom.base ⟶ X.curve.exactOrderScheme M' :=
    X.curve.exactOrderPointsEquivOfIsPullback M'
      hZ_hom.isPullback hZ_hom.zero_total ⟨Q₁, hQ₁_ord.isOfExactOrder hresZ_M'⟩
  let q₂ : Over.mk hZ_hom.base ⟶ X.curve.exactOrderScheme M' :=
    X.curve.exactOrderPointsEquivOfIsPullback M'
      hZ_hom.isPullback hZ_hom.zero_total ⟨Q₂, hQ₂_ord.isOfExactOrder hresZ_M'⟩
  let f₁ : Z ⟶ X.curve.exactOrderScheme M' := eZ.inv ≫ q₁
  let f₂ : Z ⟶ X.curve.exactOrderScheme M' := eZ.inv ≫ q₂
  have hf₁_ι : f₁ ≫ X.curve.exactOrderSchemeι M' = X.baseChangePointsEquiv Z Q₁ := by
    ext1; simp only [Over.comp_left, f₁, Category.assoc, EllipticCurveGeom.exactOrderSchemeι_left,
      EllObj.baseChangePointsEquiv_apply_left]
    rw [X.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp]; rfl
  have hf₂_ι : f₂ ≫ X.curve.exactOrderSchemeι M' = X.baseChangePointsEquiv Z Q₂ := by
    ext1; simp only [Over.comp_left, f₂, Category.assoc, EllipticCurveGeom.exactOrderSchemeι_left,
      EllObj.baseChangePointsEquiv_apply_left]
    rw [X.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp]; rfl
  let Eq : Over X.base := Limits.equalizer f₁ f₂
  let ιEq : Eq.left ⟶ Z.left := (Limits.equalizer.ι f₁ f₂).left
  have hιEq_mono : Mono ιEq := by
    have : Mono (Limits.equalizer.ι f₁ f₂) := inferInstance
    exact Over.mono_left_of_mono _
  have hEq_pb : IsPullback (ιEq ≫ f₁.left) ιEq
      (Limits.pullback.diagonal (X.curve.exactOrderScheme M').hom)
      (Limits.pullback.lift f₁.left f₂.left (f₁.w.trans f₂.w.symm)) := by
    refine IsPullback.of_isLimit' ?_ ?_
    · refine ⟨Limits.pullback.hom_ext (by simp [Limits.pullback.diagonal_fst]) ?_⟩
      simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.diagonal_snd,
        Category.comp_id]
      exact congrArg Over.Hom.left (Limits.equalizer.condition f₁ f₂)
    · let diagMap := Limits.pullback.lift f₁.left f₂.left (f₁.w.trans f₂.w.symm)
      let sHom (s : Limits.PullbackCone (Limits.pullback.diagonal (X.curve.exactOrderScheme M').hom)
          diagMap) : Over.mk (s.snd ≫ Z.hom) ⟶ Z := Over.homMk s.snd rfl
      have hs_f : ∀ s, sHom s ≫ f₁ = sHom s ≫ f₂ := fun s ↦ by
        have h1 := congrArg (· ≫ Limits.pullback.fst _ _) s.condition
        have h2 := congrArg (· ≫ Limits.pullback.snd _ _) s.condition
        simp only [diagMap, Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
          Limits.pullback.lift_fst, Limits.pullback.diagonal_snd,
          Limits.pullback.lift_snd] at h1 h2
        exact Over.OverMorphism.ext (h1.symm.trans h2)
      refine Limits.PullbackCone.IsLimit.mk _
        (fun s ↦ (Limits.equalizer.lift (sHom s) (hs_f s)).left) ?_ ?_ ?_
      · intro s
        have h1 := congrArg (· ≫ Limits.pullback.fst _ _) s.condition
        simp only [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
          Limits.pullback.lift_fst] at h1
        have h2 := congrArg (· ≫ f₁.left)
          (congrArg Over.Hom.left (Limits.equalizer.lift_ι (sHom s) (hs_f s)))
        exact (Category.assoc _ _ _).symm.trans (h2.trans h1.symm)
      · intro s; exact congrArg Over.Hom.left (Limits.equalizer.lift_ι (sHom s) (hs_f s))
      · intro s m _ hm2; rw [← cancel_mono ιEq]
        exact hm2.trans (congrArg Over.Hom.left (Limits.equalizer.lift_ι (sHom s) (hs_f s))).symm
  have hEq_fin : IsFinite Eq.hom := by
    have : IsSeparated (X.curve.exactOrderScheme M').hom := inferInstance
    have : IsClosedImmersion (Limits.pullback.diagonal (X.curve.exactOrderScheme M').hom) :=
      inferInstance
    have : IsClosedImmersion ιEq := MorphismProperty.of_isPullback hEq_pb inferInstance
    rw [show Eq.hom = ιEq ≫ Z.hom from (Limits.equalizer.ι f₁ f₂).w.symm]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hZ_fin
  have hEq_et : Etale Eq.hom := by
    have : Etale (X.curve.exactOrderScheme M').hom :=
      EllipticCurveGeom.etale_exactOrderScheme_hom X.curve M' hresX_M'
    have : Etale (Limits.pullback.diagonal (X.curve.exactOrderScheme M').hom) := inferInstance
    have : Etale ιEq := MorphismProperty.of_isPullback hEq_pb inferInstance
    rw [show Eq.hom = ιEq ≫ Z.hom from (Limits.equalizer.ι f₁ f₂).w.symm]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hZ_et
  let E_Eq := X.baseChangeFunctor.obj Eq
  let hι_hom := X.baseChangeFunctor.map (Limits.equalizer.ι f₁ f₂)
  let Q_Eq := EllipticCurveGeom.pointsPullback hι_hom.isPullback hι_hom.zero_total P_Z
  have hQ_Eq_ord : E_Eq.curve.IsOfNaiveExactOrder Q_Eq (5 * M') :=
    isOfNaiveExactOrder_pointsPullback_self hι_hom.isPullback hι_hom.zero_total hP_Z_ord
  let k_Eq : E_Eq ⟶ X₅ :=
    Classical.choose (EllObj.existsUnique_hom_yOne (B := B) (N := 5 * M') (by omega) hQ_Eq_ord)
  have hk_Eq_pt : EllipticCurveGeom.pointsPullback (k_Eq ≫ EllObj.yOneι B (5 * M')).isPullback
      (k_Eq ≫ EllObj.yOneι B (5 * M')).zero_total (EllObj.universalTatePoint B) = Q_Eq :=
    (Classical.choose_spec
      (EllObj.existsUnique_hom_yOne (B := B) (N := 5 * M') (by omega) hQ_Eq_ord)).1
  have hk_Eq_over : k_Eq ≫ kL = X.baseChangeFunctorHom Eq := by
    refine (EllObj.existsUnique_hom_yOne (B := B) (N := M') hM'4
      (isOfNaiveExactOrder_pointsPullback_self hι_hom.isPullback hι_hom.zero_total hQ₁_ord)).unique ?_ ?_
    · rw [Category.assoc, EllipticCurveGeom.pointsPullback_comp
        (kL ≫ EllObj.yOneι B M').isPullback (kL ≫ EllObj.yOneι B M').zero_total
        k_Eq.isPullback k_Eq.zero_total (EllObj.universalTatePoint B),
        hkL_pb, (EllipticCurveGeom.pointsPullback k_Eq.isPullback k_Eq.zero_total).map_pow,
        pointsPullback_yOneι_eq_yOnePoint B (by omega : 4 ≤ 5 * M') k_Eq, hk_Eq_pt]
      exact ((EllipticCurveGeom.pointsPullback hι_hom.isPullback hι_hom.zero_total).map_pow P_Z 5).symm
    · have hιf : Limits.equalizer.ι f₁ f₂ ≫ f₁ ≫ X.curve.exactOrderSchemeι M' =
          Limits.equalizer.ι f₁ f₂ ≫ f₂ ≫ X.curve.exactOrderSchemeι M' := by
        simpa only [Category.assoc] using
          congrArg (· ≫ X.curve.exactOrderSchemeι M') (Limits.equalizer.condition f₁ f₂)
      rw [hf₁_ι, hf₂_ι] at hιf
      have hEq_eq : EllipticCurveGeom.pointsPullback hι_hom.isPullback hι_hom.zero_total Q₁ =
          EllipticCurveGeom.pointsPullback hι_hom.isPullback hι_hom.zero_total Q₂ := by
        apply (X.baseChangePointsEquiv Eq).injective
        rw [baseChangePointsEquiv_pullback_map X (Limits.equalizer.ι f₁ f₂) Q₁,
          baseChangePointsEquiv_pullback_map X (Limits.equalizer.ι f₁ f₂) Q₂]
        exact hιf
      rw [hEq_eq, ← EllipticCurveGeom.pointsPullback_comp
        (X.baseChangeFunctorHom Z).isPullback (X.baseChangeFunctorHom Z).zero_total
        hι_hom.isPullback hι_hom.zero_total EllObj.yOnePoint,
        ← pointsPullback_yOneι_eq_yOnePoint B hM'4 (X.baseChangeFunctorHom Eq)]
      exact pointsPullback_eq_of_hom_eq (baseChangeFunctor_map_comp_hom X _).symm
        (EllObj.yOnePoint (B := B) (N := M'))
  obtain ⟨eX, heX_comp, heX_base⟩ := ellObj_iso_baseChange_of_hom kL
  let T_X : Over X.base := Over.mk kL.base
  let P_T := EllipticCurveGeom.pointsPullback eX.inv.isPullback eX.inv.zero_total
    (EllObj.yOnePoint (B := B) (N := 5 * M'))
  have hPT_ord : (X.baseChangeFunctor.obj T_X).curve.IsOfNaiveExactOrder P_T (5 * M') :=
    isOfNaiveExactOrder_pointsPullback_self _ _ EllObj.isOfNaiveExactOrder_yOnePoint
  have hresX₅_5M' := residueField_natCast_ne_zero B
    ((X.baseChangeFunctorHom T_X).base ≫ X.structureMap) (fun b ↦ by
      rw [Nat.cast_mul]; exact mul_ne_zero (hres5 b) (hresM' b))
  let eTX := baseChangeOverIso X T_X
  let a_Z : T_X ⟶ Z := eTX.inv ≫ X.curve.exactOrderPointsEquivOfIsPullback (5 * M')
    (X.baseChangeFunctorHom T_X).isPullback (X.baseChangeFunctorHom T_X).zero_total
    ⟨P_T, hPT_ord.isOfExactOrder hresX₅_5M'⟩
  let ha_hom := X.baseChangeFunctor.map a_Z
  have hP_Z_L : P_Z.left ≫ (X.baseChangeFunctorHom Z).total =
      (X.curve.exactOrderLocus (5 * M')).subschemeι := by
    have h1 := X.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := 5 * M')
      (T := Over.mk (X.baseChangeFunctorHom Z).base)
      hZ_hom.isPullback hZ_hom.zero_total P_Z_sub
    have hid := (X.curve.exactOrderPointsEquivOfIsPullback (5 * M')
      hZ_hom.isPullback hZ_hom.zero_total).apply_symm_apply eZ.hom
    rw [hid] at h1
    change eZ.hom.left ≫ (X.curve.exactOrderLocus (5 * M')).subschemeι = _ at h1
    exact ((Category.id_comp _).symm.trans h1).symm
  have ha_Z_pb : EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total P_Z = P_T := by
    apply (X.baseChangePointsEquiv T_X).injective
    rw [baseChangePointsEquiv_pullback_map X a_Z P_Z]
    have h2 := X.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := 5 * M')
      (T := Over.mk (X.baseChangeFunctorHom T_X).base)
      (X.baseChangeFunctorHom T_X).isPullback (X.baseChangeFunctorHom T_X).zero_total
      ⟨P_T, hPT_ord.isOfExactOrder (fun s ↦ by simpa using hresX₅_5M' s)⟩
    ext1
    simp only [Over.comp_left, EllObj.baseChangePointsEquiv_apply_left, a_Z, Category.assoc]
    rw [hP_Z_L, h2, EllObj.baseChangeFunctorHom_total]
    rfl
  have ha_Z_eq : a_Z ≫ f₁ = a_Z ≫ f₂ := by
    rw [← cancel_mono (X.curve.exactOrderSchemeι M')]
    simp only [Category.assoc, hf₁_ι, hf₂_ι]
    rw [← baseChangePointsEquiv_pullback_map X a_Z Q₁,
      ← baseChangePointsEquiv_pullback_map X a_Z Q₂]
    congr 1
    have hL : EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total Q₁ = P_T ^ 5 := by
      rw [show Q₁ = P_Z ^ 5 from rfl,
        (EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total).map_pow, ha_Z_pb]
    have hR : EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total Q₂ =
        EllipticCurveGeom.pointsPullback
          (X.baseChangeFunctorHom T_X).isPullback (X.baseChangeFunctorHom T_X).zero_total
          EllObj.yOnePoint := by
      rw [← EllipticCurveGeom.pointsPullback_comp hZ_hom.isPullback hZ_hom.zero_total
        ha_hom.isPullback ha_hom.zero_total EllObj.yOnePoint]
      exact pointsPullback_eq_of_hom_eq (baseChangeFunctor_map_comp_hom X a_Z) _
    rw [hL, hR]
    dsimp [P_T]
    rw [← (EllipticCurveGeom.pointsPullback eX.inv.isPullback eX.inv.zero_total).map_pow,
      ← hkL_pb,
      ← EllipticCurveGeom.pointsPullback_comp (kL ≫ EllObj.yOneι B M').isPullback
        (kL ≫ EllObj.yOneι B M').zero_total eX.inv.isPullback eX.inv.zero_total _,
      pointsPullback_yOneι_eq_yOnePoint B hM'4 (X.baseChangeFunctorHom T_X)]
    have hcomp_eq : eX.inv ≫ kL ≫ EllObj.yOneι B M' =
        (X.baseChangeFunctorHom T_X) ≫ EllObj.yOneι B M' := by
      rw [← Category.assoc, (Iso.inv_comp_eq eX).mpr heX_comp.symm]
    exact pointsPullback_eq_of_hom_eq hcomp_eq _
  let to_Eq : T_X ⟶ Eq := Limits.equalizer.lift a_Z ha_Z_eq
  have hcomp₁ : to_Eq.left ≫ k_Eq.base = 𝟙 X₅.base := by
    let g_id : X₅ ⟶ X₅ := eX.hom ≫ X.baseChangeFunctor.map to_Eq ≫ k_Eq
    have hg_eq : g_id = 𝟙 X₅ := by
      refine (EllObj.existsUnique_hom_yOne (B := B) (N := 5 * M') (by omega)
        EllObj.isOfNaiveExactOrder_yOnePoint).unique ?_
        ((pointsPullback_yOneι_eq_yOnePoint B (by omega) (𝟙 X₅)).symm.trans
          (by rw [EllipticCurveGeom.pointsPullback_id]))
      have hg_eq' : g_id ≫ EllObj.yOneι B (5 * M') =
          (eX.hom ≫ X.baseChangeFunctor.map to_Eq) ≫ (k_Eq ≫ EllObj.yOneι B (5 * M')) := by
        simp [g_id, Category.assoc]
      rw [pointsPullback_eq_of_hom_eq hg_eq' _,
        EllipticCurveGeom.pointsPullback_comp (k_Eq ≫ EllObj.yOneι B (5 * M')).isPullback
          (k_Eq ≫ EllObj.yOneι B (5 * M')).zero_total
          (eX.hom ≫ X.baseChangeFunctor.map to_Eq).isPullback
          (eX.hom ≫ X.baseChangeFunctor.map to_Eq).zero_total _, hk_Eq_pt,
        EllipticCurveGeom.pointsPullback_comp (X.baseChangeFunctor.map to_Eq).isPullback
          (X.baseChangeFunctor.map to_Eq).zero_total eX.hom.isPullback eX.hom.zero_total _]
      have hto : X.baseChangeFunctor.map to_Eq ≫ hι_hom = ha_hom := by
        simp [hι_hom, ha_hom, ← Functor.map_comp, to_Eq]
      have hQ_to : EllipticCurveGeom.pointsPullback
          (X.baseChangeFunctor.map to_Eq).isPullback
          (X.baseChangeFunctor.map to_Eq).zero_total Q_Eq = P_T := by
        rw [← ha_Z_pb, ← EllipticCurveGeom.pointsPullback_comp hι_hom.isPullback hι_hom.zero_total
          (X.baseChangeFunctor.map to_Eq).isPullback (X.baseChangeFunctor.map to_Eq).zero_total]
        exact pointsPullback_eq_of_hom_eq hto P_Z
      rw [hQ_to, ← EllipticCurveGeom.pointsPullback_comp eX.inv.isPullback eX.inv.zero_total
        eX.hom.isPullback eX.hom.zero_total]
      exact (pointsPullback_eq_of_hom_eq eX.hom_inv_id EllObj.yOnePoint).trans
        (EllipticCurveGeom.pointsPullback_id EllObj.yOnePoint)
    have hb := congrArg EllObj.Hom.base hg_eq
    have h1 : g_id.base = (𝟙 X₅.base : X₅.base ⟶ T_X.left) ≫ to_Eq.left ≫ k_Eq.base := by
      change eX.hom.base ≫ (X.baseChangeFunctor.map to_Eq).base ≫ k_Eq.base = _
      rw [heX_base, EllObj.baseChangeFunctor_map_base]
      rfl
    rw [h1] at hb
    exact (Category.id_comp _).symm.trans (hb.trans (EllObj.id_base X₅))
  let kb : Eq.left ⟶ X₅.base :=
    eqToHom (EllObj.baseChangeFunctor_obj_base X Eq).symm ≫ k_Eq.base
  have hk_b' : kb ≫ kL.base = Eq.hom := by
    have hb : k_Eq.base ≫ kL.base = (X.baseChangeFunctorHom Eq).base :=
      congrArg EllObj.Hom.base hk_Eq_over
    dsimp only [kb]
    rw [Category.assoc, hb]
    erw [EllObj.baseChangeFunctorHom_base, eqToHom_refl, Category.id_comp]
  have hcomp₁' : to_Eq.left ≫ kb = 𝟙 X₅.base := by
    rw [show to_Eq.left ≫ kb = to_Eq.left ≫ k_Eq.base from rfl]; exact hcomp₁
  have hcomp₂ : kb ≫ to_Eq.left = 𝟙 Eq.left := by
    rw [← cancel_mono ιEq]
    have hEqOver : (Over.homMk kb hk_b' : Eq ⟶ T_X) ≫ a_Z = Limits.equalizer.ι f₁ f₂ := by
      rw [← cancel_mono (X.curve.exactOrderSchemeι (5 * M'))]
      ext1
      simp only [Over.comp_left, Over.homMk_left, a_Z, Category.assoc,
        EllipticCurveGeom.exactOrderSchemeι_left]
      have h2 := X.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := 5 * M')
        (T := Over.mk (X.baseChangeFunctorHom T_X).base)
        (X.baseChangeFunctorHom T_X).isPullback (X.baseChangeFunctorHom T_X).zero_total
        ⟨P_T, hPT_ord.isOfExactOrder hresX₅_5M'⟩
      have heTXl_comp : eTX.inv.left ≫ P_T.left ≫ (X.baseChangeFunctorHom T_X).total =
          P_T.left ≫ (X.baseChangeFunctorHom T_X).total := rfl
      rw [h2, heTXl_comp]
      have heqv : eX.inv ≫ kL = X.baseChangeFunctorHom T_X := by rw [Iso.inv_comp_eq, heX_comp]
      rw [← heqv]
      have hP_T_L := EllipticCurveGeom.pointsPullback_left_comp eX.inv.isPullback
        eX.inv.zero_total (EllObj.yOnePoint (B := B) (N := 5 * M'))
      have hk_Eq_pt' : EllipticCurveGeom.pointsPullback k_Eq.isPullback k_Eq.zero_total
          EllObj.yOnePoint = Q_Eq := by
        rw [pointsPullback_yOneι_eq_yOnePoint B (by omega : 4 ≤ 5 * M') k_Eq, hk_Eq_pt]
      have hk_Eq_L := EllipticCurveGeom.pointsPullback_left_comp k_Eq.isPullback
        k_Eq.zero_total (EllObj.yOnePoint (B := B) (N := 5 * M'))
      rw [hk_Eq_pt'] at hk_Eq_L
      have heX_inv_b : eX.inv.base = (𝟙 X₅.base : T_X.left ⟶ X₅.base) := by
        have hb' := congrArg EllObj.Hom.base eX.inv_hom_id
        change eX.inv.base ≫ eX.hom.base = 𝟙 _ at hb'
        rw [heX_base] at hb'
        erw [Category.comp_id] at hb'
        exact hb'
      have hpt_eq : P_T.left ≫ (eX.inv ≫ kL).total =
          ((eX.inv.base : (X.baseChangeFunctor.obj T_X).base ⟶ X₅.base) ≫
            (EllObj.yOnePoint (B := B) (N := 5 * M')).left) ≫ kL.total := by
        change P_T.left ≫ eX.inv.total ≫ kL.total = _
        rw [← Category.assoc, hP_T_L]
      rw [hpt_eq]; erw [heX_inv_b, Category.id_comp]
      change kb ≫ (EllObj.yOnePoint (B := B) (N := 5 * M')).left ≫ kL.total = _
      have hke : kb ≫ (EllObj.yOnePoint (B := B) (N := 5 * M')).left = Q_Eq.left ≫ k_Eq.total := by
        rw [show kb ≫ (EllObj.yOnePoint (B := B) (N := 5 * M')).left =
          k_Eq.base ≫ (EllObj.yOnePoint (B := B) (N := 5 * M')).left from rfl]
        exact hk_Eq_L.symm
      have hktot : k_Eq.total ≫ kL.total = (X.baseChangeFunctorHom Eq).total :=
        congrArg EllObj.Hom.total hk_Eq_over
      have htot := congrArg EllObj.Hom.total (baseChangeFunctor_map_comp_hom X (Limits.equalizer.ι f₁ f₂))
      have hassoc : kb ≫ (EllObj.yOnePoint (B := B) (N := 5 * M')).left ≫ kL.total =
          (kb ≫ (EllObj.yOnePoint (B := B) (N := 5 * M')).left) ≫ kL.total :=
        (Category.assoc _ _ _).symm
      rw [hassoc, hke]
      erw [Category.assoc, hktot, ← htot, ← Category.assoc,
        EllipticCurveGeom.pointsPullback_left_comp hι_hom.isPullback hι_hom.zero_total P_Z,
        Category.assoc, hP_Z_L]
      rfl
    have hto_l : to_Eq.left ≫ ιEq = a_Z.left :=
      congrArg Over.Hom.left (Limits.equalizer.lift_ι a_Z ha_Z_eq)
    rw [Category.assoc, hto_l]
    exact congrArg Over.Hom.left hEqOver
  let k_iso : Eq.left ≅ X₅.base := ⟨kb, to_Eq.left, hcomp₂, hcomp₁'⟩
  have : IsIso k_iso.inv := Iso.isIso_inv k_iso
  have hfac : yOneForgetLeft B hM'4 = k_iso.inv ≫ Eq.hom := by
    rw [Iso.eq_inv_comp]; exact hk_b'
  rw [hfac]
  exact ⟨MorphismProperty.comp_mem _ _ _ inferInstance hEq_fin,
    MorphismProperty.comp_mem _ _ _ inferInstance hEq_et⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
