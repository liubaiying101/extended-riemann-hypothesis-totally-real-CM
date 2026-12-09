module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import Lib.HilbertModularForms.Geometry.Classical.X1.YOnePullbackHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison

/-!
# Finite Étale Forgetful Cover `Y₁(M')_B ⟶ Y₁(5)_B`

For `5 ∣ M'` and a base scheme `B` on which `M'` is invertible, constructs
`yOneForgetFive : (EllObj.yOne B M').base ⟶ (EllObj.yOne B 5).base` over `B`
(`P ↦ P ^ (M' / 5)`) and proves it is both `IsFinite` and `Etale` by realizing
`Y₁(M')_B` as a clopen subscheme inside the finite étale `M'`-exact-order locus
on the universal curve over `Y₁(5)_B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti
  TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma isOfNaiveExactOrder_pow_div_five {S : Scheme.{0}} {E : EllipticCurveGeom S}
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M')
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : E.IsOfNaiveExactOrder P M') :
    E.IsOfNaiveExactOrder (P ^ (M' / 5)) 5 := by
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hP ⊢
  refine ⟨?_, fun k hk0 hk5 ↦ ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel h5M, hP.1]
  · rw [← pow_mul]
    have hm_pos : 0 < M' / 5 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') h5M) (by omega)
    have hmul_lt : (M' / 5) * k < M' := by
      have : (M' / 5) * k < (M' / 5) * 5 := Nat.mul_lt_mul_of_pos_left hk5 hm_pos
      rwa [Nat.div_mul_cancel h5M] at this
    exact hP.2 ((M' / 5) * k) (Nat.mul_pos hm_pos hk0) hmul_lt

lemma existsUnique_yOneForgetFiveObj (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    ∃! k : EllObj.yOne B M' ⟶ EllObj.yOne B 5,
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B 5).isPullback
        (k ≫ EllObj.yOneι B 5).zero_total (EllObj.universalTatePoint B) =
        (EllObj.yOnePoint (B := B) (N := M')) ^ (M' / 5) :=
  EllObj.existsUnique_hom_yOne (B := B) (N := 5) (by omega)
    (isOfNaiveExactOrder_pow_div_five h5M EllObj.isOfNaiveExactOrder_yOnePoint)

/-- Canonical forgetful morphism `Y₁(M')_B ⟶ Y₁(5)_B` sending `P ↦ P ^ (M' / 5)` when `5 ∣ M'`. -/
def yOneForgetFiveObj (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    EllObj.yOne B M' ⟶ EllObj.yOne B 5 :=
  Classical.choose (existsUnique_yOneForgetFiveObj B h5M)

lemma yOneForgetFiveObj_pullback (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    EllipticCurveGeom.pointsPullback (yOneForgetFiveObj B h5M ≫ EllObj.yOneι B 5).isPullback
      (yOneForgetFiveObj B h5M ≫ EllObj.yOneι B 5).zero_total (EllObj.universalTatePoint B) =
      (EllObj.yOnePoint (B := B) (N := M')) ^ (M' / 5) :=
  (Classical.choose_spec (existsUnique_yOneForgetFiveObj B h5M)).1

/-- Underlying base morphism `Y₁(M')_B ⟶ Y₁(5)_B`. -/
abbrev yOneForgetFive (B : Scheme.{0}) {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') :
    (EllObj.yOne B M').base ⟶ (EllObj.yOne B 5).base :=
  (yOneForgetFiveObj B h5M).base

/-- `yOneForgetFive B h5M` is finite and étale whenever `M'` is invertible on `B`. -/
theorem isFinite_and_etale_yOneForgetFive (B : Scheme.{0}) {M' : ℕ} [NeZero M']
    (h5M : 5 ∣ M') (hM' : ∀ b : B, ((M' : ℕ) : B.residueField b) ≠ 0) :
    IsFinite (yOneForgetFive B h5M) ∧ Etale (yOneForgetFive B h5M) := by
  have hM'4 : 4 ≤ M' := by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega
  let X₅ := EllObj.yOne B 5
  let X := EllObj.yOne B M'
  let k₅ := yOneForgetFiveObj B h5M
  have h5res := residueField_five_ne_zero h5M hM'
  have hresX₅_5 := residueField_nat_ne_zero_of_hom X₅.structureMap h5res
  have hresX₅_M' := residueField_nat_ne_zero_of_hom X₅.structureMap hM'
  let Z : Over X₅.base := X₅.curve.exactOrderScheme M'
  have hZ_fin : IsFinite Z.hom := EllipticCurveGeom.isFinite_exactOrderScheme_hom X₅.curve M'
  have hZ_et : Etale Z.hom := EllipticCurveGeom.etale_exactOrderScheme_hom X₅.curve M' hresX₅_M'
  have hresZ_5 := residueField_nat_ne_zero_of_hom ((X₅.baseChangeFunctorHom Z).base ≫ X₅.structureMap) h5res
  have hresZ_M' := residueField_nat_ne_zero_of_hom ((X₅.baseChangeFunctorHom Z).base ≫ X₅.structureMap) hM'
  let eZ := baseChangeOverIso X₅ Z
  let P_Z_sub := (X₅.curve.exactOrderPointsEquivOfIsPullback M'
    (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total).symm eZ.hom
  let P_Z := P_Z_sub.val
  have hP_Z_ord : (X₅.baseChangeFunctor.obj Z).curve.IsOfNaiveExactOrder P_Z M' :=
    isOfExactOrder_to_naive hresZ_M' P_Z_sub.property
  let Q₁ := P_Z ^ (M' / 5)
  let Q₂ := EllipticCurveGeom.pointsPullback
    (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total EllObj.yOnePoint
  have hQ₁_ord : (X₅.baseChangeFunctor.obj Z).curve.IsOfNaiveExactOrder Q₁ 5 :=
    isOfNaiveExactOrder_pow_div_five h5M hP_Z_ord
  have hQ₂_ord : (X₅.baseChangeFunctor.obj Z).curve.IsOfNaiveExactOrder Q₂ 5 :=
    isOfNaiveExactOrder_pointsPullback_self _ _ EllObj.isOfNaiveExactOrder_yOnePoint
  let f₁ : Z ⟶ Over.mk X₅.curve.structureMap := X₅.baseChangePointsEquiv Z Q₁
  let f₂ : Z ⟶ Over.mk X₅.curve.structureMap := X₅.baseChangePointsEquiv Z Q₂
  let Eq : Over X₅.base := Limits.equalizer f₁ f₂
  let ιEq : Eq.left ⟶ Z.left := (Limits.equalizer.ι f₁ f₂).left
  have : IsSeparated (Over.mk X₅.curve.structureMap).hom :=
    inferInstanceAs (IsSeparated X₅.curve.structureMap)
  have hι_cl : IsClosedImmersion ιEq := isClosedImmersion_equalizer_ι_left f₁ f₂
  have hι_op : IsOpenImmersion ιEq := by
    let E₅ := X₅.curve.exactOrderScheme 5
    have hE₅_et : Etale E₅.hom := EllipticCurveGeom.etale_exactOrderScheme_hom X₅.curve 5 hresX₅_5
    have : IsOpenImmersion (Limits.pullback.diagonal E₅.hom) :=
      FormallyUnramified.isOpenImmersion_diagonal E₅.hom
    let qOf (Q : _) (hQ : (X₅.baseChangeFunctor.obj Z).curve.IsOfExactOrder Q 5) : Z ⟶ E₅ :=
      eZ.inv ≫ X₅.curve.exactOrderPointsEquivOfIsPullback 5
        (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total ⟨Q, hQ⟩
    have hqOf (Q : _) (hQ : _) :
        qOf Q hQ ≫ X₅.curve.exactOrderSchemeι 5 = X₅.baseChangePointsEquiv Z Q := by
      ext1
      have h1 := X₅.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := 5)
        (T := Over.mk (X₅.baseChangeFunctorHom Z).base)
        (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total ⟨Q, hQ⟩
      simp only [qOf, Over.comp_left, EllipticCurveGeom.exactOrderSchemeι_left,
        EllObj.baseChangePointsEquiv_apply_left, Category.assoc]
      rw [h1, EllObj.baseChangeFunctorHom_total]; rfl
    let q₁ := qOf Q₁ (hQ₁_ord.isOfExactOrder hresZ_5)
    let q₂ := qOf Q₂ (hQ₂_ord.isOfExactOrder hresZ_5)
    have hq₁ : q₁ ≫ X₅.curve.exactOrderSchemeι 5 = f₁ := hqOf Q₁ _
    have hq₂ : q₂ ≫ X₅.curve.exactOrderSchemeι 5 = f₂ := hqOf Q₂ _
    let diagMap : Z.left ⟶ Limits.pullback E₅.hom E₅.hom :=
      Limits.pullback.lift q₁.left q₂.left (q₁.w.trans q₂.w.symm)
    have hpb : IsPullback (ιEq ≫ q₁.left) ιEq (Limits.pullback.diagonal E₅.hom) diagMap := by
      refine IsPullback.of_isLimit' ?_ ?_
      · have hcomp : Limits.equalizer.ι f₁ f₂ ≫ q₁ = Limits.equalizer.ι f₁ f₂ ≫ q₂ := by
          rw [← cancel_mono (X₅.curve.exactOrderSchemeι 5)]
          have hcond : Limits.equalizer.ι f₁ f₂ ≫ (q₁ ≫ X₅.curve.exactOrderSchemeι 5) =
              Limits.equalizer.ι f₁ f₂ ≫ (q₂ ≫ X₅.curve.exactOrderSchemeι 5) := by
            rw [hq₁, hq₂]; exact Limits.equalizer.condition f₁ f₂
          simpa only [Category.assoc] using hcond
        refine ⟨Limits.pullback.hom_ext ?_ ?_⟩
        · simp [diagMap, Limits.pullback.diagonal_fst]
        · simp only [diagMap, Category.assoc, Limits.pullback.lift_snd,
            Limits.pullback.diagonal_snd, Category.comp_id]
          exact congrArg Over.Hom.left hcomp
      · let sHom (s : Limits.PullbackCone (Limits.pullback.diagonal E₅.hom) diagMap) :
            Over.mk (s.snd ≫ Z.hom) ⟶ Z := Over.homMk s.snd rfl
        have hs_f : ∀ s, sHom s ≫ f₁ = sHom s ≫ f₂ := by
          intro s
          have h1 := congrArg (· ≫ Limits.pullback.fst E₅.hom E₅.hom) s.condition
          have h2 := congrArg (· ≫ Limits.pullback.snd E₅.hom E₅.hom) s.condition
          simp only [diagMap, Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
            Limits.pullback.lift_fst, Limits.pullback.diagonal_snd,
            Limits.pullback.lift_snd] at h1 h2
          rw [← hq₁, ← hq₂, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ X₅.curve.exactOrderSchemeι 5)
            (Over.OverMorphism.ext (show (sHom s ≫ q₁).left = (sHom s ≫ q₂).left from
              h1.symm.trans h2))
        refine Limits.PullbackCone.IsLimit.mk _
          (fun s ↦ (Limits.equalizer.lift (sHom s) (hs_f s)).left) ?_ ?_ ?_
        · intro s
          have h1 := congrArg (· ≫ Limits.pullback.fst E₅.hom E₅.hom) s.condition
          simp only [diagMap, Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
            Limits.pullback.lift_fst] at h1
          have h2 := congrArg (· ≫ q₁.left)
            (congrArg Over.Hom.left (Limits.equalizer.lift_ι (sHom s) (hs_f s)))
          exact (Category.assoc _ _ _).symm.trans (h2.trans h1.symm)
        · intro s; exact congrArg Over.Hom.left (Limits.equalizer.lift_ι (sHom s) (hs_f s))
        · intro s m _ hm2; rw [← cancel_mono ιEq]; exact hm2.trans (congrArg Over.Hom.left
            (Limits.equalizer.lift_ι (sHom s) (hs_f s))).symm
    exact MorphismProperty.of_isPullback hpb inferInstance
  have hEq_fin : IsFinite Eq.hom := by
    have : IsFinite ιEq := inferInstance
    rw [show Eq.hom = ιEq ≫ Z.hom from (Limits.equalizer.ι f₁ f₂).w.symm]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hZ_fin
  have hEq_et : Etale Eq.hom := by
    have : Etale ιEq := inferInstance
    rw [show Eq.hom = ιEq ≫ Z.hom from (Limits.equalizer.ι f₁ f₂).w.symm]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hZ_et
  -- Build `k_Eq : E_Eq ⟶ X` over `X₅.base`.
  let E_Eq := X₅.baseChangeFunctor.obj Eq
  let hι_hom := X₅.baseChangeFunctor.map (Limits.equalizer.ι f₁ f₂)
  let Q_Eq := EllipticCurveGeom.pointsPullback hι_hom.isPullback hι_hom.zero_total P_Z
  have hQ_Eq_ord : E_Eq.curve.IsOfNaiveExactOrder Q_Eq M' :=
    isOfNaiveExactOrder_pointsPullback_self hι_hom.isPullback hι_hom.zero_total hP_Z_ord
  let k_Eq : E_Eq ⟶ X :=
    Classical.choose (EllObj.existsUnique_hom_yOne (B := B) (N := M') hM'4 hQ_Eq_ord)
  have hk_Eq_pt :
      EllipticCurveGeom.pointsPullback (k_Eq ≫ EllObj.yOneι B M').isPullback
        (k_Eq ≫ EllObj.yOneι B M').zero_total (EllObj.universalTatePoint B) = Q_Eq :=
    (Classical.choose_spec (EllObj.existsUnique_hom_yOne (B := B) (N := M') hM'4 hQ_Eq_ord)).1
  have hk_Eq_over : k_Eq ≫ k₅ = X₅.baseChangeFunctorHom Eq := by
    refine (EllObj.existsUnique_hom_yOne (B := B) (N := 5) (by omega)
      (isOfNaiveExactOrder_pow_div_five h5M hQ_Eq_ord)).unique ?_ ?_
    · rw [Category.assoc, EllipticCurveGeom.pointsPullback_comp
        (k₅ ≫ EllObj.yOneι B 5).isPullback (k₅ ≫ EllObj.yOneι B 5).zero_total
        k_Eq.isPullback k_Eq.zero_total (EllObj.universalTatePoint B),
        yOneForgetFiveObj_pullback,
        (EllipticCurveGeom.pointsPullback k_Eq.isPullback k_Eq.zero_total).map_pow,
        ← yOnePoint_def_eq hM'4,
        ← EllipticCurveGeom.pointsPullback_comp
          (EllObj.yOneι B M').isPullback (EllObj.yOneι B M').zero_total
          k_Eq.isPullback k_Eq.zero_total (EllObj.universalTatePoint B), hk_Eq_pt]
    · have hEq_eq : Q_Eq ^ (M' / 5) = EllipticCurveGeom.pointsPullback
          hι_hom.isPullback hι_hom.zero_total Q₂ := by
        apply (X₅.baseChangePointsEquiv Eq).injective
        rw [show Q_Eq ^ (M' / 5) = EllipticCurveGeom.pointsPullback
            hι_hom.isPullback hι_hom.zero_total Q₁ from
          ((EllipticCurveGeom.pointsPullback hι_hom.isPullback hι_hom.zero_total).map_pow P_Z _).symm,
          baseChangePointsEquiv_pullback_map X₅ (Limits.equalizer.ι f₁ f₂) Q₁,
          baseChangePointsEquiv_pullback_map X₅ (Limits.equalizer.ι f₁ f₂) Q₂,
          Limits.equalizer.condition f₁ f₂]
      rw [EllipticCurveGeom.pointsPullback_comp
        (EllObj.yOneι B 5).isPullback (EllObj.yOneι B 5).zero_total
        (X₅.baseChangeFunctorHom Eq).isPullback (X₅.baseChangeFunctorHom Eq).zero_total
        (EllObj.universalTatePoint B), yOnePoint_def_eq (by omega)]
      rw [← pointsPullback_eq_of_hom_eq (baseChangeFunctor_map_comp_hom X₅ (Limits.equalizer.ι f₁ f₂)) _,
        EllipticCurveGeom.pointsPullback_comp
          (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total
          hι_hom.isPullback hι_hom.zero_total (EllObj.yOnePoint (B := B) (N := 5))]
      exact hEq_eq.symm
  -- Reverse direction: `X.base ⟶ Eq.left` over `X₅.base`.
  obtain ⟨eX, heX_comp, heX_base⟩ := ellObj_iso_baseChange_of_hom k₅
  let T_X : Over X₅.base := Over.mk k₅.base
  let P_T := EllipticCurveGeom.pointsPullback eX.inv.isPullback eX.inv.zero_total EllObj.yOnePoint
  have hPT_ord : (X₅.baseChangeFunctor.obj T_X).curve.IsOfNaiveExactOrder P_T M' :=
    isOfNaiveExactOrder_pointsPullback_self _ _ EllObj.isOfNaiveExactOrder_yOnePoint
  have hresX_M' := residueField_nat_ne_zero_of_hom
    ((X₅.baseChangeFunctorHom T_X).base ≫ X₅.structureMap) hM'
  let eTX := baseChangeOverIso X₅ T_X
  let a_Z : T_X ⟶ Z := eTX.inv ≫ X₅.curve.exactOrderPointsEquivOfIsPullback M'
    (X₅.baseChangeFunctorHom T_X).isPullback (X₅.baseChangeFunctorHom T_X).zero_total
    ⟨P_T, hPT_ord.isOfExactOrder hresX_M'⟩
  let ha_hom := X₅.baseChangeFunctor.map a_Z
  have hP_Z_L : P_Z.left ≫ (X₅.baseChangeFunctorHom Z).total =
      (X₅.curve.exactOrderLocus M').subschemeι := by
    have h1 := X₅.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := M')
      (T := Over.mk (X₅.baseChangeFunctorHom Z).base)
      (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total P_Z_sub
    have hid := (X₅.curve.exactOrderPointsEquivOfIsPullback M'
      (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total).apply_symm_apply eZ.hom
    rw [hid] at h1
    change eZ.hom.left ≫ (X₅.curve.exactOrderLocus M').subschemeι = _ at h1
    have h1' : (X₅.curve.exactOrderLocus M').subschemeι =
        P_Z.left ≫ (X₅.baseChangeFunctorHom Z).total := by
      rw [← h1]
      exact (Category.id_comp _).symm
    exact h1'.symm
  have ha_Z_pb : EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total P_Z = P_T := by
    apply (X₅.baseChangePointsEquiv T_X).injective
    rw [baseChangePointsEquiv_pullback_map X₅ a_Z P_Z]
    have h2 := X₅.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := M')
      (T := Over.mk (X₅.baseChangeFunctorHom T_X).base)
      (X₅.baseChangeFunctorHom T_X).isPullback (X₅.baseChangeFunctorHom T_X).zero_total
      ⟨P_T, hPT_ord.isOfExactOrder hresX_M'⟩
    ext1
    simp only [Over.comp_left, EllObj.baseChangePointsEquiv_apply_left, a_Z, Category.assoc]
    rw [hP_Z_L, h2, EllObj.baseChangeFunctorHom_total]
    rfl
  have ha_Z_eq : a_Z ≫ f₁ = a_Z ≫ f₂ := by
    rw [← baseChangePointsEquiv_pullback_map X₅ a_Z Q₁,
      ← baseChangePointsEquiv_pullback_map X₅ a_Z Q₂]
    congr 1
    have hL : EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total Q₁ =
        P_T ^ (M' / 5) := by
      rw [show Q₁ = P_Z ^ (M' / 5) from rfl,
        (EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total).map_pow, ha_Z_pb]
    have hR : EllipticCurveGeom.pointsPullback ha_hom.isPullback ha_hom.zero_total Q₂ =
        EllipticCurveGeom.pointsPullback
          (X₅.baseChangeFunctorHom T_X).isPullback (X₅.baseChangeFunctorHom T_X).zero_total
          EllObj.yOnePoint := by
      rw [← EllipticCurveGeom.pointsPullback_comp
        (X₅.baseChangeFunctorHom Z).isPullback (X₅.baseChangeFunctorHom Z).zero_total
        ha_hom.isPullback ha_hom.zero_total (EllObj.yOnePoint (B := B) (N := 5))]
      exact pointsPullback_eq_of_hom_eq (baseChangeFunctor_map_comp_hom X₅ a_Z) _
    rw [hL, hR]
    dsimp [P_T]
    rw [← (EllipticCurveGeom.pointsPullback eX.inv.isPullback eX.inv.zero_total).map_pow,
      ← yOneForgetFiveObj_pullback B h5M,
      ← EllipticCurveGeom.pointsPullback_comp (k₅ ≫ EllObj.yOneι B 5).isPullback
        (k₅ ≫ EllObj.yOneι B 5).zero_total eX.inv.isPullback eX.inv.zero_total _,
      ← yOnePoint_def_eq (by omega),
      ← EllipticCurveGeom.pointsPullback_comp (EllObj.yOneι B 5).isPullback
        (EllObj.yOneι B 5).zero_total (X₅.baseChangeFunctorHom T_X).isPullback
        (X₅.baseChangeFunctorHom T_X).zero_total _]
    have heqv : eX.inv ≫ (k₅ ≫ EllObj.yOneι B 5) =
        X₅.baseChangeFunctorHom T_X ≫ EllObj.yOneι B 5 := by
      rw [← Category.assoc, show eX.inv ≫ k₅ = X₅.baseChangeFunctorHom T_X from
        by rw [Iso.inv_comp_eq, heX_comp]]
    exact pointsPullback_eq_of_hom_eq heqv _
  let to_Eq : T_X ⟶ Eq := Limits.equalizer.lift a_Z ha_Z_eq
  have hcomp₁ : to_Eq.left ≫ k_Eq.base = 𝟙 X.base := by
    let g_id : X ⟶ X := eX.hom ≫ X₅.baseChangeFunctor.map to_Eq ≫ k_Eq
    have hg_eq : g_id = 𝟙 X := by
      refine (EllObj.existsUnique_hom_yOne (B := B) (N := M') hM'4
        EllObj.isOfNaiveExactOrder_yOnePoint).unique ?_ (by
          rw [← yOnePoint_def_eq hM'4]; exact pointsPullback_eq_of_hom_eq (Category.id_comp _) _)
      have hg_eq' : g_id ≫ EllObj.yOneι B M' =
          (eX.hom ≫ X₅.baseChangeFunctor.map to_Eq) ≫ (k_Eq ≫ EllObj.yOneι B M') := by
        simp [g_id, Category.assoc]
      rw [pointsPullback_eq_of_hom_eq hg_eq' _,
        EllipticCurveGeom.pointsPullback_comp (k_Eq ≫ EllObj.yOneι B M').isPullback
          (k_Eq ≫ EllObj.yOneι B M').zero_total (eX.hom ≫ X₅.baseChangeFunctor.map to_Eq).isPullback
          (eX.hom ≫ X₅.baseChangeFunctor.map to_Eq).zero_total _, hk_Eq_pt,
        EllipticCurveGeom.pointsPullback_comp (X₅.baseChangeFunctor.map to_Eq).isPullback
          (X₅.baseChangeFunctor.map to_Eq).zero_total eX.hom.isPullback eX.hom.zero_total _]
      have hto : X₅.baseChangeFunctor.map to_Eq ≫ hι_hom = ha_hom := by
        simp [hι_hom, ha_hom, ← Functor.map_comp, to_Eq]
      have hQ_to : EllipticCurveGeom.pointsPullback
          (X₅.baseChangeFunctor.map to_Eq).isPullback
          (X₅.baseChangeFunctor.map to_Eq).zero_total Q_Eq = P_T := by
        rw [← ha_Z_pb, ← EllipticCurveGeom.pointsPullback_comp hι_hom.isPullback hι_hom.zero_total
          (X₅.baseChangeFunctor.map to_Eq).isPullback (X₅.baseChangeFunctor.map to_Eq).zero_total]
        exact pointsPullback_eq_of_hom_eq hto P_Z
      rw [hQ_to, ← EllipticCurveGeom.pointsPullback_comp eX.inv.isPullback eX.inv.zero_total
        eX.hom.isPullback eX.hom.zero_total]
      exact (pointsPullback_eq_of_hom_eq eX.hom_inv_id EllObj.yOnePoint).trans
        (EllipticCurveGeom.pointsPullback_id EllObj.yOnePoint)
    have hb : g_id.base = (𝟙 X : X ⟶ X).base := congrArg EllObj.Hom.base hg_eq
    have h1 : g_id.base = (𝟙 X.base : X.base ⟶ T_X.left) ≫ to_Eq.left ≫ k_Eq.base := by
      change eX.hom.base ≫ (X₅.baseChangeFunctor.map to_Eq).base ≫ k_Eq.base = _
      rw [heX_base, EllObj.baseChangeFunctor_map_base]
      rfl
    rw [h1] at hb
    exact (Category.id_comp _).symm.trans hb
  have hk_Eq_b : (k_Eq.base : Eq.left ⟶ X.base) ≫ k₅.base = Eq.hom := by
    have hb := congrArg EllObj.Hom.base hk_Eq_over
    simpa [EllObj.baseChangeFunctorHom_base] using hb
  let kb : Eq.left ⟶ X.base :=
    eqToHom (EllObj.baseChangeFunctor_obj_base X₅ Eq).symm ≫ k_Eq.base
  have hk_b' : kb ≫ k₅.base = Eq.hom := by
    rw [show kb ≫ k₅.base = k_Eq.base ≫ k₅.base from rfl]; exact hk_Eq_b
  have hcomp₁' : to_Eq.left ≫ kb = 𝟙 X.base := by
    rw [show to_Eq.left ≫ kb = to_Eq.left ≫ k_Eq.base from rfl]; exact hcomp₁
  have hcomp₂ : kb ≫ to_Eq.left = 𝟙 Eq.left := by
    rw [← cancel_mono ιEq]
    have hEqOver : (Over.homMk kb hk_b' : Eq ⟶ T_X) ≫ a_Z = Limits.equalizer.ι f₁ f₂ := by
      rw [← cancel_mono (X₅.curve.exactOrderSchemeι M')]
      ext1
      simp only [Over.comp_left, Over.homMk_left, a_Z, Category.assoc,
        EllipticCurveGeom.exactOrderSchemeι_left]
      have h2 := X₅.curve.exactOrderPointsEquivOfIsPullback_apply_left_comp (N := M')
        (T := Over.mk (X₅.baseChangeFunctorHom T_X).base)
        (X₅.baseChangeFunctorHom T_X).isPullback (X₅.baseChangeFunctorHom T_X).zero_total
        ⟨P_T, hPT_ord.isOfExactOrder hresX_M'⟩
      have heTXl_comp : eTX.inv.left ≫ P_T.left ≫ (X₅.baseChangeFunctorHom T_X).total =
          P_T.left ≫ (X₅.baseChangeFunctorHom T_X).total := by rfl
      rw [h2, heTXl_comp]
      have heqv : eX.inv ≫ k₅ = X₅.baseChangeFunctorHom T_X := by rw [Iso.inv_comp_eq, heX_comp]
      rw [← heqv]
      have hP_T_L := EllipticCurveGeom.pointsPullback_left_comp eX.inv.isPullback
        eX.inv.zero_total (EllObj.yOnePoint (B := B) (N := M'))
      have hk_Eq_pt' : EllipticCurveGeom.pointsPullback k_Eq.isPullback k_Eq.zero_total
          EllObj.yOnePoint = Q_Eq := by
        rw [← hk_Eq_pt, ← yOnePoint_def_eq hM'4]
        exact (EllipticCurveGeom.pointsPullback_comp (EllObj.yOneι B M').isPullback
          (EllObj.yOneι B M').zero_total k_Eq.isPullback k_Eq.zero_total
          (EllObj.universalTatePoint B)).symm
      have hk_Eq_L := EllipticCurveGeom.pointsPullback_left_comp k_Eq.isPullback
        k_Eq.zero_total (EllObj.yOnePoint (B := B) (N := M'))
      rw [hk_Eq_pt'] at hk_Eq_L
      have heX_inv_b : eX.inv.base = (𝟙 X.base : T_X.left ⟶ X.base) := by
        have hb' := congrArg EllObj.Hom.base eX.inv_hom_id
        change eX.inv.base ≫ eX.hom.base = 𝟙 _ at hb'
        rw [heX_base] at hb'
        erw [Category.comp_id] at hb'
        exact hb'
      have hpt_eq : P_T.left ≫ (eX.inv ≫ k₅).total =
          ((eX.inv.base : (X₅.baseChangeFunctor.obj T_X).base ⟶ X.base) ≫
            (EllObj.yOnePoint (B := B) (N := M')).left) ≫ k₅.total := by
        change P_T.left ≫ eX.inv.total ≫ k₅.total = _
        rw [← Category.assoc, hP_T_L]
      rw [hpt_eq]
      erw [heX_inv_b, Category.id_comp]
      change kb ≫ (EllObj.yOnePoint (B := B) (N := M')).left ≫ k₅.total = _
      have hke : kb ≫ (EllObj.yOnePoint (B := B) (N := M')).left = Q_Eq.left ≫ k_Eq.total := by
        rw [show kb ≫ (EllObj.yOnePoint (B := B) (N := M')).left =
          k_Eq.base ≫ (EllObj.yOnePoint (B := B) (N := M')).left from rfl]
        exact hk_Eq_L.symm
      have hktot : k_Eq.total ≫ k₅.total = (X₅.baseChangeFunctorHom Eq).total :=
        congrArg EllObj.Hom.total hk_Eq_over
      have htot := congrArg EllObj.Hom.total (baseChangeFunctor_map_comp_hom X₅ (Limits.equalizer.ι f₁ f₂))
      rw [← Category.assoc, hke]
      erw [Category.assoc, hktot, ← htot, ← Category.assoc,
        EllipticCurveGeom.pointsPullback_left_comp hι_hom.isPullback hι_hom.zero_total P_Z,
        Category.assoc, hP_Z_L]
      rfl
    have hto_l : to_Eq.left ≫ ιEq = a_Z.left :=
      congrArg Over.Hom.left (Limits.equalizer.lift_ι a_Z ha_Z_eq)
    rw [Category.assoc, hto_l]
    exact congrArg Over.Hom.left hEqOver
  let k_iso : Eq.left ≅ X.base := ⟨kb, to_Eq.left, hcomp₂, hcomp₁'⟩
  have : IsIso k_iso.inv := Iso.isIso_inv k_iso
  have hfac : yOneForgetFive B h5M = k_iso.inv ≫ Eq.hom := by
    rw [Iso.eq_inv_comp]
    exact hk_b'
  rw [hfac]
  exact ⟨MorphismProperty.comp_mem _ _ _ inferInstance hEq_fin,
    MorphismProperty.comp_mem _ _ _ inferInstance hEq_et⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
