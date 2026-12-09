module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtaleDesc
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenModel
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneForgetLeft
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneForgetSurj
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Étale Property of `Y₁(M')_O[(j(j-1728))⁻¹]` over `cuspBaseJLoc O`

Lifts `yOneForgetFive` and `yOneForgetLeft` to `yOneBaseJLoc O M' →ₐ[O] yOneBaseJLoc O (5 * M')`
and descends `Algebra.Etale` from `yOneFiveJLoc O` and `yOneBaseJLoc O (5 * M')` to
`yOneBaseJLoc O M'` over `cuspBaseJLoc O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section Helpers

private def awayMapOf {A B : Type} (B' : Type) [CommRing A] [CommRing B] [CommRing B']
    [Algebra B B'] (φ : A →+* B) (a : A) (b : B) [IsLocalization.Away b B'] (hb : φ a = b) :
    Localization.Away a →+* B' :=
  let _ : IsLocalization.Away (φ a) B' := hb ▸ ‹IsLocalization.Away b B'›
  IsLocalization.Away.map (Localization.Away a) B' φ a

private lemma awayMapOf_eq {A B : Type} (B' : Type) [CommRing A] [CommRing B] [CommRing B']
    [Algebra B B'] (φ : A →+* B) (a : A) (b : B) [IsLocalization.Away b B'] (hb : φ a = b)
    (r : A) :
    awayMapOf B' φ a b hb (algebraMap A (Localization.Away a) r) = algebraMap B B' (φ r) := by
  let _ : IsLocalization.Away (φ a) B' := hb ▸ ‹IsLocalization.Away b B'›
  dsimp only [awayMapOf, IsLocalization.Away.map]
  exact IsLocalization.map_eq _ r

private lemma ringHom_etale_away {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : φ.Etale) (a : A) {B' : Type} [CommRing B'] [Algebra B B'] (b : B)
    [IsLocalization.Away b B'] (hb : φ a = b) :
    (awayMapOf B' φ a b hb).Etale := by
  let φ_loc : Localization.Away a →+* B' := awayMapOf B' φ a b hb
  let _ : Algebra A B := φ.toAlgebra
  have _ : Algebra.Etale A B := RingHom.etale_algebraMap.mp hφ
  let _ : Algebra A B' := ((algebraMap B B').comp φ).toAlgebra
  have _ : IsScalarTower A B B' := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.Etale B B' := Algebra.Etale.of_isLocalizationAway b
  have _ : Algebra.Etale A B' := Algebra.Etale.comp A B B'
  have _ : Algebra.Etale A (Localization.Away a) := Algebra.Etale.of_isLocalizationAway a
  let _ : Algebra (Localization.Away a) B' := φ_loc.toAlgebra
  have _ : IsScalarTower A (Localization.Away a) B' :=
    IsScalarTower.of_algebraMap_eq' (by
      ext r
      change (algebraMap B B') (φ r) = φ_loc (algebraMap A (Localization.Away a) r)
      exact (awayMapOf_eq B' φ a b hb r).symm)
  have _ : Algebra.Etale (Localization.Away a) B' :=
    Algebra.Etale.of_restrictScalars A (Localization.Away a) B'
  exact RingHom.etale_algebraMap.mpr inferInstance

private lemma comap_surjective_away {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Surjective (PrimeSpectrum.comap φ)) (a : A) {B' : Type} [CommRing B']
    [Algebra B B'] (b : B) [IsLocalization.Away b B'] (hb : φ a = b) :
    Function.Surjective (PrimeSpectrum.comap (awayMapOf B' φ a b hb)) := by
  let φ_loc := awayMapOf B' φ a b hb
  let _ : IsLocalization.Away (φ a) B' := hb ▸ ‹IsLocalization.Away b B'›
  intro p
  let P : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A (Localization.Away a)) p
  have hP_range : P ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) :=
    ⟨p, rfl⟩
  rw [PrimeSpectrum.localization_comap_range (Localization.Away a) (Submonoid.powers a)] at hP_range
  obtain ⟨Q, hQ⟩ := hφ P
  have hdisj : Disjoint (Submonoid.powers (φ a) : Set B) (Q.asIdeal : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hx
    have han : a ^ n ∈ P.asIdeal := by
      rw [← hQ]; exact show φ (a ^ n) ∈ Q.asIdeal by rwa [map_pow]
    exact Set.disjoint_left.mp hP_range ⟨n, rfl⟩ han
  have hQ_range : Q ∈ Set.range (PrimeSpectrum.comap (algebraMap B B')) := by
    rw [PrimeSpectrum.localization_comap_range B' (Submonoid.powers (φ a))]
    exact hdisj
  obtain ⟨q, hq⟩ := hQ_range
  refine ⟨q, PrimeSpectrum.localization_comap_injective (Localization.Away a) (Submonoid.powers a) ?_⟩
  change PrimeSpectrum.comap (algebraMap A (Localization.Away a)) (PrimeSpectrum.comap φ_loc q) = P
  rw [← PrimeSpectrum.comap_comp_apply]
  have hcomm : φ_loc.comp (algebraMap A (Localization.Away a)) =
      (algebraMap B B').comp φ := by
    ext r
    exact awayMapOf_eq B' φ a b hb r
  rw [hcomm, PrimeSpectrum.comap_comp_apply, hq, hQ]

lemma ringHom_etale_yOneFiveToYOne (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    (yOneFiveToYOneRingHom O h5M hM').Etale := by
  let h5 := h5_unit O h5M hM'
  let f : (EllObj.yOne (Spec (.of O)) M').base ⟶ Spec (.of (yOneFiveRing O)) :=
    yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O h5).hom
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
    EllObj.isAffine_yOne_base _ M' (spec_residueField_ne_zero_of_isUnit hM')
  have _ : Etale (yOneForgetFive (Spec (.of O)) h5M) :=
    (isFinite_and_etale_yOneForgetFive (Spec (.of O)) h5M
      (spec_residueField_ne_zero_of_isUnit hM')).2
  have _ : Etale f := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hf_et : f.appTop.hom.Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  have hinv_et : (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv.hom.Etale :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv)
  let M := Γ(Spec (.of (yOneFiveRing O)), ⊤)
  let _ : Algebra (yOneFiveRing O) M :=
    (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv.hom.toAlgebra
  have _ : Algebra.Etale (yOneFiveRing O) M := RingHom.etale_algebraMap.mp hinv_et
  let _ : Algebra M (yOneBaseRing O M') := f.appTop.hom.toAlgebra
  have _ : Algebra.Etale M (yOneBaseRing O M') := RingHom.etale_algebraMap.mp hf_et
  let _ : Algebra (yOneFiveRing O) (yOneBaseRing O M') :=
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv.hom).toAlgebra
  have _ : IsScalarTower (yOneFiveRing O) M (yOneBaseRing O M') := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.Etale (yOneFiveRing O) (yOneBaseRing O M') :=
    Algebra.Etale.comp (yOneFiveRing O) M (yOneBaseRing O M')
  exact RingHom.etale_algebraMap.mpr inferInstance

lemma ringHom_etale_yOneForgetLeft (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let : NeZero (5 * M') := neZero_five_mul M'
    (yOneForgetLeftRingHom O hM'4 hM').Etale := by
  let : NeZero (5 * M') := neZero_five_mul M'
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by
    push_cast; exact (isUnit_five_padicInt O).mul hM'
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
    EllObj.isAffine_yOne_base _ M' (spec_residueField_ne_zero_of_isUnit hM')
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) (5 * M')).base :=
    EllObj.isAffine_yOne_base _ (5 * M') (spec_residueField_ne_zero_of_isUnit h5M')
  have _ : Etale (yOneForgetLeft (Spec (.of O)) hM'4) :=
    (isFinite_and_etale_yOneForgetLeft (Spec (.of O)) hM'4
      (spec_residueField_ne_zero_of_isUnit (isUnit_five_padicInt O))
      (spec_residueField_ne_zero_of_isUnit hM')).2
  exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance

lemma comap_surjective_yOneForgetLeft (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let : NeZero (5 * M') := neZero_five_mul M'
    Function.Surjective (PrimeSpectrum.comap (yOneForgetLeftRingHom O hM'4 hM')) := by
  let : NeZero (5 * M') := neZero_five_mul M'
  let f := yOneForgetLeft (Spec (.of O)) hM'4
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by
    push_cast; exact (isUnit_five_padicInt O).mul hM'
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
    EllObj.isAffine_yOne_base _ M' (spec_residueField_ne_zero_of_isUnit hM')
  have _ : IsAffine (EllObj.yOne (Spec (.of O)) (5 * M')).base :=
    EllObj.isAffine_yOne_base _ (5 * M') (spec_residueField_ne_zero_of_isUnit h5M')
  have hsurj : Surjective f :=
    surjective_yOneForgetLeft (Spec (.of O)) hM'4
      (spec_residueField_ne_zero_of_isUnit (isUnit_five_padicInt O))
      (spec_residueField_ne_zero_of_isUnit hM')
  dsimp only
  intro p
  obtain ⟨q₀, hq₀⟩ := hsurj.1 ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv p)
  refine ⟨((EllObj.yOne (Spec (.of O)) (5 * M')).base.isoSpec.hom q₀ :
    PrimeSpectrum (yOneBaseRing O (5 * M'))), ?_⟩
  have hnat := congrArg (· q₀) (Scheme.isoSpec_hom_naturality f)
  simp only [Scheme.Hom.comp_apply] at hnat
  rw [hq₀] at hnat
  change (Spec.map f.appTop) ((EllObj.yOne (Spec (.of O)) (5 * M')).base.isoSpec.hom q₀) = p
  rw [hnat]
  change ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
    (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom) p = p
  rw [Iso.inv_hom_id]; rfl

end Helpers

section BaseEtaleMain

/-- `Y₁(N)_O[(j(j-1728))⁻¹]`. -/
abbrev yOneBaseJLoc (O : Type) [CommRing O] (N : ℕ) [NeZero N] : Type :=
  Localization.Away (jUniv O N * (jUniv O N - 1728))

lemma yOneBaseJLoc_isUnit (O : Type) [CommRing O] (N : ℕ) [NeZero N] :
    IsUnit (algebraMap (yOneBaseRing O N) (yOneBaseJLoc O N) (jUniv O N) *
      (algebraMap (yOneBaseRing O N) (yOneBaseJLoc O N) (jUniv O N) - 1728)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := yOneBaseJLoc O N)
    (jUniv O N * (jUniv O N - 1728))
  simpa only [map_mul, map_sub, map_ofNat] using h

private lemma ringHom_finiteType_yOneBase (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M']
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    (baseToYOneRingHom O M').FiniteType := by
  let φ_base : Polynomial O →+* yOneBaseRing O M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728)
  have hfin_base : φ_base.Finite := ringHomFinite_yOneBase_over_jSub O hM'4 hM'
  have hft_poly : (algebraMap O (Polynomial O)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have hft_base : φ_base.FiniteType := hfin_base.finiteType
  have hcomp : φ_base.comp (algebraMap O (Polynomial O)) = baseToYOneRingHom O M' := by
    ext r; simp [φ_base]
  rw [← hcomp]
  exact hft_base.comp hft_poly

private lemma ringHom_finiteType_yOneBaseJLoc (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M']
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    ((algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')).comp (baseToYOneRingHom O M')).FiniteType := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  have h1 := ringHom_finiteType_yOneBase O hM'4 hM'
  have h2 : (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')).FiniteType := by
    let _ : Algebra.FinitePresentation (yOneBaseRing O M') (yOneBaseJLoc O M') :=
      Algebra.FinitePresentation.of_isLocalizationAway (jUniv O M' * (jUniv O M' - 1728))
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact h2.comp h1

private lemma finiteType_of_comp_finiteType {O R₀ B : Type} [CommRing O] [CommRing R₀] [CommRing B]
    [Algebra O R₀] (f : R₀ →+* B) (hft : (f.comp (algebraMap O R₀)).FiniteType) :
    letI := f.toAlgebra
    Algebra.FiniteType R₀ B := by
  let _ := f.toAlgebra
  let _ : Algebra O B := (f.comp (algebraMap O R₀)).toAlgebra
  have _ : IsScalarTower O R₀ B := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.FiniteType O B := RingHom.finiteType_algebraMap.mp hft
  exact Algebra.FiniteType.of_restrictScalars_finiteType O R₀ B

private lemma ringHom_etale_cuspBaseJLoc_to_yOneBaseJLoc_fiveMul (O : Type) [CommRing O]
    [IsDomain O] [CharZero O] [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M'] (hM' : IsUnit (M' : O)) :
    let _ : NeZero (5 * M') := neZero_five_mul M'
    let _ : Algebra O (yOneBaseRing O (5 * M')) := (baseToYOneRingHom O (5 * M')).toAlgebra
    (cuspBaseJLocToAway (O := O)
      (algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (jUniv O (5 * M')))
      (yOneBaseJLoc_isUnit O (5 * M'))).toRingHom.Etale := by
  dsimp only
  let _ : NeZero (5 * M') := neZero_five_mul M'
  have h5 : IsUnit (5 : O) := isUnit_five_padicInt O
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by push_cast; exact h5.mul hM'
  let _ : Algebra O (yOneBaseRing O (5 * M')) := (baseToYOneRingHom O (5 * M')).toAlgebra
  let φ₅ := yOneFiveToYOneRingHom O (dvd_mul_right 5 M') h5M'
  have hφ₅_et : φ₅.Etale := ringHom_etale_yOneFiveToYOne O (dvd_mul_right 5 M') h5M'
  have hφ₅_j : φ₅ (yOneFiveJ O * (yOneFiveJ O - 1728)) =
      jUniv O (5 * M') * (jUniv O (5 * M') - 1728) := by
    simp only [map_mul, map_sub, map_ofNat]
    have hj : φ₅ (yOneFiveJ O) = jUniv O (5 * M') :=
      yOneFiveToYOneRingHom_j O (dvd_mul_right 5 M') h5M'
    rw [hj]
  let φ₅_loc : yOneFiveJLoc O →+* yOneBaseJLoc O (5 * M') :=
    awayMapOf (yOneBaseJLoc O (5 * M')) φ₅ (yOneFiveJ O * (yOneFiveJ O - 1728))
      (jUniv O (5 * M') * (jUniv O (5 * M') - 1728)) hφ₅_j
  have hφ₅_loc_et : φ₅_loc.Etale := ringHom_etale_away φ₅ hφ₅_et _ _ hφ₅_j
  have hφ₅_base : ∀ r : O, φ₅ (algebraMap O (yOneFiveRing O) r) =
      baseToYOneRingHom O (5 * M') r := fun r ↦ by
    let f₅ := yOneForgetFive (Spec (.of O)) (dvd_mul_right 5 M') ≫ (yOneFiveIso O h5).hom
    have hstr : f₅ ≫ Spec.map (CommRingCat.ofHom (algebraMap O (yOneFiveRing O))) =
        (EllObj.yOne (Spec (.of O)) (5 * M')).structureMap := by
      dsimp only [f₅]
      rw [Category.assoc, show (yOneFiveIso O h5).hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap O (yOneFiveRing O))) =
          (EllObj.yOne (Spec (.of O)) 5).structureMap from yOneFiveIso_hom_comp_structureMap O h5,
        (yOneForgetFiveObj (Spec (.of O)) (dvd_mul_right 5 M')).base_structureMap]
    have hcomp : (Scheme.ΓSpecIso (.of O)).inv ≫
        (EllObj.yOne (Spec (.of O)) (5 * M')).structureMap.appTop =
        CommRingCat.ofHom (algebraMap O (yOneFiveRing O)) ≫
          ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫ f₅.appTop) := by
      rw [← hstr, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc]
    exact (congrArg (fun ψ ↦ ψ.hom r) hcomp).symm
  have hφ₅_O : ∀ r : O, φ₅_loc (algebraMap O (yOneFiveJLoc O) r) =
      algebraMap O (yOneBaseJLoc O (5 * M')) r := fun r ↦ by
    change φ₅_loc (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (algebraMap O (yOneFiveRing O) r)) =
      algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (baseToYOneRingHom O (5 * M') r)
    rw [← hφ₅_base r]
    exact awayMapOf_eq (yOneBaseJLoc O (5 * M')) φ₅ _ _ hφ₅_j (algebraMap O (yOneFiveRing O) r)
  let g_5 : yOneFiveJLoc O →ₐ[O] yOneBaseJLoc O (5 * M') :=
    { toRingHom := φ₅_loc
      commutes' := hφ₅_O }
  have hg5_j : g_5 (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O)) =
      algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (jUniv O (5 * M')) := by
    change φ₅_loc (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O)) = _
    rw [awayMapOf_eq]
    exact congrArg _ (yOneFiveToYOneRingHom_j O (dvd_mul_right 5 M') h5M')
  have hcomp_R₀_5 : g_5.comp (cuspBaseJLocToAway (O := O)
      (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
      (yOneFiveJLoc_isUnit O)) =
      cuspBaseJLocToAway (O := O)
        (algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (jUniv O (5 * M')))
        (yOneBaseJLoc_isUnit O (5 * M')) :=
    cuspBaseJLocToAway_comp g_5 _ (yOneFiveJLoc_isUnit O) _ (yOneBaseJLoc_isUnit O (5 * M')) hg5_j
  let _ : Algebra (cuspBaseJLoc O) (yOneFiveJLoc O) :=
    (cuspBaseJLocToAway (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
      (yOneFiveJLoc_isUnit O)).toRingHom.toAlgebra
  have h₅_et : (cuspBaseJLocToAway (O := O)
      (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
      (yOneFiveJLoc_isUnit O)).toRingHom.Etale :=
    RingHom.etale_algebraMap.mpr (etale_yOneFiveJLoc O h5)
  have hring_eq : (cuspBaseJLocToAway (O := O)
      (algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (jUniv O (5 * M')))
      (yOneBaseJLoc_isUnit O (5 * M'))).toRingHom =
      φ₅_loc.comp (cuspBaseJLocToAway (O := O)
        (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
        (yOneFiveJLoc_isUnit O)).toRingHom :=
    congrArg AlgHom.toRingHom hcomp_R₀_5.symm
  change (cuspBaseJLocToAway (O := O)
    (algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (jUniv O (5 * M')))
    (yOneBaseJLoc_isUnit O (5 * M'))).toRingHom.Etale
  rw [hring_eq]
  let _ : Algebra (cuspBaseJLoc O) (yOneBaseJLoc O (5 * M')) :=
    (φ₅_loc.comp (cuspBaseJLocToAway (O := O)
      (algebraMap (yOneFiveRing O) (yOneFiveJLoc O) (yOneFiveJ O))
      (yOneFiveJLoc_isUnit O)).toRingHom).toAlgebra
  let _ : Algebra (yOneFiveJLoc O) (yOneBaseJLoc O (5 * M')) := φ₅_loc.toAlgebra
  have _ : IsScalarTower (cuspBaseJLoc O) (yOneFiveJLoc O) (yOneBaseJLoc O (5 * M')) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.Etale (cuspBaseJLoc O) (yOneFiveJLoc O) := RingHom.etale_algebraMap.mp h₅_et
  have _ : Algebra.Etale (yOneFiveJLoc O) (yOneBaseJLoc O (5 * M')) :=
    RingHom.etale_algebraMap.mp hφ₅_loc_et
  have _ : Algebra.Etale (cuspBaseJLoc O) (yOneBaseJLoc O (5 * M')) :=
    Algebra.Etale.comp (cuspBaseJLoc O) (yOneFiveJLoc O) (yOneBaseJLoc O (5 * M'))
  exact RingHom.etale_algebraMap.mpr inferInstance

theorem etale_yOneBaseJLoc (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] {M' : ℕ} [NeZero M']
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    letI : Algebra (cuspBaseJLoc O) (yOneBaseJLoc O M') :=
      (cuspBaseJLocToAway (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M'))
        (yOneBaseJLoc_isUnit O M')).toRingHom.toAlgebra
    Algebra.Etale (cuspBaseJLoc O) (yOneBaseJLoc O M') := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let fB : cuspBaseJLoc O →+* yOneBaseJLoc O M' :=
    (cuspBaseJLocToAway (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M'))
      (yOneBaseJLoc_isUnit O M')).toRingHom
  let _ : Algebra (cuspBaseJLoc O) (yOneBaseJLoc O M') := fB.toAlgebra
  let _ : NeZero (5 * M') := neZero_five_mul M'
  let _ : Algebra O (yOneBaseRing O (5 * M')) := (baseToYOneRingHom O (5 * M')).toAlgebra
  let fB₅ : cuspBaseJLoc O →+* yOneBaseJLoc O (5 * M') :=
    (cuspBaseJLocToAway (algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M'))
      (jUniv O (5 * M'))) (yOneBaseJLoc_isUnit O (5 * M'))).toRingHom
  let _ : Algebra (cuspBaseJLoc O) (yOneBaseJLoc O (5 * M')) := fB₅.toAlgebra
  let φL := yOneForgetLeftRingHom O hM'4 hM'
  have hφL_j : φL (jUniv O M' * (jUniv O M' - 1728)) =
      jUniv O (5 * M') * (jUniv O (5 * M') - 1728) := by
    simp only [map_mul, map_sub, map_ofNat]
    rw [show φL (jUniv O M') = jUniv O (5 * M') from yOneForgetLeftRingHom_jUniv O hM'4 hM']
  let φL_loc : yOneBaseJLoc O M' →+* yOneBaseJLoc O (5 * M') :=
    awayMapOf (yOneBaseJLoc O (5 * M')) φL (jUniv O M' * (jUniv O M' - 1728))
      (jUniv O (5 * M') * (jUniv O (5 * M') - 1728)) hφL_j
  have hcomp_ring : φL_loc.comp fB = fB₅ := by
    let g_B : yOneBaseJLoc O M' →ₐ[O] yOneBaseJLoc O (5 * M') :=
      { toRingHom := φL_loc
        commutes' := fun r ↦ by
          change φL_loc (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (baseToYOneRingHom O M' r)) =
            algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (baseToYOneRingHom O (5 * M') r)
          rw [← yOneForgetLeftRingHom_comp_base O hM'4 hM' r]
          exact awayMapOf_eq (yOneBaseJLoc O (5 * M')) φL _ _ hφL_j (baseToYOneRingHom O M' r) }
    have hgB_j : g_B (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M')) =
        algebraMap (yOneBaseRing O (5 * M')) (yOneBaseJLoc O (5 * M')) (jUniv O (5 * M')) := by
      change φL_loc (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M')) = _
      rw [awayMapOf_eq]
      exact congrArg _ (yOneForgetLeftRingHom_jUniv O hM'4 hM')
    exact congrArg AlgHom.toRingHom (cuspBaseJLocToAway_comp g_B _ (yOneBaseJLoc_isUnit O M') _
      (yOneBaseJLoc_isUnit O (5 * M')) hgB_j)
  let _ : Algebra (yOneBaseJLoc O M') (yOneBaseJLoc O (5 * M')) := φL_loc.toAlgebra
  have _ : IsScalarTower (cuspBaseJLoc O) (yOneBaseJLoc O M') (yOneBaseJLoc O (5 * M')) :=
    .of_algebraMap_eq fun x ↦ (RingHom.congr_fun hcomp_ring x).symm
  have _ : IsNoetherianRing (cuspBaseJLoc O) := by
    have _ : IsNoetherianRing (cuspBaseJ O) := IsLocalization.isNoetherianRing
      (Submonoid.powers (1 + 1728 * X : Polynomial O)) _ inferInstance
    exact IsLocalization.isNoetherianRing (Submonoid.powers (cuspParamJ O)) _ inferInstance
  have _ : Algebra.FiniteType (cuspBaseJLoc O) (yOneBaseJLoc O M') := by
    refine finiteType_of_comp_finiteType (O := O) fB ?_
    have hcomp_O : fB.comp (algebraMap O (cuspBaseJLoc O)) =
        (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')).comp (baseToYOneRingHom O M') := by
      ext r
      exact (cuspBaseJLocToAway (O := O)
        (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M'))
        (yOneBaseJLoc_isUnit O M')).commutes r
    rw [hcomp_O]
    exact ringHom_finiteType_yOneBaseJLoc O hM'4 hM'
  have _ : Algebra.Etale (cuspBaseJLoc O) (yOneBaseJLoc O (5 * M')) :=
    RingHom.etale_algebraMap.mp (ringHom_etale_cuspBaseJLoc_to_yOneBaseJLoc_fiveMul O hM')
  have hφL_loc_et : φL_loc.Etale :=
    ringHom_etale_away φL (ringHom_etale_yOneForgetLeft O hM'4 hM') _ _ hφL_j
  have _ : Algebra.Etale (yOneBaseJLoc O M') (yOneBaseJLoc O (5 * M')) :=
    RingHom.etale_algebraMap.mpr hφL_loc_et
  have hcomap_surj : Function.Surjective (PrimeSpectrum.comap φL_loc) :=
    comap_surjective_away φL (comap_surjective_yOneForgetLeft O hM'4 hM') _ _ hφL_j
  have _ : Module.FaithfullyFlat (yOneBaseJLoc O M') (yOneBaseJLoc O (5 * M')) :=
    Module.FaithfullyFlat.of_comap_surjective hcomap_surj
  have hsurj_spec : Surjective (Spec.map (CommRingCat.ofHom (algebraMap (yOneBaseJLoc O M')
      (yOneBaseJLoc O (5 * M'))))) :=
    ⟨hcomap_surj⟩
  exact algebra_etale_of_comp_etale_faithfullyFlat hsurj_spec

end BaseEtaleMain

end Lib.HilbertModularForms.Geometry.Classical.X1
