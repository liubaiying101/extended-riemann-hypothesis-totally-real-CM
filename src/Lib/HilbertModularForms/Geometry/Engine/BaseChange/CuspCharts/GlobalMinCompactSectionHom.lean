module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelQExpK
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreSetup
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspLift
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.TypeStar

/-!
# Global Minimal-Compactification Section Hom into DVR `RMLevelTorsionQ0LatRing` (`M2b`)

Given any global model `(X, C_aug)` over a domain `O` and ANY DVR `R_dvr` receiving an injective
homomorphism `ι_dvr : O →+* R_dvr` (such as `S.RLoc = Localization.AtPrime S.𝔭` for `O = O_glob`),
lifts `exists_rmAugLevelQExpK` to an injective ring homomorphism
`rmMinCompactAugSectionHomOfDVR : Γ(rmMinCompactAug X C_aug, ν ⁻¹ᵁ V₀) →+* RMLevelTorsionQ0LatRing ... R_dvr`
compatible with `rmAugNullChartToFormalRingQ0` on `Γ(C0, V₀)` and with `O`-constants.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section GlobalMinCompactLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `ℤ`-submodule underlying `rmLevelTorsionQLattice P he hn hr i`. -/
abbrev rmLevelTorsionQSubmodule (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    Submodule ℤ F :=
  ((rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).restrictScalars ℤ

theorem rmLevelTorsionQSubmodule_smul (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (u : (𝓞 F)ˣ) (_ : u ∈ rmLevelTorsionUnitSubgroup P e n r i)
    (ν : F) (hν : ν ∈ rmLevelTorsionQSubmodule P he hn hr i) :
    ((u : (𝓞 F)ˣ) : F) * ν ∈ rmLevelTorsionQSubmodule P he hn hr i :=
  Submodule.smul_mem _ (u : 𝓞 F) hν

/-- `FormalRingQ0Lat` packaging of `RMLevelTorsionQ0Ring P he hn hr i O`. -/
abbrev RMLevelTorsionQ0LatRing (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (O : Type*) [CommRing O] : Type _ :=
  FormalRingQ0Lat (rmLevelTorsionQSubmodule P he hn hr i)
    (rmLevelTorsionQLattice P he hn hr i) le_rfl
    (rmLevelTorsionUnitSubgroup P e n r i)
    (rmLevelTorsionUnitSubgroup_le_totPos P e n r i)
    (rmLevelTorsionQSubmodule_smul P he hn hr i) O

/-- Canonical ring isomorphism `RMLevelTorsionQ0Ring ... O ≃+* RMLevelTorsionQ0LatRing ... O`. -/
def rmLevelTorsionQ0EquivLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (O : Type*) [CommRing O] :
    RMLevelTorsionQ0Ring P he hn hr i O ≃+* RMLevelTorsionQ0LatRing P he hn hr i O where
  toFun f := ⟨f, fun ν hν ↦ absurd ν.2.1 hν⟩
  invFun f := f.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical inclusion `FormalRingQ0 (rmAugQLattice) U_aug R →+* RMLevelTorsionQ0LatRing ... R`. -/
def rmAugToTorsionQ0Lat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (R : Type*) [CommRing R] :
    FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) R →+*
      RMLevelTorsionQ0LatRing P he hn hr i R :=
  (rmLevelTorsionQ0EquivLat P he hn hr i R).toRingHom.comp (rmAugToTorsionQ0 P he hn hr i R)

/-- Preimage of `V₀` under `D.genMap : Spec K(C_aug) ⟶ C0` is `⊤` (no DVR assumption on `O`). -/
theorem genMap_preimage_rmAugC0Bundle_eq_top_any
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    (rmAugMinCompactData X C_aug).genMap ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0) = ⊤ := by
  intro _
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  have _ : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmAugNullClosure X C_aug
  have _ : Nonempty V₀ := by
    obtain ⟨τ₁, hτ₁⟩ := exists_tau_augDenom_ne_zero P he hn hr
    have hcoords : (rmAugC0Bundle C0).IsHomogeneousCoords (C0.point τ₁).left
        (rmAugNullCoords P e n r τ₁) := by
      dsimp only [rmAugC0Bundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ₁
    exact ⟨⟨(C0.point τ₁).left (IsLocalRing.closedPoint ℂ),
      ((hcoords.landsIn_iff_isUnit (Sum.inl 0)).mpr hτ₁.isUnit) trivial⟩⟩
  have hη : genericPoint C0.scheme.left ∈ V₀ := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₀
  have _ : IsDominant D.π.left := D.dominant_π
  have h_gen : D.π.left (genericPoint D.X_up.left) = genericPoint D.X_lo.left :=
    D.π.left.genericPoint_eq_of_isDominant
  ext z
  refine iff_of_true ?_ trivial
  have hz : z = IsLocalRing.closedPoint C_aug.scheme.left.functionField := Subsingleton.elim _ _
  subst hz
  change D.π.left (C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left)
    (IsLocalRing.closedPoint C_aug.scheme.left.functionField)) ∈ V₀
  rw [Scheme.fromSpecStalk_closedPoint]
  change D.π.left (genericPoint D.X_up.left) ∈ V₀
  rw [h_gen]
  exact hη

/-- Canonical `RingEquiv` identifying `Γ(Spec K(C_aug), D.genMap ⁻¹ᵁ V₀)` with `K(C_aug)`
without a DVR hypothesis on `O`. -/
def genMapAppPreimageEquivAny
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    [AlgebraicGeometry.IsIntegral C_aug.scheme.left] :
    Γ(Spec C_aug.scheme.left.functionField,
        (rmAugMinCompactData X C_aug).genMap ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) ≃+*
      C_aug.scheme.left.functionField :=
  let htop := genMap_preimage_rmAugC0Bundle_eq_top_any X C_aug
  let e1 : Γ(Spec C_aug.scheme.left.functionField,
      (rmAugMinCompactData X C_aug).genMap ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) ≅
      Γ(Spec C_aug.scheme.left.functionField, ⊤) :=
    (Spec C_aug.scheme.left.functionField).presheaf.mapIso (eqToIso htop.symm).op
  (e1 ≪≫ Scheme.ΓSpecIso C_aug.scheme.left.functionField).commRingCatIsoToRingEquiv

theorem genMapAppPreimageEquivAny_comp_app
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))) :
    let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    genMapAppPreimageEquivAny X C_aug
        ((rmAugMinCompactData X C_aug).genMap.app ((rmAugC0Bundle C0).opens (Sum.inl 0)) b) =
      augC0ToFuncFieldAny X C_aug b := by
  intro _
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let U := (rmAugProjNull C_aug).left ⁻¹ᵁ V₀
  have htop := genMap_preimage_rmAugC0Bundle_eq_top_any X C_aug
  let η := genericPoint C_aug.scheme.left
  have hηU : η ∈ U := by
    have h1 : IsLocalRing.closedPoint C_aug.scheme.left.functionField ∈ D.genMap ⁻¹ᵁ V₀ := by
      rw [htop]; trivial
    change (rmAugProjNull C_aug).left (C_aug.scheme.left.fromSpecStalk η
      (IsLocalRing.closedPoint C_aug.scheme.left.functionField)) ∈ V₀ at h1
    rwa [Scheme.fromSpecStalk_closedPoint] at h1
  have hstalk : (C_aug.scheme.left.fromSpecStalk η).app U ≫
      (Spec C_aug.scheme.left.functionField).presheaf.map (eqToIso htop.symm).op.hom ≫
      (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom =
      C_aug.scheme.left.presheaf.germ U η hηU := by
    rw [Scheme.fromSpecStalk_app hηU, Category.assoc, Category.assoc]
    have htop' : (C_aug.scheme.left.fromSpecStalk η) ⁻¹ᵁ U = ⊤ := htop
    have hmap : (Spec C_aug.scheme.left.functionField).presheaf.map (homOfLE (le_top : (C_aug.scheme.left.fromSpecStalk η) ⁻¹ᵁ U ≤ ⊤)).op ≫
        (Spec C_aug.scheme.left.functionField).presheaf.map (eqToIso htop'.symm).op.hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp,
        Subsingleton.elim ((homOfLE _).op ≫ (eqToIso htop'.symm).op.hom) (𝟙 _),
        CategoryTheory.Functor.map_id]
    change C_aug.scheme.left.presheaf.germ U η hηU ≫
      (Scheme.ΓSpecIso C_aug.scheme.left.functionField).inv ≫
      ((Spec C_aug.scheme.left.functionField).presheaf.map (homOfLE _).op ≫
        (Spec C_aug.scheme.left.functionField).presheaf.map (eqToIso htop'.symm).op.hom) ≫
      (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom = _
    rw [hmap, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  have hD : D.genMap.app V₀ =
      (rmAugProjNull C_aug).left.app V₀ ≫ (C_aug.scheme.left.fromSpecStalk η).app U :=
    Scheme.Hom.comp_app (C_aug.scheme.left.fromSpecStalk η) (rmAugProjNull C_aug).left V₀
  change ((Spec C_aug.scheme.left.functionField).presheaf.map (eqToIso htop.symm).op.hom ≫
      (Scheme.ΓSpecIso C_aug.scheme.left.functionField).hom) (D.genMap.app V₀ b) = _
  rw [hD]
  exact ConcreteCategory.congr_hom hstalk ((rmAugProjNull C_aug).left.app V₀ b)

/-- **Main global-to-DVR section lift:** for ANY DVR `R_dvr` receiving an injective homomorphism
`ι_dvr : O →+* R_dvr`, produces an injective section homomorphism
`Γ(rmMinCompactAug X C_aug, ν ⁻¹ᵁ V₀) →+* RMLevelTorsionQ0LatRing ... R_dvr` compatible with
`rmAugNullChartToFormalRingQ0` on `Γ(C0, V₀)` and sending `O`-constants to `constHom (ι_dvr o)`. -/
theorem exists_rmMinCompactAugSectionHom_to_dvr
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ₁ : Oˣ) (hζ₁ : ιO ζ₁ = zetaLevelTorsionComplex P e n r i)
    (ζ_T : Oˣ) (hζ_T : ιO ζ_T = zetaLevelComplex P e n r)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    {R_dvr : Type} [CommRing R_dvr] [IsDomain R_dvr] [IsDiscreteValuationRing R_dvr]
    (ι_dvr : O →+* R_dvr) (hι_dvr : Function.Injective ι_dvr) :
    ∃ φ : Γ(rmMinCompactAug X C_aug,
        (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ (rmAugC0Bundle C0).opens (Sum.inl 0)) →+*
        RMLevelTorsionQ0LatRing P he hn hr i R_dvr,
      Function.Injective φ ∧
      (∀ b : Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)),
        φ ((rmMinCompactAugToNull X C_aug).app ((rmAugC0Bundle C0).opens (Sum.inl 0)) b) =
          rmAugToTorsionQ0Lat P he hn hr i R_dvr
            (formalRingQ0Map _ _ _ ι_dvr (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0 b))) := by
  let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) := isDomain_formalRingQ0Lat
  let _ : IsIntegrallyClosed (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  obtain ⟨qExpK, hqExpK⟩ := exists_rmAugLevelQExpK he hn hr i hιO ζ₁ hζ₁ ζ_T hζ_T X C_aug
  let mapQ : RMLevelTorsionQ0Ring P he hn hr i O →+* RMLevelTorsionQ0LatRing P he hn hr i R_dvr :=
    (rmLevelTorsionQ0EquivLat P he hn hr i R_dvr).toRingHom.comp (formalRingQ0Map _ _ _ ι_dvr)
  have hmapQ_inj : Function.Injective mapQ := by
    intro a b hab
    apply Subtype.ext; apply FormalQSeries.ext; funext ν
    exact hι_dvr (congrArg (fun f : RMLevelTorsionQ0LatRing P he hn hr i R_dvr ↦ f.1.1.coeff ν) hab)
  let algDVR := algebraMap (RMLevelTorsionQ0LatRing P he hn hr i R_dvr)
    (FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R_dvr))
  let mapK : FractionRing (RMLevelTorsionQ0Ring P he hn hr i O) →+*
      FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) :=
    IsFractionRing.lift (g := algDVR.comp mapQ)
      ((IsFractionRing.injective (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) _).comp hmapQ_inj)
  let qExpK_dvr : C_aug.scheme.left.functionField →+*
      FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) := mapK.comp qExpK
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hV₀ : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let _ : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let _ : Algebra Γ(C0.scheme.left, V₀)
      Γ(Spec C_aug.scheme.left.functionField, D.genMap ⁻¹ᵁ V₀) :=
    (D.genMap.app V₀).hom.toAlgebra
  let φ_C0 : Γ(C0.scheme.left, V₀) →+* RMLevelTorsionQ0LatRing P he hn hr i R_dvr :=
    (rmAugToTorsionQ0Lat P he hn hr i R_dvr).comp
      ((formalRingQ0Map _ _ _ ι_dvr).comp (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0))
  have hmap_comm (f : FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) O) :
      mapQ (rmAugToTorsionQ0 P he hn hr i O f) =
        rmAugToTorsionQ0Lat P he hn hr i R_dvr (formalRingQ0Map _ _ _ ι_dvr f) := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change ι_dvr (formalQSeriesOfLe _ O f.1 |>.coeff ν) =
      (formalQSeriesOfLe _ R_dvr (TateCuspData.mapFormalQSeries ι_dvr f.1)).coeff ν
    dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmem, dite_eq_left hmem]; rfl
    · rw [dite_eq_right hmem, dite_eq_right hmem, map_zero]
  have hcomp : ∀ b : Γ(C0.scheme.left, V₀),
      qExpK_dvr (genMapAppPreimageEquivAny X C_aug (D.genMap.app V₀ b)) = algDVR (φ_C0 b) := by
    intro b
    rw [genMapAppPreimageEquivAny_comp_app X C_aug b]
    change mapK (qExpK (augC0ToFuncFieldAny X C_aug b)) = _
    rw [hqExpK b, IsFractionRing.lift_algebraMap, RingHom.comp_apply, hmap_comm]
    rfl
  let φ : Γ(rmMinCompactAug X C_aug, (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀) →+*
      RMLevelTorsionQ0LatRing P he hn hr i R_dvr :=
    (liftIntegralClosureHom φ_C0
      (qExpK_dvr.comp (genMapAppPreimageEquivAny X C_aug).toRingHom) hcomp).comp
      (D.genMap.normalizationObjIso hV₀).hom.hom
  refine ⟨φ, ?_, ?_⟩
  · intro x y hxy
    have h1 := liftIntegralClosureHom_spec φ_C0
      (qExpK_dvr.comp (genMapAppPreimageEquivAny X C_aug).toRingHom) hcomp
      ((D.genMap.normalizationObjIso hV₀).hom x)
    have h2 := liftIntegralClosureHom_spec φ_C0
      (qExpK_dvr.comp (genMapAppPreimageEquivAny X C_aug).toRingHom) hcomp
      ((D.genMap.normalizationObjIso hV₀).hom y)
    have hxy' : algDVR (φ x) = algDVR (φ y) := congrArg algDVR hxy
    have hval : ((D.genMap.normalizationObjIso hV₀).hom x).1 =
        ((D.genMap.normalizationObjIso hV₀).hom y).1 :=
      (genMapAppPreimageEquivAny X C_aug).injective
        (qExpK_dvr.injective (h1.symm.trans (hxy'.trans h2)))
    exact (ConcreteCategory.bijective_of_isIso (D.genMap.normalizationObjIso hV₀).hom).1
      (Subtype.ext hval)
  · intro b
    refine IsFractionRing.injective (RMLevelTorsionQ0LatRing P he hn hr i R_dvr)
      (FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R_dvr)) ?_
    have hs := liftIntegralClosureHom_spec φ_C0
      (qExpK_dvr.comp (genMapAppPreimageEquivAny X C_aug).toRingHom) hcomp
      ((D.genMap.normalizationObjIso hV₀).hom ((rmMinCompactAugToNull X C_aug).app V₀ b))
    have happ := D.genMap.fromNormalization_app hV₀
    have heq : ((D.genMap.normalizationObjIso hV₀).hom
        ((rmMinCompactAugToNull X C_aug).app V₀ b)).1 = (D.genMap.app V₀).hom b := by
      have hc := congrArg (· ≫ (D.genMap.normalizationObjIso hV₀).hom) happ
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc
      exact congrArg (fun f ↦ (f b).1) hc
    refine hs.trans ?_
    change qExpK_dvr (genMapAppPreimageEquivAny X C_aug _) = _
    rw [heq]; exact hcomp b

end GlobalMinCompactLift

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
