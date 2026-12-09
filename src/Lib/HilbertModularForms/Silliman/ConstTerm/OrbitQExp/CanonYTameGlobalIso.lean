module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.ReducedClosureBaseIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitBridge
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

/-!
# Transparent Global & Unramified Isomorphisms `tamePkgOfSetup ≅ U.G.Y` (`CanonYTameGlobalIso`)

Exposes the global isomorphisms `eC0`, `eCaug`, `eY` between `tameGlobalSetupOfSetup U c` and
`U.G` at component `c`, keeping `heCaug_pt` and `heY_gen` transparent, together with the
base-changed isomorphism `canonYTameUnrIso : (tamePkgOfSetup U hg c).Y_unr ≅ Y_tame_unr U c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section AbstractBaseIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Complex point morphism `Spec ℂ ⟶ R.scheme.left` with explicit `Spec ℂ` domain (avoiding
`Over.mk` base-ring unification across distinct base rings). -/
def rcPointLeft {S : Scheme.{0}} {p₁ : Spec (.of ℂ) ⟶ S} {I Θ : Type} [Finite I] {X : I → Over S}
    {pts : ∀ i : I, Θ → (Over.mk p₁ ⟶ X i)} (R : ReducedClosure pts) (θ : Θ) :
    Spec (.of ℂ) ⟶ R.scheme.left :=
  (R.point θ).left

/-- Abstract ring-equivalence isomorphism between two augmented minimal compactifications
`rmMinCompactAug X₂ C_aug₂ ≅ rmMinCompactAug X₁ C_aug₁`, keeping `eC0`, `eCaug`, `heCaug_pt`,
and `heY_gen` transparent. -/
theorem exists_rmMinCompactAug_globalIso_of_ringEquiv
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂] [IsNoetherianRing O₁] [IsNoetherianRing O₂]
    (eO : O₁ ≃+* O₂) {ι₁ : O₁ →+* ℂ} {ι₂ : O₂ →+* ℂ} (hι : ι₂.comp eO.toRingHom = ι₁)
    {C₁ : RMLevelClosure P he hn hr hr1 i ι₁} {C0₁ : RMAugNullClosure P he hn hr hr1 ι₁}
    (X₁ : RMConcreteFamily P he hn hr hr1 i ι₁ C₁) (C_aug₁ : RMAugLevelClosure C₁ C0₁)
    (hfin₁ : IsFinite (rmMinCompactAugToNull X₁ C_aug₁))
    {C₂ : RMLevelClosure P he hn hr hr1 i ι₂} {C0₂ : RMAugNullClosure P he hn hr hr1 ι₂}
    (X₂ : RMConcreteFamily P he hn hr hr1 i ι₂ C₂) (C_aug₂ : RMAugLevelClosure C₂ C0₂)
    (hfin₂ : IsFinite (rmMinCompactAugToNull X₂ C_aug₂)) :
    letI : AlgebraicGeometry.IsIntegral C_aug₁.scheme.left := isIntegral_rmAugLevelClosure X₁ C_aug₁
    letI : AlgebraicGeometry.IsIntegral C_aug₂.scheme.left := isIntegral_rmAugLevelClosure X₂ C_aug₂
    ∃ (eC0 : C0₂.scheme.left ≅ C0₁.scheme.left)
      (eCaug : C_aug₂.scheme.left ≅ C_aug₁.scheme.left)
      (eY : rmMinCompactAug X₂ C_aug₂ ≅ rmMinCompactAug X₁ C_aug₁),
      eC0.hom ≫ C0₁.scheme.hom = C0₂.scheme.hom ≫ (specIsoOfRingEquiv eO).hom ∧
      (∀ τ : HilbertHalfSpace F, rcPointLeft C_aug₂ τ ≫ eCaug.hom = rcPointLeft C_aug₁ τ) ∧
      eCaug.hom ≫ (rmAugProjNull C_aug₁).left = (rmAugProjNull C_aug₂).left ≫ eC0.hom ∧
      eY.hom ≫ rmMinCompactAugToNull X₁ C_aug₁ = rmMinCompactAugToNull X₂ C_aug₂ ≫ eC0.hom ∧
      eY.hom ≫ rmMinCompactAugBase X₁ C_aug₁ =
        rmMinCompactAugBase X₂ C_aug₂ ≫ Spec.map (CommRingCat.ofHom eO.toRingHom) ∧
      letI : IsDominant eCaug.hom := ⟨eCaug.hom.homeomorph.surjective.denseRange⟩
      (rmAugMinCompactData X₂ C_aug₂).genMap.toNormalization ≫ eY.hom =
        Spec.map (dominantFunctionFieldMap eCaug.hom) ≫
          (rmAugMinCompactData X₁ C_aug₁).genMap.toNormalization := by
  let fO : Spec (.of O₂) ≅ Spec (.of O₁) := specIsoOfRingEquiv eO
  have hp_base : Spec.map (CommRingCat.ofHom ι₂) ≫ fO.hom = Spec.map (CommRingCat.ofHom ι₁) := by
    dsimp only [fO, specIsoOfRingEquiv]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hι]
  let prodIso (T' : Type) : ProjSpace T' ⨯ Spec (.of O₂) ≅ ProjSpace T' ⨯ Spec (.of O₁) :=
    Limits.prod.mapIso (Iso.refl _) fO
  have hprod_snd (T' : Type) : (prodIso T').hom ≫ Limits.prod.snd = Limits.prod.snd ≫ fO.hom :=
    Limits.prod.map_snd _ _
  have hpt_C0 (τ : HilbertHalfSpace F) :
      (rmAugNullCoordPoint P he hn hr hr1 ι₂ τ).left ≫ (prodIso _).hom =
        (rmAugNullCoordPoint P he hn hr hr1 ι₁ τ).left := by
    let p₁ := rmAugNullCoordPoint P he hn hr hr1 ι₂ τ
    let p₂ := rmAugNullCoordPoint P he hn hr hr1 ι₁ τ
    have hbase : (p₁.left ≫ (prodIso _).hom) ≫ prod.snd = p₂.left ≫ prod.snd :=
      (Category.assoc _ _ _).trans ((congrArg (p₁.left ≫ ·) (hprod_snd _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fO.hom) p₁.w).trans (hp_base.trans p₂.w.symm))))
    have hc1 := rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ι₂ τ
    have hc2 := rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ι₁ τ
    have hc1' : ((ProjSpace.hyperplaneBundle _).pull prod.fst).IsHomogeneousCoords (p₁.left ≫ (prodIso _).hom)
        (rmAugNullCoords P e n r τ) := by
      rw [IsHomogeneousCoords.pull_iff, Category.assoc]
      dsimp only [prodIso]; rw [prod.mapIso_hom, prod.map_fst, Iso.refl_hom, Category.comp_id]
      exact IsHomogeneousCoords.pull_iff.mp hc1
    exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hc1' hc2 (LineBundle.exists_landsIn _ _)
  obtain ⟨eC0, -, heC0_base, heC0_pt⟩ := exists_reducedClosureIso_of_baseIso fO hp_base
    (fun _ : Unit ↦ prodIso _) (fun _ ↦ hprod_snd _) (fun _ ↦ hpt_C0) C0₁ C0₂
  have hpt_C (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
      (rmLevelCoordPoint P he hn hr hr1 i ι₂ ω τ).left ≫ (prodIso _).hom =
        (rmLevelCoordPoint P he hn hr hr1 i ι₁ ω τ).left := by
    let p₁ := rmLevelCoordPoint P he hn hr hr1 i ι₂ ω τ
    let p₂ := rmLevelCoordPoint P he hn hr hr1 i ι₁ ω τ
    have hbase : (p₁.left ≫ (prodIso _).hom) ≫ prod.snd = p₂.left ≫ prod.snd :=
      (Category.assoc _ _ _).trans ((congrArg (p₁.left ≫ ·) (hprod_snd _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fO.hom) p₁.w).trans (hp_base.trans p₂.w.symm))))
    have hc1 := rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι₂ ω τ
    have hc2 := rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι₁ ω τ
    have hc1' : ((ProjSpace.hyperplaneBundle _).pull prod.fst).IsHomogeneousCoords (p₁.left ≫ (prodIso _).hom)
        (fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
      rw [IsHomogeneousCoords.pull_iff, Category.assoc]
      dsimp only [prodIso]; rw [prod.mapIso_hom, prod.map_fst, Iso.refl_hom, Category.comp_id]
      exact IsHomogeneousCoords.pull_iff.mp hc1
    exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hc1' hc2 (LineBundle.exists_landsIn _ _)
  obtain ⟨eC, -, heC_base, heC_pt⟩ := exists_reducedClosureIso_of_baseIso fO hp_base
    (fun _ ↦ prodIso _) (fun _ ↦ hprod_snd _) hpt_C C₁ C₂
  let α_aug : ∀ b : Bool, (rmAugLevelTarget C₂ C0₂ b).left ≅ (rmAugLevelTarget C₁ C0₁ b).left
    | false => eC | true => eC0
  obtain ⟨eCaug, heCaug_proj, -, heCaug_pt⟩ := exists_reducedClosureIso_of_baseIso fO hp_base α_aug
    (fun b ↦ by cases b <;> [exact heC_base; exact heC0_base])
    (fun b τ ↦ by cases b <;> [exact heC_pt τ; exact heC0_pt τ]) C_aug₁ C_aug₂
  have heCaug_null : eCaug.hom ≫ (rmAugProjNull C_aug₁).left = (rmAugProjNull C_aug₂).left ≫ eC0.hom :=
    heCaug_proj true
  let : AlgebraicGeometry.IsIntegral C_aug₁.scheme.left := isIntegral_rmAugLevelClosure X₁ C_aug₁
  let : AlgebraicGeometry.IsIntegral C_aug₂.scheme.left := isIntegral_rmAugLevelClosure X₂ C_aug₂
  let D₁ := rmAugMinCompactData X₁ C_aug₁
  let D₂ := rmAugMinCompactData X₂ C_aug₂
  let eCaug' : D₂.X_up.left ≅ D₁.X_up.left := eCaug
  let eC0' : D₂.X_lo.left ≅ D₁.X_lo.left := eC0
  have heCaug'_null : eCaug'.hom ≫ D₁.π.left = D₂.π.left ≫ eC0'.hom := heCaug_null
  have : IsProper D₁.X_up.hom := D₁.proper_up; have : IsProper D₂.X_up.hom := D₂.proper_up
  let : IsLocallyNoetherian D₁.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D₁.X_up.hom
  let : IsLocallyNoetherian D₂.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D₂.X_up.hom
  have : IsFinite D₁.genMap.fromNormalization := hfin₁
  have : IsFinite D₂.genMap.fromNormalization := hfin₂
  have : IsAffineHom D₁.genMap.fromNormalization := inferInstance
  have : IsAffineHom D₂.genMap.fromNormalization := inferInstance
  have : IsFinite (D₁.genMap.fromNormalization ≫ eC0'.inv) :=
    MorphismProperty.comp_mem @IsFinite _ _ hfin₁ (MorphismProperty.of_isIso (P := @IsFinite) eC0'.inv)
  have : IsFinite (D₂.genMap.fromNormalization ≫ eC0'.hom) :=
    MorphismProperty.comp_mem @IsFinite _ _ hfin₂ (MorphismProperty.of_isIso (P := @IsFinite) eC0'.hom)
  have : IsIntegralHom (D₁.genMap.fromNormalization ≫ eC0'.inv) := inferInstance
  have : IsIntegralHom (D₂.genMap.fromNormalization ≫ eC0'.hom) := inferInstance
  have : IsDominant eCaug'.hom := ⟨eCaug'.hom.homeomorph.surjective.denseRange⟩
  have : IsDominant eCaug'.inv := ⟨eCaug'.inv.homeomorph.surjective.denseRange⟩
  have hgen₁₂ : Spec.map (dominantFunctionFieldMap eCaug'.hom) ≫ D₁.genMap ≫ eC0'.inv = D₂.genMap := by
    dsimp only [MinCompactData.genMap]
    rw [← Category.assoc, ← Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk,
      Category.assoc, Category.assoc, ← Category.assoc eCaug'.hom, heCaug'_null, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hgen₂₁ : Spec.map (dominantFunctionFieldMap eCaug'.inv) ≫ D₂.genMap ≫ eC0'.hom = D₁.genMap := by
    have hinv_null : eCaug'.inv ≫ D₂.π.left = D₁.π.left ≫ eC0'.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, heCaug'_null, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [MinCompactData.genMap]
    rw [← Category.assoc, ← Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk,
      Category.assoc, Category.assoc, ← Category.assoc eCaug'.inv, hinv_null, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hyHom_sq : Spec.map (dominantFunctionFieldMap eCaug'.hom) ≫ D₁.genMap.toNormalization ≫
      (D₁.genMap.fromNormalization ≫ eC0'.inv) = D₂.genMap := by
    rw [← Category.assoc D₁.genMap.toNormalization, D₁.genMap.toNormalization_fromNormalization, hgen₁₂]
  have hyInv_sq : Spec.map (dominantFunctionFieldMap eCaug'.inv) ≫ D₂.genMap.toNormalization ≫
      (D₂.genMap.fromNormalization ≫ eC0'.hom) = D₁.genMap := by
    rw [← Category.assoc D₂.genMap.toNormalization, D₂.genMap.toNormalization_fromNormalization, hgen₂₁]
  let yHom : D₂.genMap.normalization ⟶ D₁.genMap.normalization :=
    D₂.genMap.normalizationDesc (Spec.map (dominantFunctionFieldMap eCaug'.hom) ≫ D₁.genMap.toNormalization)
      (D₁.genMap.fromNormalization ≫ eC0'.inv) (by rw [Category.assoc]; exact hyHom_sq.symm)
  let yInv : D₁.genMap.normalization ⟶ D₂.genMap.normalization :=
    D₁.genMap.normalizationDesc (Spec.map (dominantFunctionFieldMap eCaug'.inv) ≫ D₂.genMap.toNormalization)
      (D₂.genMap.fromNormalization ≫ eC0'.hom) (by rw [Category.assoc]; exact hyInv_sq.symm)
  have hyHom_toLo : yHom ≫ D₁.genMap.fromNormalization = D₂.genMap.fromNormalization ≫ eC0'.hom := by
    have h1 := congrArg (· ≫ eC0'.hom) (D₂.genMap.normalizationDesc_comp _ _ (by rw [Category.assoc]; exact hyHom_sq.symm))
    simpa only [yHom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h1
  have hyInv_toLo : yInv ≫ D₂.genMap.fromNormalization = D₁.genMap.fromNormalization ≫ eC0'.inv := by
    have h1 := congrArg (· ≫ eC0'.inv) (D₁.genMap.normalizationDesc_comp _ _ (by rw [Category.assoc]; exact hyInv_sq.symm))
    simpa only [yInv, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h1
  have hy_hi : yHom ≫ yInv = 𝟙 D₂.genMap.normalization :=
    Scheme.Hom.normalization.hom_ext D₂.genMap (yHom ≫ yInv) (𝟙 _) D₂.genMap.fromNormalization
      (by
        dsimp only [yHom, yInv]
        rw [← Category.assoc, D₂.genMap.toNormalization_normalizationDesc, Category.assoc,
          D₁.genMap.toNormalization_normalizationDesc, ← Category.assoc, ← Spec.map_comp,
          ← dominantFunctionFieldMap_comp]
        have hdom : dominantFunctionFieldMap (eCaug'.hom ≫ eCaug'.inv) =
            dominantFunctionFieldMap (𝟙 D₂.X_up.left) := by congr 1; exact eCaug'.hom_inv_id
        rw [hdom, dominantFunctionFieldMap_id, Spec.map_id, Category.id_comp, Category.comp_id])
      (by rw [Category.assoc, hyInv_toLo, ← Category.assoc, hyHom_toLo, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (Category.id_comp _)
  have hy_ih : yInv ≫ yHom = 𝟙 D₁.genMap.normalization :=
    Scheme.Hom.normalization.hom_ext D₁.genMap (yInv ≫ yHom) (𝟙 _) D₁.genMap.fromNormalization
      (by
        dsimp only [yHom, yInv]
        rw [← Category.assoc, D₁.genMap.toNormalization_normalizationDesc, Category.assoc,
          D₂.genMap.toNormalization_normalizationDesc, ← Category.assoc, ← Spec.map_comp,
          ← dominantFunctionFieldMap_comp]
        have hdom : dominantFunctionFieldMap (eCaug'.inv ≫ eCaug'.hom) =
            dominantFunctionFieldMap (𝟙 D₁.X_up.left) := by congr 1; exact eCaug'.inv_hom_id
        rw [hdom, dominantFunctionFieldMap_id, Spec.map_id, Category.id_comp, Category.comp_id])
      (by rw [Category.assoc, hyHom_toLo, ← Category.assoc, hyInv_toLo, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (Category.id_comp _)
  have heC0'_base : eC0'.hom ≫ D₁.X_lo.hom = D₂.X_lo.hom ≫ fO.hom := heC0_base
  refine ⟨eC0, eCaug, ⟨yHom, yInv, hy_hi, hy_ih⟩, heC0_base, heCaug_pt, heCaug_null, hyHom_toLo, ?_, ?_⟩
  · change yHom ≫ (D₁.genMap.fromNormalization ≫ D₁.X_lo.hom) = (D₂.genMap.fromNormalization ≫ D₂.X_lo.hom) ≫ fO.hom
    rw [← Category.assoc, hyHom_toLo, Category.assoc, heC0'_base, ← Category.assoc]
  · exact D₂.genMap.toNormalization_normalizationDesc
      (Spec.map (dominantFunctionFieldMap eCaug'.hom) ≫ D₁.genMap.toNormalization)
      (D₁.genMap.fromNormalization ≫ eC0'.inv) (by rw [Category.assoc]; exact hyHom_sq.symm)

end AbstractBaseIso

section CanonYTameGlobalIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Transparent global isomorphism package between `tameGlobalSetupOfSetup U c` and `U.G` at `c`,
exposing `eCaug`, `heCaug_pt`, and `heY_gen`. -/
structure CanonYTameGlobalIso (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Type 1 where
  eC0 : (tameGlobalSetupOfSetup U c).C0_aug.scheme.left ≅ (U.G.C0_aug c).scheme.left
  eCaug : (tameGlobalSetupOfSetup U c).C_aug.scheme.left ≅ (U.G.C_aug c).scheme.left
  eY : rmMinCompactAug (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug ≅ U.G.Y c
  heC0_base : eC0.hom ≫ (U.G.C0_aug c).scheme.hom =
    (tameGlobalSetupOfSetup U c).C0_aug.scheme.hom ≫
      (specIsoOfRingEquiv (cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c)
        (tame_dvd_left U c) (tame_dvd_sq U c))).hom
  heCaug_pt : ∀ τ : HilbertHalfSpace F,
    rcPointLeft (tameGlobalSetupOfSetup U c).C_aug τ ≫ eCaug.hom = rcPointLeft (U.G.C_aug c) τ
  heCaug_null : eCaug.hom ≫ (rmAugProjNull (U.G.C_aug c)).left =
    (rmAugProjNull (tameGlobalSetupOfSetup U c).C_aug).left ≫ eC0.hom
  heY_toLo : eY.hom ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) =
    rmMinCompactAugToNull (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug ≫ eC0.hom
  heY_base : eY.hom ≫ U.G.sY c =
    rmMinCompactAugBase (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug ≫
      Spec.map (CommRingCat.ofHom (cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c)
        (tame_dvd_left U c) (tame_dvd_sq U c)).toRingHom)
  heY_gen :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left :=
      isIntegral_rmAugLevelClosure (U.G.X c) (U.G.C_aug c)
    letI : AlgebraicGeometry.IsIntegral (tameGlobalSetupOfSetup U c).C_aug.scheme.left :=
      isIntegral_rmAugLevelClosure (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug
    letI : IsDominant eCaug.hom := ⟨eCaug.hom.homeomorph.surjective.denseRange⟩
    (rmAugMinCompactData (tameGlobalSetupOfSetup U c).X
        (tameGlobalSetupOfSetup U c).C_aug).genMap.toNormalization ≫ eY.hom =
      Spec.map (dominantFunctionFieldMap eCaug.hom) ≫
        (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization

/-- Constructs `CanonYTameGlobalIso U c` unconditionally. -/
theorem exists_canonYTameGlobalIso (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Nonempty (CanonYTameGlobalIso U c) := by
  let N := U.G.M_glob * m_aux; let D := tameD U c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := isNoetherianRing_cycAway N D
  let : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway N D
  let eO : U.G.OGlob ≃+* OGlob (tameMT U c) U.G.M_glob m_aux :=
    cycAwayIsoOfDvd N D (tame_dvd_left U c) (tame_dvd_sq U c)
  have hι : (tameGlobalSetupOfSetup U c).ιO.comp eO.toRingHom = U.G.ιO := by
    rw [U.G.hιO_eq]; exact cycAwayComplexHom_comp_cycAwayIsoOfDvd N D (tame_dvd_left U c) (tame_dvd_sq U c)
  obtain ⟨eC0, eCaug, eY, h1, h2, h3, h4, h5, h6⟩ :=
    exists_rmMinCompactAug_globalIso_of_ringEquiv eO hι (U.G.X c) (U.G.C_aug c)
      (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).1
      (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug
      (isFinite_and_isProper_rmMinCompactAug (tameGlobalSetupOfSetup U c).X
        (tameGlobalSetupOfSetup U c).C_aug (tameGlobalSetupOfSetup U c).hA3).1
  exact ⟨⟨eC0, eCaug, eY, h1, h2, h3, h4, h5, h6⟩⟩

/-- Base-changed isomorphism `(tamePkgOfSetup U hg c).Y_unr ≅ Y_tame_unr U c` built transparently
from `iso : CanonYTameGlobalIso U c`. -/
def canonYTameUnrIso (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) (iso : CanonYTameGlobalIso U c) :
    (tamePkgOfSetup U hg c).Y_unr ≅ Y_tame_unr U c :=
  let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  pullbackIsoOfIso iso.eY (specIsoOfRingEquiv eUnr) (specIsoOfRingEquiv eO) iso.heY_base (by
    dsimp only [specIsoOfRingEquiv, gUnr]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
      (oUnrEquivOfDvd_toUnr (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S))

lemma canonYTameUnrIso_hom_snd (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) (iso : CanonYTameGlobalIso U c) :
    (canonYTameUnrIso U hg c iso).hom ≫ sY_tame_unr U c =
      (tamePkgOfSetup U hg c).toBase_unr ≫
        Spec.map (CommRingCat.ofHom
          (oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S).toRingHom) :=
  pullback.lift_snd _ _ _

lemma canonYTameUnrIso_hom_fst (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) (iso : CanonYTameGlobalIso U c) :
    (canonYTameUnrIso U hg c iso).hom ≫ prY_tame_unr U c =
      (tamePkgOfSetup U hg c).p_unr ≫ iso.eY.hom :=
  pullback.lift_fst _ _ _

end CanonYTameGlobalIso

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
