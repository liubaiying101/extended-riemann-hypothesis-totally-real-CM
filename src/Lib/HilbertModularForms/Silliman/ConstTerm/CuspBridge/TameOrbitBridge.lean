module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.CycAwayRingBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.ReducedClosureBaseIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeometricallyConnected
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

/-!
# Comparison Between `S2BaseChangePackage` and `Y_tame_unr` and Standard-`∞` Chart

Connects `Y_tame_unr U c` (for any `U : S7CommonUnramifiedSetup P p m_aux hpm` and
`c : NarrowClassGroup F`, with `2 ≤ [F : ℚ]`) to `S2BaseChangePackage`:
1. `tameGlobalSetupOfSetup`, `tameLocalSetupOfSetup`, `tamePkgOfSetup`: constructs the matching
   `S2BaseChangePackage` for component `c` of `U`.
2. `exists_yTameUnr_iso_pkg : (tamePkgOfSetup U hg c).Y_unr ≅ Y_tame_unr U c` over `oUnrEquivOfDvd`.
3. `standardCuspChart_Y_tame_unr` & `ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr`:
   standard-`∞` `FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c)` with Krull-dimension
   bound for `FormalCuspChartData.ofFiniteCover`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section TameBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

abbrev tameMT (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) : ℕ :=
  Nat.card (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))

abbrev tameD (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) : ℕ :=
  tameMT U c * U.G.M_glob * m_aux

theorem tame_dvd_left (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    U.G.M_glob * m_aux ∣ tameD U c :=
  ⟨tameMT U c, by dsimp only [tameD]; ring⟩

theorem tame_dvd_sq (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    tameD U c ∣ (U.G.M_glob * m_aux) * (U.G.M_glob * m_aux) := by
  obtain ⟨k, hk⟩ := U.G.hM_dvd_base c
  refine ⟨k * m_aux, ?_⟩
  dsimp only [tameD, tameMT]; rw [hk]; ring

theorem tame_not_dvd_D (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    ¬ p ∣ tameD U c := fun h ↦ by
  have hpMT : ¬ p ∣ tameMT U c := fun h' ↦ U.G.hpM (h'.trans (U.G.hM_dvd_base c))
  have h' : p ∣ tameMT U c * (U.G.M_glob * m_aux) := by rwa [← mul_assoc]
  exact ((Fact.out : p.Prime).dvd_mul.mp h').elim hpMT U.G.hpD

instance instNeZero_tameD (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    NeZero (tameD U c) :=
  ⟨mul_ne_zero (mul_ne_zero Nat.card_pos.ne' (NeZero.ne U.G.M_glob)) (NeZero.ne m_aux)⟩

/-- Matching `GlobalAugmentedSetup` over `OGlob (tameMT U c) U.G.M_glob m_aux` for component `c`. -/
def tameGlobalSetupOfSetup (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    GlobalAugmentedSetup (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.hr3 c) (U.G.hpad c) (U.G.i c)
      (U.G.h_deg c) U.G.M_glob m_aux :=
  mkGlobalAugmentedSetup (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.hr3 c) (U.G.hpad c) (U.G.i c)
    (U.G.h_deg c) U.G.M_glob m_aux

/-- Matching `LocalCompletionSetup` at the exact same prime `U.S.v` for component `c`. -/
abbrev tameLocalSetupOfSetup (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    LocalCompletionSetup (U.G.M_glob * m_aux) (tameD U c) p (tame_not_dvd_D U c) :=
  localCompletionSetupOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S

theorem tame_geometricallyConnected (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    let O := OGlob (tameMT U c) U.G.M_glob m_aux
    letI : IsDomain O := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : IsNoetherianRing O := isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
    GeometricallyConnected (pullback.snd
      (rmMinCompactAugBase (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := by
  let O := OGlob (tameMT U c) U.G.M_glob m_aux
  let : IsDomain O := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let : IsNoetherianRing O := isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let : Countable O := countable_cycAway (U.G.M_glob * m_aux) (tameD U c)
  have : CharZero O := charZero_cycAway (U.G.M_glob * m_aux) (tameD U c) (NeZero.ne _)
  obtain ⟨ζ', hζ'⟩ := exists_zetaLevelComplex'_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c) (U.G.i c)
    U.G.M_glob m_aux (U.G.hM_dvd_lev c)
  exact geometricallyConnected_rmMinCompactAug_genericFiber_general
    (cycAwayComplexHom_injective _ _ (NeZero.ne _)) ζ' hζ'
    (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug

/-- Matching `S2BaseChangePackage` for component `c` of `U`. -/
def tamePkgOfSetup (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    S2BaseChangePackage (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.hr3 c) (U.G.hpad c) (U.G.i c)
      (U.G.h_deg c) (tameGlobalSetupOfSetup U c) (tameLocalSetupOfSetup U c) :=
  mkS2BaseChangePackage (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.hr3 c) (U.G.hpad c)
    (U.G.i c) (U.G.h_deg c) hg (tameGlobalSetupOfSetup U c) (tameLocalSetupOfSetup U c)
    (tame_geometricallyConnected U c)

/-- Global scheme isomorphism `rmMinCompactAug Gc.X Gc.C_aug ≅ U.G.Y c` over `cycAwayIsoOfDvd`. -/
theorem exists_rmMinCompactAug_iso_global (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    let eO : U.G.OGlob ≃+* OGlob (tameMT U c) U.G.M_glob m_aux :=
      cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
    ∃ e : rmMinCompactAug (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug ≅
        U.G.Y c,
      e.hom ≫ U.G.sY c =
        rmMinCompactAugBase (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug ≫
          Spec.map (CommRingCat.ofHom eO.toRingHom) := by
  let N := U.G.M_glob * m_aux
  let D := tameD U c
  let eO : U.G.OGlob ≃+* OGlob (tameMT U c) U.G.M_glob m_aux :=
    cycAwayIsoOfDvd N D (tame_dvd_left U c) (tame_dvd_sq U c)
  let Gc := tameGlobalSetupOfSetup U c
  have hι_comp : Gc.ιO.comp eO.toRingHom = U.G.ιO := by
    rw [U.G.hιO_eq]; exact cycAwayComplexHom_comp_cycAwayIsoOfDvd N D (tame_dvd_left U c) (tame_dvd_sq U c)
  let fO : Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ≅ Spec (.of U.G.OGlob) :=
    specIsoOfRingEquiv eO
  have hp_base : Spec.map (CommRingCat.ofHom Gc.ιO) ≫ fO.hom =
      Spec.map (CommRingCat.ofHom U.G.ιO) := by
    dsimp only [fO, specIsoOfRingEquiv]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hι_comp]
  let prodIso (T' : Type) :
      ProjSpace T' ⨯ Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ≅
        ProjSpace T' ⨯ Spec (.of U.G.OGlob) :=
    Limits.prod.mapIso (Iso.refl _) fO
  have hprod_snd (T' : Type) : (prodIso T').hom ≫ Limits.prod.snd = Limits.prod.snd ≫ fO.hom :=
    Limits.prod.map_snd _ _
  have hpt_C0 (τ : HilbertHalfSpace F) :
      (rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          Gc.ιO τ).left ≫ (prodIso _).hom =
        (rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          U.G.ιO τ).left := by
    let p₁ := rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) Gc.ιO τ
    let p₂ := rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) U.G.ιO τ
    have hbase : (p₁.left ≫ (prodIso _).hom) ≫ prod.snd = p₂.left ≫ prod.snd :=
      (Category.assoc _ _ _).trans ((congrArg (p₁.left ≫ ·) (hprod_snd _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fO.hom) p₁.w).trans
          (hp_base.trans p₂.w.symm))))
    have hc1 := rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) Gc.ιO τ
    have hc2 := rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) U.G.ιO τ
    have hc1' : ((ProjSpace.hyperplaneBundle _).pull prod.fst).IsHomogeneousCoords
        (p₁.left ≫ (prodIso _).hom) (rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ) := by
      rw [IsHomogeneousCoords.pull_iff, Category.assoc]
      dsimp only [prodIso]
      rw [prod.mapIso_hom, prod.map_fst, Iso.refl_hom, Category.comp_id]
      exact IsHomogeneousCoords.pull_iff.mp hc1
    exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hc1' hc2
      (LineBundle.exists_landsIn _ _)
  obtain ⟨eC0, -, heC0_base, heC0_pt⟩ := exists_reducedClosureIso_of_baseIso fO hp_base
    (fun _ : Unit ↦ prodIso _) (fun _ ↦ hprod_snd _) (fun _ ↦ hpt_C0) (U.G.C0_aug c) Gc.C0_aug
  have hpt_C (ω : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1)))
      (τ : HilbertHalfSpace F) :
      (rmLevelCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          (U.G.i c) Gc.ιO ω τ).left ≫ (prodIso _).hom =
        (rmLevelCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          (U.G.i c) U.G.ιO ω τ).left := by
    let p₁ := rmLevelCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) Gc.ιO ω τ
    let p₂ := rmLevelCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) U.G.ιO ω τ
    have hbase : (p₁.left ≫ (prodIso _).hom) ≫ prod.snd = p₂.left ≫ prod.snd :=
      (Category.assoc _ _ _).trans ((congrArg (p₁.left ≫ ·) (hprod_snd _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fO.hom) p₁.w).trans
          (hp_base.trans p₂.w.symm))))
    have hc1 := rmLevelCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) Gc.ιO ω τ
    have hc2 := rmLevelCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) U.G.ιO ω τ
    have hc1' : ((ProjSpace.hyperplaneBundle _).pull prod.fst).IsHomogeneousCoords
        (p₁.left ≫ (prodIso _).hom)
        (fun s ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ s
          (rmLevelLift (P.t c) (U.G.e c) (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1)) τ ω)) := by
      rw [IsHomogeneousCoords.pull_iff, Category.assoc]
      dsimp only [prodIso]
      rw [prod.mapIso_hom, prod.map_fst, Iso.refl_hom, Category.comp_id]
      exact IsHomogeneousCoords.pull_iff.mp hc1
    exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hc1' hc2
      (LineBundle.exists_landsIn _ _)
  obtain ⟨eC, -, heC_base, heC_pt⟩ := exists_reducedClosureIso_of_baseIso fO hp_base
    (fun _ ↦ prodIso _) (fun _ ↦ hprod_snd _) hpt_C (U.G.C c) Gc.C
  let α_aug : ∀ b : Bool, (rmAugLevelTarget Gc.C Gc.C0_aug b).left ≅
      (rmAugLevelTarget (U.G.C c) (U.G.C0_aug c) b).left
    | false => eC
    | true => eC0
  obtain ⟨eCaug, heCaug_proj, -, -⟩ := exists_reducedClosureIso_of_baseIso fO hp_base α_aug
    (fun b ↦ by cases b <;> [exact heC_base; exact heC0_base])
    (fun b τ ↦ by cases b <;> [exact heC_pt τ; exact heC0_pt τ])
    (U.G.C_aug c) Gc.C_aug
  have heCaug_null : eCaug.hom ≫ (rmAugProjNull (U.G.C_aug c)).left =
      (rmAugProjNull Gc.C_aug).left ≫ eC0.hom := heCaug_proj true
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := isNoetherianRing_cycAway N D
  let : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway N D
  let D₁ := rmAugMinCompactData (U.G.X c) (U.G.C_aug c)
  let D₂ := rmAugMinCompactData Gc.X Gc.C_aug
  let eCaug' : D₂.X_up.left ≅ D₁.X_up.left := eCaug
  let eC0' : D₂.X_lo.left ≅ D₁.X_lo.left := eC0
  have heCaug'_null : eCaug'.hom ≫ D₁.π.left = D₂.π.left ≫ eC0'.hom := heCaug_null
  let : AlgebraicGeometry.IsIntegral D₁.X_up.left := D₁.integral_up
  let : AlgebraicGeometry.IsIntegral D₂.X_up.left := D₂.integral_up
  have : IsProper D₁.X_up.hom := D₁.proper_up
  have : IsProper D₂.X_up.hom := D₂.proper_up
  let : IsLocallyNoetherian D₁.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D₁.X_up.hom
  let : IsLocallyNoetherian D₂.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D₂.X_up.hom
  have hfin₁ : IsFinite D₁.genMap.fromNormalization := (D₁.isFinite_and_isProper_minCompact (U.G.hA3 c)).1
  have hfin₂ : IsFinite D₂.genMap.fromNormalization := (D₂.isFinite_and_isProper_minCompact Gc.hA3).1
  have : IsAffineHom D₁.genMap.fromNormalization := inferInstance
  have : IsAffineHom D₂.genMap.fromNormalization := inferInstance
  have hfin_inv : IsFinite eC0'.inv := MorphismProperty.of_isIso (P := @IsFinite) eC0'.inv
  have hfin_hom : IsFinite eC0'.hom := MorphismProperty.of_isIso (P := @IsFinite) eC0'.hom
  have : IsFinite (D₁.genMap.fromNormalization ≫ eC0'.inv) :=
    MorphismProperty.comp_mem @IsFinite _ _ hfin₁ hfin_inv
  have : IsFinite (D₂.genMap.fromNormalization ≫ eC0'.hom) :=
    MorphismProperty.comp_mem @IsFinite _ _ hfin₂ hfin_hom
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
    have h1 := congrArg (· ≫ eC0'.hom) (D₂.genMap.normalizationDesc_comp
      (Spec.map (dominantFunctionFieldMap eCaug'.hom) ≫ D₁.genMap.toNormalization)
      (D₁.genMap.fromNormalization ≫ eC0'.inv) (by rw [Category.assoc]; exact hyHom_sq.symm))
    simpa only [yHom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h1
  have hyInv_toLo : yInv ≫ D₂.genMap.fromNormalization = D₁.genMap.fromNormalization ≫ eC0'.inv := by
    have h1 := congrArg (· ≫ eC0'.inv) (D₁.genMap.normalizationDesc_comp
      (Spec.map (dominantFunctionFieldMap eCaug'.inv) ≫ D₂.genMap.toNormalization)
      (D₂.genMap.fromNormalization ≫ eC0'.hom) (by rw [Category.assoc]; exact hyInv_sq.symm))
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
      (by rw [Category.assoc, hyInv_toLo, ← Category.assoc, hyHom_toLo, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])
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
      (by rw [Category.assoc, hyHom_toLo, ← Category.assoc, hyInv_toLo, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])
      (Category.id_comp _)
  have heC0'_base : eC0'.hom ≫ D₁.X_lo.hom = D₂.X_lo.hom ≫ fO.hom := heC0_base
  refine ⟨⟨yHom, yInv, hy_hi, hy_ih⟩, ?_⟩
  change yHom ≫ (D₁.genMap.fromNormalization ≫ D₁.X_lo.hom) =
    (D₂.genMap.fromNormalization ≫ D₂.X_lo.hom) ≫ fO.hom
  rw [← Category.assoc, hyHom_toLo, Category.assoc, heC0'_base, ← Category.assoc]

/-- Canonical scheme isomorphism `(tamePkgOfSetup U hg c).Y_unr ≅ Y_tame_unr U c` over
`oUnrEquivOfDvd`. -/
theorem exists_yTameUnr_iso_pkg (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    ∃ e : (tamePkgOfSetup U hg c).Y_unr ≅ Y_tame_unr U c,
      e.hom ≫ sY_tame_unr U c =
        (tamePkgOfSetup U hg c).toBase_unr ≫
          Spec.map (CommRingCat.ofHom
            (oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S).toRingHom) := by
  let eO : U.G.OGlob ≃+* OGlob (tameMT U c) U.G.M_glob m_aux :=
    cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  let fO := specIsoOfRingEquiv eO
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let fUnr := specIsoOfRingEquiv eUnr
  obtain ⟨eY, heY_base⟩ := exists_rmMinCompactAug_iso_global U c
  have hfUnr_comm : fUnr.hom ≫ gUnr U =
      Spec.map (CommRingCat.ofHom (tameLocalSetupOfSetup U c).toUnr) ≫ fO.hom := by
    dsimp only [fUnr, fO, specIsoOfRingEquiv, gUnr]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
      (oUnrEquivOfDvd_toUnr (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S)
  exact ⟨pullbackIsoOfIso eY fUnr fO heY_base hfUnr_comm,
    pullbackIsoOfIso_hom_snd eY fUnr fO heY_base hfUnr_comm⟩

/-- **Unconditional standard-`∞` `FormalCuspChartData` on `Y_tame_unr U c`** transferred from
`S2BaseChangePackage` via `exists_yTameUnr_iso_pkg` and `chartMapBaseRing`. -/
def standardCuspChart_Y_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  letI : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  haveI : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let hpb :
      letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
        isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
        (Spec.map (CommRingCat.ofHom Sc.toUnr)) :=
    IsPullback.of_hasPullback _ _
  let exζ₁ := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (U.G.i c) U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right U.G.M_glob m_aux))
  let exζT := exists_zetaLevelComplex_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c)
    U.G.M_glob m_aux (U.G.hM_dvd_base c)
  let d : PkgStandardCuspData pkg :=
    (exists_pkgStandardCuspData pkg hpb exζ₁.choose exζ₁.choose_spec exζT.choose exζT.choose_spec).some
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d exζT.choose exζT.choose_spec
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let D_pkg_U := chartMapBaseRing D_pkg eUnr.symm rfl
  let eY := (exists_yTameUnr_iso_pkg U hg c).choose
  have heY : eY.hom ≫ sY_tame_unr U c =
      pkg.toBase_unr ≫ Spec.map (CommRingCat.ofHom eUnr.toRingHom) :=
    (exists_yTameUnr_iso_pkg U hg c).choose_spec
  chartOfOpenImmersion D_pkg_U eY.hom heY

/-- Unconditional Krull-dimension bound for `standardCuspChart_Y_tame_unr U hg c`, feeding
directly into `FormalCuspChartData.ofFiniteCover`. -/
theorem ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((Y_tame_unr U c).presheaf.stalk (standardCuspChart_Y_tame_unr U hg c).c) ≤
      ringKrullDim (standardCuspChart_Y_tame_unr U hg c).T := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  let : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let pkg := tamePkgOfSetup U hg c
  have : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  dsimp only [standardCuspChart_Y_tame_unr]
  exact le_trans (ringKrullDim_stalk_chartOfOpenImmersion _ _ _).le
    (ringKrullDim_chartMapBaseRing _ _ rfl
      (FormalCuspChartData.ringKrullDim_stalk_le_ofPkgStandardCuspData _ _ _ _ _))

end TameBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
