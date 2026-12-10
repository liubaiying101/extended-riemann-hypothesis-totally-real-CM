module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInst
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.CharZeroDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonFrontier
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamond
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Unconditional `S7CommonKeyFormulaPkg` and `U_c / O_unr` Hodge/Theta Sheaves

1. `mkS7CommonKeyFormulaPkg`: unconditional instantiation of `charZeroHodgeKeyUnitProp` on
   `S7CommonGlobalModels` across all narrow classes `c : NarrowClassGroup F` (all `p`, including `p = 2`).
2. Unramified curve `U_c / O_unr` projections, Hodge/theta sheaves (`unramifiedHodgeLine`,
   `unramifiedHalfThetaLine`, `unramifiedThetaLine`), Noetherian/normal/integral instances,
   base-change identification (`unramifiedHodgeLine_iso_pullback`), integral
   `L_0|_{U_c}^{⊗ (4·2^g)} ≅ L_Y|_{U_c}`, and generic-fiber morphism `unramifiedBasicOpenToGenFiber`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section CommonKeyFormulaPkg

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional `S7CommonKeyFormulaPkg M`:** instantiates `charZeroHodgeKeyUnitProp` on every
component `c : NarrowClassGroup F` over the common cyclotomic base `M.OGlob` (valid for ALL primes
`p`, including `p = 2`). -/
def mkS7CommonKeyFormulaPkg {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) : S7CommonKeyFormulaPkg M where
  keyFormula c :=
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    let hex := charZeroHodgeKeyUnitProp hg M.hιO (M.isUnit_card_base c) (M.X c) (M.C_aug c) (M.hA3 c)
    charZeroKeyFormulaPkg_of_hodgeKey (M.X c) (M.C_aug c) (M.hA3 c) hex.choose hex.choose_spec.1
      hex.choose_spec.2

theorem mkS7CommonKeyFormulaPkg_commonExp_pos {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) :
    0 < (mkS7CommonKeyFormulaPkg hg M).commonExp :=
  (mkS7CommonKeyFormulaPkg hg M).commonExp_pos

end CommonKeyFormulaPkg

section UnramifiedSheaves

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- First projection `U_c ⟶ augMinCompactOpen (U.G.X c) (U.G.C_aug c)`. -/
def unramifiedToOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    unramifiedCurve U c ⟶ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  pullback.fst
    ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
      rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))
    (unramifiedBaseMap U)

/-- Structure morphism `U_c ⟶ Spec U.S.OUnr`. -/
def unramifiedToBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    unramifiedCurve U c ⟶ Spec (.of U.S.OUnr) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  pullback.snd
    ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
      rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))
    (unramifiedBaseMap U)

/-- Hodge line bundle `ω_{U_c} := globalHodgeLine U_c A_c g` over `U_c / O_unr`. -/
def unramifiedHodgeLine (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    InvertibleSheaf (unramifiedCurve U c) :=
  globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F)

/-- Weight-`1/2` theta-null line bundle `L_0|_{U_c}` pulled back to `U_c / O_unr`. -/
def unramifiedHalfThetaLine (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    InvertibleSheaf (unramifiedCurve U c) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  (InvertibleSheaf.pullback (unramifiedToOpen U c)).obj
    (augMinCompactHalfThetaOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c))

/-- Ample theta-null line bundle `L_Y|_{U_c}` pulled back to `U_c / O_unr`. -/
def unramifiedThetaLine (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    InvertibleSheaf (unramifiedCurve U c) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  (InvertibleSheaf.pullback
      (unramifiedToOpen U c ≫ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι)).obj
    (augMinCompactThetaLine (U.G.X c) (U.G.C_aug c))

/-- `U_c` is locally Noetherian. -/
theorem isLocallyNoetherian_unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsLocallyNoetherian (unramifiedCurve U c) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsProper (rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)) :=
    (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).2
  have : LocallyOfFiniteType
      ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
        rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)) := inferInstance
  have : LocallyOfFiniteType (unramifiedToBase U c) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (unramifiedToBase U c)

/-- `U_c` is a normal scheme. -/
theorem isNormalScheme_unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsNormalScheme (unramifiedCurve U c) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  have : CharZero U.G.OGlob := U.G.charZero_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : Countable U.G.OGlob := U.G.countable_OGlob
  have : IsProper (rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)) :=
    (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).2
  have : IsNormalScheme (rmMinCompactAug (U.G.X c) (U.G.C_aug c)) :=
    isNormalScheme_rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  have : IsNormalScheme (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme :=
    IsNormalScheme.of_isOpenImmersion (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι
  exact isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot
    ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
      rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))

/-- `U_c` is integral whenever `Y_c` has geometrically connected generic fiber. -/
theorem isIntegral_unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F)
    (hgc : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      GeometricallyConnected (pullback.snd (U.G.sY c)
        (Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.G.KGlob))))) :
    AlgebraicGeometry.IsIntegral (unramifiedCurve U c) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  have : CharZero U.G.OGlob := U.G.charZero_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : Countable U.G.OGlob := U.G.countable_OGlob
  let Y := rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  let sY := rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)
  have : IsProper sY := (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).2
  have : IsNormalScheme Y := isNormalScheme_rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  let Y_unr := pullback sY (Spec.map (CommRingCat.ofHom U.S.toUnr))
  have : IsNormalScheme Y_unr :=
    isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot sY
  have : AlgebraicGeometry.IsIntegral Y := isIntegral_rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  have : IsDominant sY := isDominant_augMinCompactBase U.G.hιO (U.G.X c) (U.G.C_aug c)
  have : Flat sY := flat_rmMinBase U.G.hιO (U.G.X c) (U.G.C_aug c)
  have : Flat (pullback.snd sY (Spec.map (CommRingCat.ofHom U.S.toUnr))) := inferInstance
  have : AlgebraicGeometry.IsIntegral Y_unr :=
    isIntegral_pullback_of_geometricallyConnected_genericFiber U.S.toUnr U.S.toUnr_injective sY hgc
  let U₀ := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  let m : unramifiedCurve U c ⟶ Y_unr :=
    pullback.map (U₀.ι ≫ sY) (unramifiedBaseMap U) sY (Spec.map (CommRingCat.ofHom U.S.toUnr))
      U₀.ι (𝟙 _) (𝟙 _) (by simp) (by simp [unramifiedBaseMap])
  have hm_snd : m ≫ pullback.snd sY (Spec.map (CommRingCat.ofHom U.S.toUnr)) =
      unramifiedToBase U c :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hpb_m : IsPullback (unramifiedToOpen U c) m U₀.ι
      (pullback.fst sY (Spec.map (CommRingCat.ofHom U.S.toUnr))) :=
    IsPullback.of_bot
      (show IsPullback (unramifiedToOpen U c)
          (m ≫ pullback.snd sY (Spec.map (CommRingCat.ofHom U.S.toUnr)))
          (U₀.ι ≫ sY) (Spec.map (CommRingCat.ofHom U.S.toUnr)) by
        rw [hm_snd]; exact IsPullback.of_hasPullback (U₀.ι ≫ sY) (unramifiedBaseMap U))
      (by exact (pullback.lift_fst _ _ _).symm)
      (IsPullback.of_hasPullback sY _)
  have : IsOpenImmersion m := MorphismProperty.of_isPullback hpb_m inferInstance
  have hne_U₀ : Nonempty U₀ := nonempty_augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  have hη_mem : genericPoint Y ∈ U₀ := Scheme.genericPoint_mem U₀
  have hdom_u : IsDominant (unramifiedBaseMap U) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by simp [(RingHom.injective_iff_ker_eq_bot _).mp U.S.toUnr_injective])⟩
  have hgen_eq :
      ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
        rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)) ⟨genericPoint Y, hη_mem⟩ =
      (unramifiedBaseMap U) (genericPoint (Spec (.of U.S.OUnr))) := by
    change sY (genericPoint Y) = _
    exact (sY.genericPoint_eq_of_isDominant).trans
      (unramifiedBaseMap U).genericPoint_eq_of_isDominant.symm
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
      rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))
    (g := unramifiedBaseMap U)
    (⟨genericPoint Y, hη_mem⟩ : U₀.toScheme) (genericPoint (Spec (.of U.S.OUnr))) hgen_eq
  have : Nonempty (unramifiedCurve U c) := ⟨z⟩
  exact isIntegral_of_isOpenImmersion m

/-- Unconditional integrality of `unramifiedCurve (mkS7CommonUnramifiedSetup P p m_aux hpm) c`. -/
theorem isIntegral_unramifiedCurve_mk (P : PolarizationData F) (p m_aux : ℕ) [Fact p.Prime]
    [NeZero m_aux] (hpm : ¬ p ∣ m_aux) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (unramifiedCurve (mkS7CommonUnramifiedSetup P p m_aux hpm) c) :=
  isIntegral_unramifiedCurve (mkS7CommonUnramifiedSetup P p m_aux hpm) c
    (S7CommonGlobalModels.geometricallyConnected_genericFiber P p m_aux hpm c)

/-- Canonical identification `(unramifiedToOpen U c)^* ω_{U} ≅ ω_{U_c}` via `globalHodgeLine_baseChange`. -/
theorem unramifiedHodgeLine_iso_pullback (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    Nonempty (((InvertibleSheaf.pullback (unramifiedToOpen U c)).obj
        (augMinCompactHodgeOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c))).obj ≅
      (unramifiedHodgeLine U c).obj) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let φ := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (U.G.X c)).toOver.hom :=
    (U.G.X c).relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((rmAbelianScheme (U.G.X c)).baseChange (unramifiedToUab U c)).toOver.hom :=
    unramifiedSmooth U c
  have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback (unramifiedToOpen U c)).obj
        (augMinCompactHodgeOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c))) =
      LineBundleClass.mk (unramifiedHodgeLine U c) := by
    have h1 : LineBundleClass.mk (augMinCompactHodgeOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)) =
        LineBundleClass.pullback φ (LineBundleClass.mk
          (globalHodgeLine (U.G.X c).U_ab.toScheme (rmAbelianScheme (U.G.X c))
            (Module.finrank ℚ F))) := (LineBundleClass.pullback_mk _ _).symm
    rw [← LineBundleClass.pullback_mk, h1, LineBundleClass.pullback_comp, LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      (globalHodgeLine_baseChange (rmAbelianScheme (U.G.X c)) (Module.finrank ℚ F)
        (unramifiedToUab U c))
  exact LineBundleClass.mk_eq_mk_iff.mp hcls

/-- **Integral `L_0^{⊗ (4·2^g)} ≅ L_Y` over `U_c / O_unr` (ALL primes `p`, including `p = 2`).** -/
theorem unramifiedHalfThetaLine_pow_iso_thetaLine (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Nonempty ((TauCeti.tensorPow (unramifiedHalfThetaLine U c)
        (4 * 2 ^ Module.finrank ℚ F)).obj ≅
      (unramifiedThetaLine U c).obj) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let K := mkS7CommonKeyFormulaPkg hg U.G
  have h0 := (K.keyFormula c).halfTheta_pow_iso_thetaLine
  apply LineBundleClass.mk_eq_mk_iff.mp
  have hcls : LineBundleClass.mk (TauCeti.tensorPow
        (augMinCompactHalfThetaOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c))
        (4 * 2 ^ Module.finrank ℚ F)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι).obj
        (augMinCompactThetaLine (U.G.X c) (U.G.C_aug c))) := LineBundleClass.mk_eq_mk_iff.mpr h0
  have hp := congrArg (LineBundleClass.pullback (unramifiedToOpen U c)) hcls
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
    ← LineBundleClass.pullback_mk (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι,
    LineBundleClass.pullback_comp] at hp
  dsimp only [unramifiedHalfThetaLine, unramifiedThetaLine]
  rw [LineBundleClass.mk_tensorPow, ← LineBundleClass.pullback_mk (unramifiedToOpen U c),
    ← LineBundleClass.pullback_mk (unramifiedToOpen U c ≫ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι)]
  exact hp

/-- Canonical morphism from the generic fiber `D(ϖ) ⊆ U_c` (for any nonzero `ϖ ∈ 𝔪_{O_unr}`) to
`augMinCompactOpenGenFiber (U.G.X c) (U.G.C_aug c)`, valid for ALL primes `p` (including `p = 2`). -/
def unramifiedBasicOpenToGenFiber (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {ϖ : U.S.OUnr} (hϖ_mem : ϖ ∈ maximalIdeal U.S.OUnr) (hϖ_ne : ϖ ≠ 0) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    ((unramifiedCurve U c).basicOpen ((unramifiedToBase U c).appTop
      ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))).toScheme ⟶
      augMinCompactOpenGenFiber (U.G.X c) (U.G.C_aug c) := by
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let fϖ : Γ(unramifiedCurve U c, ⊤) :=
    (unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ)
  let D := (unramifiedCurve U c).basicOpen fϖ
  have hunit_D : ∀ a : U.G.OGlob⁰,
      IsUnit ((D.ι.appTop.hom.comp ((unramifiedToBase U c).appTop.hom.comp
        ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom.comp U.S.toUnr))) a.1) := by
    intro ⟨a, ha⟩
    have ha0 : U.S.toUnr a ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero ha (U.S.toUnr_injective (h0.trans (map_zero _).symm))
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible U.S.OUnr
    obtain ⟨n, hnu_ass⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hπ
    obtain ⟨u, hnu⟩ := hnu_ass.symm
    obtain ⟨k, hkv_ass⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖ_ne hπ
    obtain ⟨v, hkv⟩ := hkv_ass.symm
    have hk_pos : 0 < k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      rw [h0, pow_zero, one_mul] at hkv
      exact (IsLocalRing.maximalIdeal.isMaximal U.S.OUnr).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hϖ_mem (hkv ▸ v.isUnit))
    have hπ_dvd : π ∣ ϖ := ⟨π ^ (k - 1) * (v : U.S.OUnr), by
      rw [← hkv, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk_pos]⟩
    have hfϖ_u : IsUnit (D.ι.appTop fϖ) := by
      rw [Scheme.Opens.ι_appTop]
      have h := (unramifiedCurve U c).toRingedSpace.isUnit_res_basicOpen fϖ
      have him : D.ι ''ᵁ ⊤ = (unramifiedCurve U c).toRingedSpace.basicOpen fϖ := by
        ext x; exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
      have hmap : (unramifiedCurve U c).presheaf.map (homOfLE (by simp : D.ι ''ᵁ ⊤ ≤ ⊤)).op =
          (unramifiedCurve U c).toRingedSpace.presheaf.map
            (homOfLE ((unramifiedCurve U c).toRingedSpace.basicOpen_le fϖ)).op ≫
          (unramifiedCurve U c).presheaf.map (eqToHom him).op := by
        rw [← Functor.map_comp, ← op_comp]; rfl
      change IsUnit (((unramifiedCurve U c).presheaf.map (homOfLE _).op).hom fϖ)
      rw [hmap, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      exact h.map _
    let φO : U.S.OUnr →+* Γ(D.toScheme, ⊤) :=
      D.ι.appTop.hom.comp ((unramifiedToBase U c).appTop.hom.comp
        (Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom)
    have hπ_u : IsUnit (φO π) := isUnit_of_dvd_unit (map_dvd φO hπ_dvd) hfϖ_u
    change IsUnit (φO (U.S.toUnr a))
    rw [← hnu, map_mul, map_pow]
    exact (hπ_u.pow n).mul (u.isUnit.map φO)
  let φK : FractionRing U.G.OGlob →+* Γ(D.toScheme, ⊤) :=
    IsLocalization.lift (M := U.G.OGlob⁰) (S := FractionRing U.G.OGlob) hunit_D
  let φK_hom : CommRingCat.of (FractionRing U.G.OGlob) ⟶ Γ(D.toScheme, ⊤) :=
    CommRingCat.ofHom φK
  let toK : D.toScheme ⟶ Spec (.of (FractionRing U.G.OGlob)) :=
    D.toScheme.toSpecΓ ≫ Spec.map φK_hom
  refine pullback.lift (D.ι ≫ unramifiedToOpen U c) toK ?_
  rw [Category.assoc, Category.assoc, show unramifiedToOpen U c ≫
      (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
      rmMinCompactAugBase (U.G.X c) (U.G.C_aug c) =
      unramifiedToBase U c ≫ unramifiedBaseMap U from pullback.condition]
  let lhs : D.toScheme ⟶ Spec (.of U.G.OGlob) := D.ι ≫ unramifiedToBase U c ≫ unramifiedBaseMap U
  have hlhs : lhs = D.toScheme.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv ≫ lhs.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  change lhs = toK ≫ Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob (FractionRing U.G.OGlob)))
  rw [hlhs]
  dsimp only [toK]
  rw [Category.assoc]
  congr 1
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  change (D.ι.appTop.hom.comp ((unramifiedToBase U c).appTop.hom.comp
    ((unramifiedBaseMap U).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom))) a =
    φK (algebraMap U.G.OGlob (FractionRing U.G.OGlob) a)
  rw [IsLocalization.lift_eq (M := U.G.OGlob⁰) hunit_D a]
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom U.S.toUnr)) a
  change D.ι.appTop ((unramifiedToBase U c).appTop
    ((Spec.map (CommRingCat.ofHom U.S.toUnr)).appTop ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv a))) =
    D.ι.appTop ((unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv (U.S.toUnr a)))
  exact congrArg (fun x ↦ D.ι.appTop ((unramifiedToBase U c).appTop x)) hnat.symm

end UnramifiedSheaves

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
