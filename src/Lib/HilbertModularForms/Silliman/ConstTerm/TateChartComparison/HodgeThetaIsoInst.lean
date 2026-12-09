module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorFamily
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaIsoO
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ExplicitGlueIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.Unconditional
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Mathlib.Tactic.HaveI

/-!
# Hodge–Theta Power Isomorphism on `unramifiedCurve U c`

Extracts an explicit exponent `N > 0` and integral isomorphism
`e_unr : ω_{U_c}^{⊗ N} ≅ L_{θ, U_c}^{⊗ (2 * N)}` on `unramifiedCurve U c` over `Spec U.S.OUnr`
from `exists_integral_hodge_theta_iso_unramified` (valid for all primes `p`, including `p = 2`),
identifies both sides with pullbacks of `rmHodgeLine (U.G.X c)` and `rmThetaNullLine (U.G.X c)`
along `unramifiedToUab U c`, and pulls back along any `ι_unr : U_f ⟶ unramifiedCurve U c`
(with `ι_unr ≫ unramifiedToUab U c = ι_f`) to build the trivialisation
`formalHodgePowTriv_of_unramified : (ι_f^* (rmHodgeLine (U.G.X c)))^{⊗ N} ≅ 𝟙_{U_f}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section UnramifiedIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Explicit positive exponent `N > 0` from `exists_integral_hodge_theta_iso_unramified`
on `unramifiedCurve U c` (valid for all primes `p`, including `p = 2`). -/
def unramifiedHodgeThetaExp (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] : ℕ :=
  (exists_integral_hodge_theta_iso_unramified hg U c).choose

lemma unramifiedHodgeThetaExp_pos (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    0 < unramifiedHodgeThetaExp hg U c :=
  (exists_integral_hodge_theta_iso_unramified hg U c).choose_spec.1

/-- Explicit integral Hodge–Theta power isomorphism
`unramifiedHodgeLine U c ^⊗ N ≅ unramifiedHalfThetaLine U c ^⊗ (2 * N)` on
`unramifiedCurve U c` over `Spec U.S.OUnr`. -/
def unramifiedHodgeThetaBundleIso (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    TauCeti.tensorPow (unramifiedHodgeLine U c) (unramifiedHodgeThetaExp hg U c) ≅
      TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * unramifiedHodgeThetaExp hg U c) :=
  ObjectProperty.isoMk _
    (Classical.choice (exists_integral_hodge_theta_iso_unramified hg U c).choose_spec.2.1)

/-- Explicit `InvertibleSheaf` isomorphism identifying `(unramifiedToUab U c)^* (rmHodgeLine X)`
with `unramifiedHodgeLine U c`. -/
def unramifiedHodgeLineIsoPullback (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        (rmAbelianScheme (U.G.X c)).toOver.hom := (U.G.X c).relDim
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        (unramifiedAbelian U c).toOver.hom := unramifiedSmooth U c
    (InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmHodgeLine (U.G.X c)) ≅
      unramifiedHodgeLine U c :=
  letI : SmoothOfRelativeDimension (Module.finrank ℚ F)
      (rmAbelianScheme (U.G.X c)).toOver.hom := (U.G.X c).relDim
  letI : SmoothOfRelativeDimension (Module.finrank ℚ F)
      (unramifiedAbelian U c).toOver.hom := unramifiedSmooth U c
  globalHodgeLineBaseChangeIso (unramifiedToUab U c) (rmAbelianScheme (U.G.X c))
    (Module.finrank ℚ F)

/-- Explicit `InvertibleSheaf` isomorphism identifying `unramifiedHalfThetaLine U c` with
`(unramifiedToUab U c)^* (rmThetaNullLine (U.G.X c))`. -/
def unramifiedHalfThetaLineIsoPullback (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    unramifiedHalfThetaLine U c ≅
      (InvertibleSheaf.pullback (unramifiedToUab U c)).obj (rmThetaNullLine (U.G.X c)) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let φ := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
  let π := rmThetaNullProj (U.G.X c)
  let O1 := projSpaceTwistingSheafOne _
  let hfac : unramifiedToOpen U c ≫ (φ ≫ π) = unramifiedToUab U c ≫ π :=
    (Category.assoc _ _ _).symm
  (InvertibleSheaf.pullbackComp (unramifiedToOpen U c) (φ ≫ π)).app O1 ≪≫
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj O1) hfac) ≪≫
    ((InvertibleSheaf.pullbackComp (unramifiedToUab U c) π).app O1).symm

/-- Integral Hodge–Theta power isomorphism transferred directly onto the pullbacks of
`rmHodgeLine (U.G.X c)` and `rmThetaNullLine (U.G.X c)` along `unramifiedToUab U c`. -/
def unramifiedPullbackHodgeThetaIso (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj
        (rmHodgeLine (U.G.X c))) (unramifiedHodgeThetaExp hg U c) ≅
      TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj
        (rmThetaNullLine (U.G.X c))) (2 * unramifiedHodgeThetaExp hg U c) :=
  TauCeti.tensorPowMapIso (unramifiedHodgeLineIsoPullback U c) _ ≪≫
    unramifiedHodgeThetaBundleIso hg U c ≪≫
    TauCeti.tensorPowMapIso (unramifiedHalfThetaLineIsoPullback U c) _

end UnramifiedIso

section FormalPullbackTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Pullback of `unramifiedPullbackHodgeThetaIso` along any morphism
`ι_unr : U_f ⟶ unramifiedCurve U c` factoring `ι_f : U_f ⟶ (U.G.X c).U_ab.toScheme`
as `ι_unr ≫ unramifiedToUab U c = ι_f`. -/
def formalHodgePowThetaIso (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {U_f : Scheme.{0}} (ι_unr : U_f ⟶ unramifiedCurve U c)
    {ι_f : U_f ⟶ (U.G.X c).U_ab.toScheme} (hfac : ι_unr ≫ unramifiedToUab U c = ι_f) :
    TauCeti.tensorPow ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c)))
        (unramifiedHodgeThetaExp hg U c) ≅
      TauCeti.tensorPow ((InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine (U.G.X c)))
        (2 * unramifiedHodgeThetaExp hg U c) :=
  let N := unramifiedHodgeThetaExp hg U c
  let p_u := unramifiedToUab U c
  let isoH : (InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c)) ≅
      (InvertibleSheaf.pullback ι_unr).obj
        ((InvertibleSheaf.pullback p_u).obj (rmHodgeLine (U.G.X c))) :=
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj _) hfac.symm) ≪≫
      ((InvertibleSheaf.pullbackComp ι_unr p_u).app (rmHodgeLine (U.G.X c))).symm
  let isoθ : (InvertibleSheaf.pullback ι_unr).obj
        ((InvertibleSheaf.pullback p_u).obj (rmThetaNullLine (U.G.X c))) ≅
      (InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine (U.G.X c)) :=
    (InvertibleSheaf.pullbackComp ι_unr p_u).app (rmThetaNullLine (U.G.X c)) ≪≫
      eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj _) hfac)
  TauCeti.tensorPowMapIso isoH N ≪≫
    (monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) _ N).symm ≪≫
    (InvertibleSheaf.pullback ι_unr).mapIso (unramifiedPullbackHodgeThetaIso hg U c) ≪≫
    monoidalTensorPowIso (InvertibleSheaf.pullback ι_unr) _ (2 * N) ≪≫
    TauCeti.tensorPowMapIso isoθ (2 * N)

/-- Global tensor-power trivialisation `(ι_f^* (rmHodgeLine (U.G.X c)))^{⊗ N} ≅ 𝟙_{U_f}`
obtained from `unramifiedPullbackHodgeThetaIso` via a factorization `ι_unr ≫ unramifiedToUab U c = ι_f`
and a nowhere-vanishing theta coordinate `ctx.m₀` on `U_f`. -/
def formalHodgePowTriv_of_unramified (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {U_f : Scheme.{0}} (ι_unr : U_f ⟶ unramifiedCurve U c)
    {ι_f : U_f ⟶ (U.G.X c).U_ab.toScheme} (hfac : ι_unr ≫ unramifiedToUab U c = ι_f)
    (ctx : RMChartMinorCtx (U.G.X c) ι_f) :
    TauCeti.tensorPow ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c))).obj
        (unramifiedHodgeThetaExp hg U c) ≅
      (𝟙_ U_f.Modules : U_f.Modules) :=
  let N := unramifiedHodgeThetaExp hg U c
  let L_θf := (InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine (U.G.X c))
  let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f (rmThetaNullLine (U.G.X c)) ⊤ (by simp)
    (thetaNullCoordSection (rmThetaNullProj (U.G.X c)) ctx.m₀)
  let e_θ : L_θf ≅ 𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
    ObjectProperty.isoMk _ (isoUnitOfGenerator L_θf.obj s_θ (formalThetaNull_nonvanishing ctx)).symm
  let iso_inv : TauCeti.tensorPow
        ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c))) N ≅
      𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
    formalHodgePowThetaIso hg U c ι_unr hfac ≪≫
      TauCeti.tensorPowMapIso e_θ (2 * N) ≪≫
      TauCeti.tensorPowUnitIso (2 * N)
  (eqToIso (AlgebraicGeometry.InvertibleSheaf.tensorPow_obj _ N)).symm ≪≫
    (ObjectProperty.ι _).mapIso iso_inv

end FormalPullbackTriv

section TrueSetupAlias

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Integrality of `unramifiedCurve (mkTrueSetup P p 𝔫) c` discharged unconditionally. -/
lemma isIntegral_unramifiedCurve_trueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (unramifiedCurve (mkTrueSetup P p 𝔫) c) :=
  isIntegral_unramifiedCurve_mk P p (mAuxTrue p 𝔫) (not_dvd_mAuxTrue p 𝔫) c

end TrueSetupAlias

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
