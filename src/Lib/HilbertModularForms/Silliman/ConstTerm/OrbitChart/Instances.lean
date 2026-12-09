module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0NormChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteQExpChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0BaseFibre
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNorm
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNormIntegral
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinSurj
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrGeom

/-!
# Canonical `Prop` Typeclass Instances for Orbit Charts

Declares canonical `Prop` typeclass instances (`IsAdicComplete`, `CharZero`, `IsDomain`,
`IsIntegral`, `IsProper`, `IsLocallyNoetherian`, `IsNormalScheme`, `IsFinite`, `IsDominant`) used
across the orbit-chart modules.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section PropInstances

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

instance instIsAdicCompleteOUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr :=
  U.S.isAdicComplete_oUnr

instance instCharZeroOUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    CharZero U.S.OUnr :=
  U.S.charZero_oUnr

instance instIsDomainFormalQSeries {O : Type} [CommRing O] [IsDomain O]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} :
    IsDomain (FormalQSeries F M O) :=
  isDomain_formalQSeries

instance instIsDomainFormalRingQ0Lat {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_u : Subgroup (𝓞 F)ˣ} {hU : U_u ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_u, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} :
    IsDomain (FormalRingQ0Lat L M_hi hL_hi U_u hU hUL O) :=
  isDomain_formalRingQ0Lat

instance instIsIntegralOrbitBaseScheme (G : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (orbitBaseScheme G 𝔫 c₀) :=
  isIntegral_orbitBaseScheme G 𝔫 c₀

instance instIsProperOrbitBaseBase (G : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsProper (orbitBaseBase G 𝔫 c₀) :=
  isProper_orbitBaseBase G 𝔫 c₀

instance instIsLocallyNoetherianNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (toBase : X ⟶ Spec (.of U.G.OGlob)) [IsProper toBase] :
    IsLocallyNoetherian (normUnr U toBase) :=
  isLocallyNoetherian_normUnr U toBase

instance instIsIntegralYOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
  isIntegral_yOrbUnr U 𝔫 o

instance instIsLocallyNoetherianYOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    IsLocallyNoetherian (yOrbUnr U 𝔫 o) :=
  isLocallyNoetherian_yOrbUnr U 𝔫 o

instance instIsNormalSchemeYOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    IsNormalScheme (yOrbUnr U 𝔫 o) :=
  isNormalScheme_yOrbUnr U 𝔫 o

instance instIsFiniteYOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    IsFinite (yOrbUnrToBaseNorm U 𝔫 o) :=
  isFinite_yOrbUnrToBaseNorm U 𝔫 o

instance instIsDominantYOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    IsDominant (yOrbUnrToBaseNorm U 𝔫 o) :=
  ⟨(surjective_yOrbUnrToBaseNorm U 𝔫 o).denseRange⟩

instance instIsIntegralZ0JNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) :=
  isIntegral_Z0JNormUnr U 𝔫 ch

instance instIsProperZ0JoinGlob (G : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsProper (Z0JoinGlob G 𝔫 c₀ c_q g_q).scheme.hom :=
  isProper_Z0JoinGlob G 𝔫 c₀ c_q g_q

instance instIsProperZ0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    IsProper (z0NormUnrToBaseNormUnr U 𝔫 ch) :=
  isProper_z0NormUnrToBaseNormUnr U 𝔫 ch

instance instIsDominantZ0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    IsDominant (z0NormUnrToBaseNormUnr U 𝔫 ch) :=
  isDominant_z0NormUnrToBaseNormUnr U 𝔫 ch

instance instIsIntegralC0Aug (G : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (G.C0_aug c).scheme.left :=
  isIntegral_C0aug G c

instance instIsProperC0Aug (G : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    IsProper (G.C0_aug c).scheme.hom :=
  isProper_rmAugNullClosure _

instance instIsIntegralC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (C0NormUnr U c) :=
  isIntegral_C0NormUnr U c

instance instIsLocallyNoetherianC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    IsLocallyNoetherian (C0NormUnr U c) :=
  isLocallyNoetherian_C0NormUnr U c

end PropInstances

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
