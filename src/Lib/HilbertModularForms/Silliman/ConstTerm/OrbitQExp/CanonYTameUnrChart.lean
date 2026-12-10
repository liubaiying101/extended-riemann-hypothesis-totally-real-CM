module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonTameCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameGlobalIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspStalks
import Mathlib.Tactic.HaveI

/-!
# Transparent Standard-`∞` `FormalCuspChartData` on `Y_tame_unr U c` (`CanonYTameUnrChart`)

Constructs the transparent standard-`∞` `FormalCuspChartData` on `Y_tame_unr U c`
(`canonYTameUnrChart`), its Krull-dimension bound (`ringKrullDim_stalk_le_canonYTameUnrChart`),
and the explicit function-field `q`-expansion identity (`canonYTameUnrChart_qExp_Y_glob`) linking
`chartFuncFieldQExp (canonYTameUnrChart U hg c)` on `prY_tame_unr` directly to
`(canonYTamePkgCuspData U hg c).dQ.qExpK`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section CanonYTameUnrChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Chosen transparent global isomorphism for `Y_tame_unr U c`. -/
def canonYTameGlobalIso (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    CanonYTameGlobalIso U c :=
  (exists_canonYTameGlobalIso U c).some

/-- Chosen `ζ₁` in `OGlob (tameMT U c) U.G.M_glob m_aux` lifting `zetaLevelTorsionComplex`. -/
def canonYTameZeta1 (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    { ζ₁ : (OGlob (tameMT U c) U.G.M_glob m_aux)ˣ //
        (tameGlobalSetupOfSetup U c).ιO ζ₁ = zetaLevelTorsionComplex (P.t c) (U.G.e c) 1 (U.G.r c) (U.G.i c) } :=
  let h := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
    U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right _ _))
  ⟨h.choose, h.choose_spec⟩

/-- Chosen `ζ_T` in `OGlob (tameMT U c) U.G.M_glob m_aux` lifting `zetaLevelComplex`. -/
def canonYTameZetaT (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    { ζ_T : (OGlob (tameMT U c) U.G.M_glob m_aux)ˣ //
        (tameGlobalSetupOfSetup U c).ιO ζ_T = zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c) } :=
  let h := exists_zetaLevelComplex_of_mkGlobalAugmentedSetup (P := P.t c) (he := U.G.he c)
    (hn := odd_one) (hr := U.G.hr c) (hr3 := U.G.hr3 c) (hpad := U.G.hpad c) (i := U.G.i c)
    (h_deg := U.G.h_deg c) (M := U.G.M_glob) (m := m_aux) (U.G.hM_dvd_base c)
  ⟨h.choose, h.choose_spec⟩

/-- Transparent `CanonPkgStandardCuspData` for `tamePkgOfSetup U hg c`. -/
def canonYTamePkgCuspData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    CanonPkgStandardCuspData (tamePkgOfSetup U hg c)
      (canonYTameZeta1 U c).1 (canonYTameZeta1 U c).2
      (canonYTameZetaT U c).1 (canonYTameZetaT U c).2 :=
  letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  (exists_canonPkgStandardCuspData (tamePkgOfSetup U hg c) (IsPullback.of_hasPullback _ _)
    (canonYTameZeta1 U c).1 (canonYTameZeta1 U c).2
    (canonYTameZetaT U c).1 (canonYTameZetaT U c).2).some

/-- Underlying `FormalCuspChartData` on `(tamePkgOfSetup U hg c).Y_unr`. -/
def canonYTamePkgChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
        (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
    FormalCuspChartData (F := F) (tameLocalSetupOfSetup U c).OUnr (tamePkgOfSetup U hg c).toBase_unr :=
  letI : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
      (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  letI : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  haveI : IsLocallyNoetherian (tamePkgOfSetup U hg c).Y_unr :=
    haveI : IsProper (tamePkgOfSetup U hg c).toBase_unr := (tamePkgOfSetup U hg c).h_proper
    LocallyOfFiniteType.isLocallyNoetherian (tamePkgOfSetup U hg c).toBase_unr
  canonPkgChart (tamePkgOfSetup U hg c) (IsPullback.of_hasPullback _ _) (canonYTamePkgCuspData U hg c)

/-- Base-ring-transported chart on `(tamePkgOfSetup U hg c).Y_unr` over `U.S.OUnr`. -/
def canonYTamePkgChartU (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr
      ((tamePkgOfSetup U hg c).toBase_unr ≫
        Spec.map (CommRingCat.ofHom
          (oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S).toRingHom)) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
      (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  haveI : IsLocallyNoetherian (tamePkgOfSetup U hg c).Y_unr :=
    haveI : IsProper (tamePkgOfSetup U hg c).toBase_unr := (tamePkgOfSetup U hg c).h_proper
    LocallyOfFiniteType.isLocallyNoetherian (tamePkgOfSetup U hg c).toBase_unr
  chartMapBaseRing (canonYTamePkgChart U hg c)
    (oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S).symm
    (by rw [RingEquiv.symm_symm])

/-- Transparent standard-`∞` `FormalCuspChartData` on `Y_tame_unr U c` over `U.S.OUnr`. -/
def canonYTameUnrChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  chartOfOpenImmersion (canonYTamePkgChartU U hg c)
    (canonYTameUnrIso U hg c (canonYTameGlobalIso U c)).hom
    (canonYTameUnrIso_hom_snd U hg c (canonYTameGlobalIso U c))

theorem ringKrullDim_stalk_le_canonYTameUnrChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((Y_tame_unr U c).presheaf.stalk (canonYTameUnrChart U hg c).c) ≤
      ringKrullDim (canonYTameUnrChart U hg c).T := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
      (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  have _ : IsLocallyNoetherian (tamePkgOfSetup U hg c).Y_unr :=
    have : IsProper (tamePkgOfSetup U hg c).toBase_unr := (tamePkgOfSetup U hg c).h_proper
    LocallyOfFiniteType.isLocallyNoetherian (tamePkgOfSetup U hg c).toBase_unr
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  exact le_trans (ringKrullDim_stalk_chartOfOpenImmersion (canonYTamePkgChartU U hg c)
      (canonYTameUnrIso U hg c (canonYTameGlobalIso U c)).hom
      (canonYTameUnrIso_hom_snd U hg c (canonYTameGlobalIso U c))).le
    (ringKrullDim_chartMapBaseRing (canonYTamePkgChart U hg c) eUnr.symm (by rw [RingEquiv.symm_symm])
      (ringKrullDim_stalk_le_canonPkgChart (tamePkgOfSetup U hg c) (IsPullback.of_hasPullback _ _)
        (canonYTamePkgCuspData U hg c)))

end CanonYTameUnrChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
