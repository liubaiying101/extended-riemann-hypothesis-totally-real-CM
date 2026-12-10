module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.OrbitChartGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.DisjAndStab
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.SecCuspAugLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring.ChartOrbFinIndex
import Mathlib.Tactic.HaveI

/-!
# Unconditional `S7OrbitChartInstInput` Construction

Assembles:
1. `s7OrbitChartInstData_unconditional`: `S7OrbitChartInstData U 𝔫 (mkPrimeToPCuspPackage p 𝔫)` for
   any `U` with `primeToPNorm p 𝔫 ∣ orbitDGlob U.G` and `2 ≤ Module.finrank ℚ F`;
2. `s7OrbitChartInstInput_unconditional`: unconditional `S7OrbitChartInstInput P p 𝔫`;
3. Helper lemmas exposing `FiniteLiftedChartProp` (`haug_prime`, `hM`, `hL`, `hU`, `hFF`, `hφ`) on
   `(s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring

section OrbitInstInput

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Unconditional `S7OrbitChartInstData`** over any `U : S7CommonUnramifiedSetup P p m_aux hpm`
with `primeToPNorm p 𝔫 ∣ orbitDGlob U.G` and `2 ≤ Module.finrank ℚ F`. -/
def s7OrbitChartInstData_unconditional (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) :
    S7OrbitChartInstData U 𝔫 (mkPrimeToPCuspPackage p 𝔫) where
  chartOrb := chartOrb U hg 𝔫 hpr
  hL_ne_orb := fun q ↦ chartOrbOfChoice_hL_ne U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q)
  hU_fin_orb := fun q ↦ chartOrbOfChoice_hU_fin U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q)
  hsec_cusp := chartOrb_hsec_cusp U hg 𝔫 hpr
  haug_locus := chartOrb_haug_locus U hg 𝔫 hpr
  hdisj_same_orb := chartOrb_hdisj_same_orb U hg 𝔫 hpr
  hstab_orb := chartOrb_hstab_orb_raw U hg 𝔫 hpr

/-- **Unconditional `S7OrbitChartInstInput P p 𝔫`** over `mkTrueSetup P p 𝔫`. -/
def s7OrbitChartInstInput_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) :
    S7OrbitChartInstInput P p 𝔫 :=
  s7OrbitChartInstData_unconditional (mkTrueSetup P p 𝔫) hg 𝔫
    (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫)

section BridgeHelpers

theorem s7OrbitChartInstData_unconditional_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let ch := mkGeneralCuspLiftChoice U 𝔫 hpr q
    FiniteLiftedChartProp (z0BaseChart U hg 𝔫 ch.normalize)
      (yOrbUnrToBaseNorm U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))
      ch.normalize.cp_q.M_big ch.normalize.cp_q.C_unit
      (yOrbUnrQExpO U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ch.normalize.td_q)
      (baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)))
      ((s7OrbitChartInstData_unconditional U hg 𝔫 hpr).chartOrb q) :=
  chartOrbOfChoice_spec U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q)

theorem s7OrbitChartInstInput_unconditional_spec (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let U := mkTrueSetup P p 𝔫
    let ch := mkGeneralCuspLiftChoice U 𝔫 (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q
    FiniteLiftedChartProp (z0BaseChart U hg 𝔫 ch.normalize)
      (yOrbUnrToBaseNorm U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))
      ch.normalize.cp_q.M_big ch.normalize.cp_q.C_unit
      (yOrbUnrQExpO U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ch.normalize.td_q)
      (baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)))
      ((s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q) :=
  s7OrbitChartInstData_unconditional_spec (mkTrueSetup P p 𝔫) hg 𝔫
    (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q

theorem s7OrbitChartInstInput_hM (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let ch := mkGeneralCuspLiftChoice (mkTrueSetup P p 𝔫) 𝔫
      (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q
    (ch.normalize.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q).M_hi :=
  (s7OrbitChartInstInput_unconditional_spec P p 𝔫 hg q).hM

theorem s7OrbitChartInstInput_hL (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ((s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q).L =
      fullLat ((s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q).M_hi :=
  (s7OrbitChartInstInput_unconditional_spec P p 𝔫 hg q).hL

theorem s7OrbitChartInstInput_hU (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let ch := mkGeneralCuspLiftChoice (mkTrueSetup P p 𝔫) 𝔫
      (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q
    ((s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q).U ≤
      sqCongUnitSubgroup (F := F) ch.normalize.cp_q.C_unit :=
  (s7OrbitChartInstInput_unconditional_spec P p 𝔫 hg q).hU

theorem s7OrbitChartInstInput_hFF (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let U := mkTrueSetup P p 𝔫
    let ch := mkGeneralCuspLiftChoice U 𝔫 (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q
    let D := (s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q
    letI : IsDomain D.T := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ch.normalize.cp_q.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ z : (yOrbUnr U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)).functionField,
      chartFracMap (chartToFQS D D.M_hi le_rfl) (chartToFQS_injective D D.M_hi le_rfl)
        (chartFuncFieldQExp D z) =
      formalQSeriesFracOfLe (s7OrbitChartInstInput_hM P p 𝔫 hg q) U.S.OUnr
        (yOrbUnrQExpO U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ch.normalize.td_q z) :=
  (s7OrbitChartInstInput_unconditional_spec P p 𝔫 hg q).hFF

theorem s7OrbitChartInstInput_hφ (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let U := mkTrueSetup P p 𝔫
    let ch := mkGeneralCuspLiftChoice U 𝔫 (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q
    let D := (s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q
    letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ch.normalize.cp_q.M_big U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q), D.W),
      algebraMap (FormalQSeries F D.M_hi U.S.OUnr) _ (D.φ a).1.1 =
        formalQSeriesFracOfLe (s7OrbitChartInstInput_hM P p 𝔫 hg q) U.S.OUnr
          (yOrbUnrQExpO U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ch.normalize.td_q
            (((yOrbUnr U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)).germToFunctionField D.W).hom a)) :=
  (s7OrbitChartInstInput_unconditional_spec P p 𝔫 hg q).hφ

theorem s7OrbitChartInstInput_haug_prime (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let U := mkTrueSetup P p 𝔫
    let D := (s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q
    ∀ (Q : Ideal D.T) [Q.IsPrime],
      baseNormUnrInCuspLocus U 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))
        (yOrbUnrToBaseNorm U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (chartPrimePoint D Q)) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q :=
  (s7OrbitChartInstInput_unconditional_spec P p 𝔫 hg q).haug_prime

end BridgeHelpers

end OrbitInstInput

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring
