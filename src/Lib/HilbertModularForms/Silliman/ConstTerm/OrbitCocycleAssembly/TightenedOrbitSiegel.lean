module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ExactStabAndBundle
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.ClosedBdryIsolation
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring.OrbitInstInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.SplitCuspChoice
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.YOrbBaseFactor
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Orbit Charts with Tightened Stabilizers and Siegel Bundle

Exports:
1. `genOrbitChartCompat_of_choice` and `genOrbitChartCompat_default`, supplying
   `s7OrbitChartInstInput_unconditional`.
2. `splitChoice_unconditional` and `rawSplitOrbitIn`: split-cusp `S7OrbitChartInstInput P p 𝔫`
   built from `mkSplitGeneralCuspLiftChoice`, ensuring the upper-triangular `Gamma P 𝔫 c₀`
   stabilizer splits at prime-to-`p` divisors `𝔮 ∣ 𝔫`.
3. `orbitIn_unconditional` and `siegelIn_unconditional`: orbit charts and Siegel
   `CompletedStalkHFracBundle`s via `mkTightenedOrbitChartAndSiegelInput`.
4. Helper definitions/lemmas exposing `GenOrbitChartCompat`, `GenFormalChartSiegelPkg`,
   `ChartTightenSpec`, `ExactCuspStabilizer`, `haug_prime_unconditional` (via
   `tightenChart_aug_prime`), and `hbdry_c_unconditional` (via `hbdry_c_of_orbit_augPrime`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartWiring
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section GenericCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `GenOrbitChartCompat` on `chartOrbOfChoice U hg 𝔫 ch` for any `ch : GeneralCuspLiftChoice`. -/
def genOrbitChartCompat_of_choice (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    GenOrbitChartCompat U 𝔫 (orbIdx ch.pkg q) (chartOrbOfChoice U hg 𝔫 ch) where
  g_q := ch.normalize.g_q
  hg_pos := ch.normalize.hg_q_gl2
  cp := ch.normalize.cp_q
  td := ch.normalize.td_q
  hM_le := (chartOrbOfChoice_spec U hg 𝔫 ch).hM
  hφ_spec := (chartOrbOfChoice_spec U hg 𝔫 ch).hφ

/-- `GenOrbitChartCompat` on `OrbitInstWire.s7OrbitChartInstInput_unconditional`. -/
def genOrbitChartCompat_default (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    letI : IsAdicComplete (maximalIdeal (mkTrueSetup P p 𝔫).S.OUnr) (mkTrueSetup P p 𝔫).S.OUnr :=
      (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
    GenOrbitChartCompat (mkTrueSetup P p 𝔫) 𝔫
      (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      ((s7OrbitChartInstInput_unconditional P p 𝔫 hg).chartOrb q) :=
  genOrbitChartCompat_of_choice (mkTrueSetup P p 𝔫) hg 𝔫
    (mkGeneralCuspLiftChoice (mkTrueSetup P p 𝔫) 𝔫 (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q)

/-- Transfer `GenOrbitChartCompat` from a chart `D` to a tightened chart `sp.chart`. -/
def genOrbitChartCompat_tighten {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    (C : GenOrbitChartCompat U 𝔫 o D)
    (sp : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ChartTightenSpec D) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    GenOrbitChartCompat U 𝔫 o sp.chart where
  g_q := C.g_q
  hg_pos := C.hg_pos
  cp := C.cp
  td := C.td
  hM_le := C.hM_le
  hφ_spec := C.hφ_spec

/-- Unconditional `S7OrbitChartInstData` from the split-cusp choice `mkSplitGeneralCuspLiftChoice`. -/
def rawSplitOrbitData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) :
    S7OrbitChartInstData U 𝔫 (mkPrimeToPCuspPackage p 𝔫) where
  chartOrb := fun q ↦ chartOrbOfChoice U hg 𝔫 (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q)
  hL_ne_orb := fun q ↦ chartOrbOfChoice_hL_ne U hg 𝔫 (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q)
  hU_fin_orb := fun q ↦ chartOrbOfChoice_hU_fin U hg 𝔫 (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q)
  hsec_cusp := fun q ↦ chartOrbOfChoice_sec_cusp U hg 𝔫 (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q)
  haug_locus := fun q ↦ chartOrbOfChoice_aug_locus U hg 𝔫 (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q)
  hdisj_same_orb := fun q₁ q₂ hne ho h ↦
    chartOrbOfChoice_hdisj_same_orb U hg 𝔫 hne
      (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q₁) (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q₂) ho h
  hstab_orb := fun q ↦ chartOrbOfChoice_hstab_orb_raw U hg 𝔫 (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q)

/-- Transfer `haug_prime` from a raw `chartOrbOfChoice` to any tightened chart `sp.chart` via
`tightenChart_aug_prime`. -/
theorem haug_prime_tighten_of_choice (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q)
    (sp : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ChartTightenSpec (chartOrbOfChoice U hg 𝔫 ch))
    (Q₀ : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      PrimeSpectrum sp.chart.T)
    (hnot : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      yOrbUnrToGlobal U 𝔫 (orbIdx ch.pkg q)
        (GenericBoundary.chartPrimePoint sp.chart Q₀) ∉
        yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q₀.asIdeal := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : CharZero U.G.OGlob := U.G.charZero_OGlob
  let _ : CharZero U.S.OUnr := charZero_of_injective_ringHom U.S.toUnr_injective
  let D := chartOrbOfChoice U hg 𝔫 ch
  let _ : D.U.FiniteIndex := chartOrbOfChoice_hU_fin U hg 𝔫 ch
  let o := orbIdx ch.pkg q
  refine tightenChart_aug_prime D sp.hL_le sp.hU_le sp.hU₀ sp.hUL₀ sp.hφ_inv sp.hφ_supp
    sp.hd_pos sp.hd_mem
    (K := Q₀.asIdeal.comap (formalRingQ0LatAdicLiftHom sp.chart.ψ))
    (fun Q hQ hQ_comap ↦ ?_) Q₀.asIdeal Q₀.isPrime rfl
  let _ : Q.IsPrime := hQ
  have hpt_eq : OrbitChart.chartPrimePoint D Q = GenericBoundary.chartPrimePoint sp.chart Q₀ := by
    change D.hW.fromSpec ⟨Q.comap D.φ, _⟩ = sp.chart.hW.fromSpec ⟨Q₀.asIdeal.comap sp.chart.φ, _⟩
    congr 1
    apply PrimeSpectrum.ext
    ext a
    let r := (yOrbUnr U 𝔫 o).presheaf.germ D.W D.c D.hc_mem a
    let r_hat := AdicCompletion.of (maximalIdeal ((yOrbUnr U 𝔫 o).presheaf.stalk D.c))
      ((yOrbUnr U 𝔫 o).presheaf.stalk D.c) r
    have h1 : formalRingQ0LatAdicLiftHom D.ψ r_hat = D.φ a :=
      (formalRingQ0LatAdicLiftHom_of D.ψ r).trans (D.hψ_germ a)
    have h2 : formalRingQ0LatAdicLiftHom sp.chart.ψ r_hat = sp.chart.φ a :=
      (formalRingQ0LatAdicLiftHom_of sp.chart.ψ r).trans (sp.chart.hψ_germ a)
    change D.φ a ∈ Q ↔ sp.chart.φ a ∈ Q₀.asIdeal
    rw [← h1, ← h2]
    exact SetLike.ext_iff.mp hQ_comap r_hat
  have hnotD : yOrbUnrToGlobal U 𝔫 o (OrbitChart.chartPrimePoint D Q) ∉
      yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o) := hpt_eq.symm ▸ hnot
  have hex_j : ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫,
      yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j
        (yOrbUnrToGlobal U 𝔫 o (OrbitChart.chartPrimePoint D Q)) ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) := by
    rw [mem_yOrbAbelianOpenμ_iff] at hnotD
    push Not at hnotD
    obtain ⟨j, hj⟩ := hnotD
    exact ⟨j, Set.notMem_compl_iff.mp hj⟩
  exact (chartOrbOfChoice_spec U hg 𝔫 ch).haug_prime Q
    (baseProj_mem_cuspLocus_of_yOrb U 𝔫 o (OrbitChart.chartPrimePoint D Q) hex_j)

end GenericCompat

section Unconditional

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical split-cusp lift choice over `mkTrueSetup P p 𝔫`. -/
def splitChoice_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    GeneralCuspLiftChoice (mkTrueSetup P p 𝔫) 𝔫 q :=
  mkSplitGeneralCuspLiftChoice (mkTrueSetup P p 𝔫) 𝔫
    (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q

/-- Raw (pre-tightening) split-cusp `S7OrbitChartInstInput P p 𝔫`. -/
def rawSplitOrbitIn (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) :
    S7OrbitChartInstInput P p 𝔫 :=
  rawSplitOrbitData (mkTrueSetup P p 𝔫) hg 𝔫 (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫)

/-- `GenOrbitChartCompat` on the raw split-cusp chart `(rawSplitOrbitIn P p 𝔫 hg).chartOrb q`. -/
def rawCompat_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    letI : IsAdicComplete (maximalIdeal (mkTrueSetup P p 𝔫).S.OUnr) (mkTrueSetup P p 𝔫).S.OUnr :=
      (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
    GenOrbitChartCompat (mkTrueSetup P p 𝔫) 𝔫
      (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) ((rawSplitOrbitIn P p 𝔫 hg).chartOrb q) :=
  genOrbitChartCompat_of_choice (mkTrueSetup P p 𝔫) hg 𝔫 (splitChoice_unconditional P p 𝔫 q)

/-- Unconditional tightened `S7OrbitChartInstInput P p 𝔫` and matching `S7SiegelYOrbInstInput`. -/
def tightenedOrbitSiegel_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    Σ orbitIn' : S7OrbitChartInstInput P p 𝔫, S7SiegelYOrbInstInput P p 𝔫 orbitIn' :=
  mkTightenedOrbitChartAndSiegelInput hg P p hsqf
    (rawSplitOrbitIn P p 𝔫 hg) (rawCompat_unconditional P p 𝔫 hg)

/-- Unconditional tightened `S7OrbitChartInstInput P p 𝔫`. -/
def orbitIn_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    S7OrbitChartInstInput P p 𝔫 :=
  (tightenedOrbitSiegel_unconditional P p 𝔫 hg hsqf).1

/-- Unconditional `S7SiegelYOrbInstInput P p 𝔫 (orbitIn_unconditional P p 𝔫 hg hsqf)`. -/
def siegelIn_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    S7SiegelYOrbInstInput P p 𝔫 (orbitIn_unconditional P p 𝔫 hg hsqf) :=
  (tightenedOrbitSiegel_unconditional P p 𝔫 hg hsqf).2

/-- Complex embedding `FracHomℂ OUnr` extending `ιO` used inside `genChart_tightened_bundle`. -/
def siegelPhi_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) :
    FracHomℂ (mkTrueSetup P p 𝔫).S.OUnr :=
  (exists_fracHomℂ_extendsιO (mkTrueSetup P p 𝔫)).choose

lemma siegelPhi_extendsιO (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) :
    ExtendsιO (mkTrueSetup P p 𝔫) (siegelPhi_unconditional P p 𝔫) :=
  (exists_fracHomℂ_extendsιO (mkTrueSetup P p 𝔫)).choose_spec

/-- `GenFormalChartSiegelPkg` on the raw split-cusp chart used inside `orbitIn_unconditional`. -/
def siegelPkg_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    GenFormalChartSiegelPkg (mkTrueSetup P p 𝔫) 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      ((rawSplitOrbitIn P p 𝔫 hg).chartOrb q)
      (rawCompat_unconditional P p 𝔫 hg q)
      (siegelPhi_unconditional P p 𝔫) :=
  Classical.choice (exists_genFormalChartSiegelPkg hg (mkTrueSetup P p 𝔫) 𝔫
    (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
    ((rawSplitOrbitIn P p 𝔫 hg).chartOrb q)
    (rawCompat_unconditional P p 𝔫 hg q)
    (siegelPhi_unconditional P p 𝔫)
    (siegelPhi_extendsιO P p 𝔫))

/-- `ChartTightenSpec` producing `(orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q`. -/
def tightenSpec_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    letI : IsAdicComplete (maximalIdeal (mkTrueSetup P p 𝔫).S.OUnr) (mkTrueSetup P p 𝔫).S.OUnr :=
      (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
    ChartTightenSpec ((rawSplitOrbitIn P p 𝔫 hg).chartOrb q) :=
  stabChartTightenSpec hg hsqf
    ((rawSplitOrbitIn P p 𝔫 hg).hL_ne_orb q)
    ((rawSplitOrbitIn P p 𝔫 hg).hU_fin_orb q)
    (siegelPkg_unconditional P p 𝔫 hg q)

lemma orbitIn_chartOrb_eq_tighten (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    (orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q =
      (tightenSpec_unconditional P p 𝔫 hg hsqf q).chart := rfl

/-- `GenOrbitChartCompat` on the tightened chart `(orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q`. -/
def compat_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    letI : IsAdicComplete (maximalIdeal (mkTrueSetup P p 𝔫).S.OUnr) (mkTrueSetup P p 𝔫).S.OUnr :=
      (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
    GenOrbitChartCompat (mkTrueSetup P p 𝔫) 𝔫
      (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q) :=
  genOrbitChartCompat_tighten (rawCompat_unconditional P p 𝔫 hg q)
    (tightenSpec_unconditional P p 𝔫 hg hsqf q)

/-- `ExactCuspStabilizer` on `(siegelPkg_unconditional ... q).Γ_stab` for the tightened chart. -/
def exactCuspStab_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let D' := (orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q
    ExactCuspStabilizer (siegelPkg_unconditional P p 𝔫 hg q).Γ_stab
      D'.L D'.M_hi D'.hL D'.U D'.hU D'.hUL :=
  stabExactCuspStabilizer hg hsqf
    ((rawSplitOrbitIn P p 𝔫 hg).hL_ne_orb q)
    ((rawSplitOrbitIn P p 𝔫 hg).hU_fin_orb q)
    (siegelPkg_unconditional P p 𝔫 hg q)

lemma orbitIn_section_eq_raw (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q).section_ =
      ((rawSplitOrbitIn P p 𝔫 hg).chartOrb q).section_ := rfl

lemma orbitIn_L_eq_stabLattice (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q).L =
      stabLattice (siegelPkg_unconditional P p 𝔫 hg q).Γ_stab
        ((rawSplitOrbitIn P p 𝔫 hg).chartOrb q).M_hi := rfl

lemma orbitIn_U_eq_stabUnitGroup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q).U =
      stabUnitGroup (siegelPkg_unconditional P p 𝔫 hg q).Γ_stab := rfl

lemma compat_isSplit (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    IsSplitPUnramCuspMat P p 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))
      (compat_unconditional P p 𝔫 hg hsqf q).g_q :=
  mkSplitGeneralCuspLiftChoice_isSplit (mkTrueSetup P p 𝔫) 𝔫
    (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫) q

/-- Unconditional `haug_prime` on every tightened orbit chart in `orbitIn_unconditional`. -/
theorem haug_prime_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (Q : PrimeSpectrum ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q).T)
    (hnot : letI := (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
      yOrbUnrToGlobal (mkTrueSetup P p 𝔫) 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
        (GenericBoundary.chartPrimePoint ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q) Q) ∉
        yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫
          (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))) :
    FormalRingQ0Lat.augIdeal (mkTrueSetup P p 𝔫).S.OUnr ≤ Q.asIdeal :=
  haug_prime_tighten_of_choice (mkTrueSetup P p 𝔫) hg 𝔫 (splitChoice_unconditional P p 𝔫 q)
    (tightenSpec_unconditional P p 𝔫 hg hsqf q) Q hnot

/-- Unconditional closed-point boundary isolation `hbdry_c` for `orbitIn_unconditional`. -/
theorem hbdry_c_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {M_key : ℕ} (Q_mod : S7QuotientProjPowModelOver (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫) M_key)
    (c : CuspPUnramFin p 𝔫)
    (y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y')
    (hy_nU : y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
    (hsp : y ⤳ ((mkTrueOrbitCuspChartInput_of_orbitChartInst Q_mod
      (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).c) :
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst Q_mod
      (orbitIn_unconditional P p 𝔫 hg hsqf)
    y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint :=
  hbdry_c_of_orbit_augPrime
    (mkTrueOrbitCuspChartInput_of_orbitChartInst Q_mod (orbitIn_unconditional P p 𝔫 hg hsqf))
    (haug_prime_unconditional P p 𝔫 hg hsqf) c y hy_nU hsp

/-- Unconditional closed-point boundary isolation on the single-orbit chart
`chartOfYOrbUnr ... ((orbitIn_unconditional ...).chartOrb q)`. -/
theorem hbdry_orb_chart_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y')
    (hy_nU : y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
    (hsp : y ⤳ (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫
      (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (compQ (mkPrimeToPCuspPackage p 𝔫) q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)).c) :
    let D_q := chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫
      (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (compQ (mkPrimeToPCuspPackage p 𝔫) q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)
    y = D_q.c ∨ y = D_q.genericPoint := by
  let U := mkTrueSetup P p 𝔫
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let pkg := mkPrimeToPCuspPackage p 𝔫
  let o := orbIdx pkg q
  let q₀ := compQ pkg q
  let D := (orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q
  let D_q := chartOfYOrbUnr U 𝔫 o q₀ D
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let _ : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  have hsec_eq : D_q.section_ = D.section_ ≫ yTrueUnrι U 𝔫 o q₀ :=
    chartOfYOrbUnr_section U 𝔫 o q₀ D
  have hc_eq : D_q.c = yTrueUnrι U 𝔫 o q₀ D.c := by
    rw [← D_q.section_closedPoint, ← D.section_closedPoint]
    exact congrArg (fun f : Spec (.of U.S.OUnr) ⟶ (levelCoverTrue U 𝔫).Y' ↦
      f (closedPoint U.S.OUnr)) hsec_eq
  have hη_eq : D_q.genericPoint = yTrueUnrι U 𝔫 o q₀ D.genericPoint :=
    congrArg (fun f : Spec (.of U.S.OUnr) ⟶ (levelCoverTrue U 𝔫).Y' ↦
      f (genericPoint (Spec (.of U.S.OUnr)))) hsec_eq
  obtain ⟨y₀, hy₀_eq⟩ := hsp.mem_open (yTrueUnrι U 𝔫 o q₀).opensRange.isOpen ⟨D.c, hc_eq.symm⟩
  have hsp₀ : y₀ ⤳ D.c :=
    (yTrueUnrι U 𝔫 o q₀).isOpenEmbedding.isInducing.specializes_iff.mp (hy₀_eq.symm ▸ hc_eq ▸ hsp)
  let U_orb : (yOrbUnr U 𝔫 o).Opens :=
    yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  have hy₀_nU : y₀ ∉ U_orb := by
    intro hmem
    have h1 : yTrueUnrι U 𝔫 o q₀ y₀ ∈ levelCoverTrueAbelianOpen U 𝔫 := by
      change levelCoverTrueToGlobal U 𝔫 (yTrueUnrι U 𝔫 o q₀ y₀) ∈ yTrueAbelianOpenμ U.G 𝔫
      rw [← Scheme.Hom.comp_apply, yTrueUnrι_toGlobal, Scheme.Hom.comp_apply]
      exact (mem_yTrueAbelianOpenOfField_comp U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q₀ _).mpr hmem
    exact hy_nU (hy₀_eq ▸ h1)
  rcases hbdry_c_of_chart_augPrime D U_orb (haug_prime_unconditional P p 𝔫 hg hsqf q) y₀ hy₀_nU hsp₀
    with rfl | rfl
  · exact Or.inl (hy₀_eq.symm.trans hc_eq.symm)
  · exact Or.inr (hy₀_eq.symm.trans hη_eq.symm)

end Unconditional

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
