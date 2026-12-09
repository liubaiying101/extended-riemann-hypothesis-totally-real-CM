module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ChartTightenOrbit
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorAssembly
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.TightenedThetaMinorPayload
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkg
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.StabChartTighten
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspOrbit
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspSectionLanding
import Mathlib.Tactic.HaveI

/-!
# Tightened-Lattice `S7OptionCBridgeData` and `NormalizedOptionCTateTriv` Assembly

Constructs `ExactTightenedOptionCBridge` (holding `br : S7OptionCBridgeData` plus per-cusp exact
single-Poisson sign `s_sign : ℤˣ` and `OGlob`-rational minor series `h_glob`) for any orbit chart
`I : S7OrbitChartInstData U 𝔫 pkg` with `compat : ∀ q, GenOrbitChartCompat U 𝔫 (orbIdx pkg q)
(I.chartOrb q)` (including tightened charts without `L = fullLat M_hi`), and specializes to
`mkTrueSetup P p 𝔫` with `canonicalFactorHodgeObjIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter IsLocalRing NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section Assembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every nonzero `ℤ`-lattice in `F` stable under a finite-index subgroup of `(𝓞 F)ˣ` contains a
totally positive element (when `2 ≤ [F : ℚ]`). -/
lemma hL_pos_of_ne_bot (hg : 2 ≤ Module.finrank ℚ F) {L : Submodule ℤ F}
    {U_grp : Subgroup (𝓞 F)ˣ} [U_grp.FiniteIndex]
    (hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L) (hL_ne : L ≠ ⊥) :
    ∃ ν ∈ L, NumberField.IsTotallyPositive ν := by
  obtain ⟨M_lo, hM_lo⟩ := exists_fracIdeal_le_of_ne_bot hg hUL hL_ne
  obtain ⟨ν, hν, hpos⟩ := exists_totallyPositive_mem_fullLat M_lo
  exact ⟨ν, hM_lo hν, hpos⟩

/-- Selected even orbit factor from `GenOrbitChartCompat` (definitionally equals `chooseEvenFactor`
when `compat = genOrbitChartCompat_of_spec spec`). -/
def chooseEvenFactorOfCompat {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I₀ : S7OrbitChartInstData U 𝔫 pkg)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      GenOrbitChartCompat U 𝔫 (orbIdx pkg q) (I₀.chartOrb q))
    (c : CuspPUnramFin p 𝔫) :
    OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg ⟦c⟧)) × OrbitQ 𝔫 :=
  (exists_orbit_factor_even_cusp U.G 𝔫 hsqf (orbitBaseClass 𝔫 (orbIdx pkg ⟦c⟧))
    (compat ⟦c⟧).cp (yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) (orbIdx pkg ⟦c⟧) (compQ pkg ⟦c⟧))).choose

lemma chooseEvenFactorOfCompat_isEven {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I₀ : S7OrbitChartInstData U 𝔫 pkg)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      GenOrbitChartCompat U 𝔫 (orbIdx pkg q) (I₀.chartOrb q))
    (c : CuspPUnramFin p 𝔫) :
    let o := orbIdx pkg ⟦c⟧
    let h_c := yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o (compQ pkg ⟦c⟧)
    let j_c := chooseEvenFactorOfCompat hsqf I₀ compat c
    IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j_c.2)
      (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) (j_c.1 * h_c) j_c.2 * (compat ⟦c⟧).g_q) :=
  (exists_orbit_factor_even_cusp U.G 𝔫 hsqf (orbitBaseClass 𝔫 (orbIdx pkg ⟦c⟧))
    (compat ⟦c⟧).cp (yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) (orbIdx pkg ⟦c⟧) (compQ pkg ⟦c⟧))).choose_spec

lemma chooseEvenFactorOfCompat_closedPoint_mem_inl0 (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I₀ : S7OrbitChartInstData U 𝔫 pkg)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      GenOrbitChartCompat U 𝔫 (orbIdx pkg q) (I₀.chartOrb q))
    (c : CuspPUnramFin p 𝔫) :
    let o := orbIdx pkg ⟦c⟧; let c₀ := orbitBaseClass 𝔫 o
    let h_c := yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o (compQ pkg ⟦c⟧)
    let j_c := chooseEvenFactorOfCompat hsqf I₀ compat c
    yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (I₀.chartOrb ⟦c⟧).c) ∈
      (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 c₀ j_c.2))).opens (Sum.inl 0) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  intro o c₀ h_c j_c
  exact orbitChart_closedPoint_mem_inl0 hg (I₀.chartOrb ⟦c⟧) (compat ⟦c⟧).hg_pos (compat ⟦c⟧).td
    (compat ⟦c⟧).hM_le (compat ⟦c⟧).hφ_spec (I₀.hsec_cusp ⟦c⟧) (j_c.1 * h_c, j_c.2)
    (chooseEvenFactorOfCompat_isEven hsqf I₀ compat c)

lemma chartOrbQExpCompat_tighten (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (sp : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ChartTightenSpec D)
    (C : GenOrbitChartCompat U 𝔫 o D) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    @ChartOrbQExpCompatProp F _ _ _ P p m_aux _ _ hpm U 𝔫 o
      U.S.isAdicComplete_oUnr sp.chart C.g_q C.cp C.td C.hM_le :=
  fun a ↦ C.hφ_spec a

/-- `S7OptionCBridgeData` paired with the exact per-cusp single-Poisson sign `s_sign : ℤˣ` and
`OGlob`-rational minor `q`-series `h_glob` (giving exact evaluation for every `φO` extending `ιO`). -/
structure ExactTightenedOptionCBridge (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex)
    (B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c))
    (g_q : Quotient (cuspDiaSetoid p 𝔫) → GL (Fin 2) F)
    (cp_q : ∀ q, OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) (g_q q)) : Type 2 where
  br : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true
  s_sign : CuspPUnramFin p 𝔫 → ℤˣ
  h_glob : ∀ c : CuspPUnramFin p 𝔫,
    (Fin (Module.finrank ℚ F) →
      OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (br.j c).2)) →
    FormalQSeries F (OC.chart c).M_hi U.G.OGlob
  hh_glob : ∀ c m, ((br.compat c).h_T m).1.1 = TateCuspData.mapFormalQSeries U.S.toUnr (h_glob c m)
  hh_eval : ∀ c m, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
    let o := cuspCompOrbIdx OC c; let c₀ := orbitBaseClass 𝔫 o
    let c_j := orbitClass 𝔫 c₀ (br.j c).2
    let k_ev := ((br.j c).1 * yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧), (br.j c).2)
    let γ' := E12 ((cp_q ⟦c⟧).m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g_q ⟦c⟧)
    QSeriesEvalP3 (TateCuspData.mapFormalQSeries U.G.ιO (h_glob c m)) τ
      ((evenCuspDlogConst P c_j γ' (s_sign c))⁻¹ * rmSlash1MinorFn U.G c_j γ' m τ)
  hctx_m₀ : ∀ c, (br.ctx c).m₀ = 0

/-- Builds `ExactTightenedOptionCBridge` on `OC := mkTrueOrbitCuspChartInput_of_orbitChartInst
pkgHT.Q I` for ANY `I : S7OrbitChartInstData U 𝔫 pkg` with `compat : ∀ q, GenOrbitChartCompat ...`
(no `L = fullLat M_hi` required; works on arbitrary tightened charts). -/
def mkExactTightenedOptionCBridge (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    {pkg : PrimeToPCuspPackage F p 𝔫} (I : S7OrbitChartInstData U 𝔫 pkg)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      GenOrbitChartCompat U 𝔫 (orbIdx pkg q) (I.chartOrb q))
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).U.FiniteIndex)
    (B_true : ∀ c : CuspPUnramFin p 𝔫,
      CompletedStalkHFracBundle ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c))
    (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
      ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
        y ⤳ ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).c →
        y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).c ∨
          y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).genericPoint)
    (e_fac : ∀ c : CuspPUnramFin p 𝔫,
      let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I
      let j_c := chooseEvenFactorOfCompat hsqf I compat c
      ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) j_c)).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2)))).obj ≅
      ((InvertibleSheaf.pullback
          (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    ExactTightenedOptionCBridge hg U 𝔫 H_lin pkgHT
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I)
      hL_ne hU_fin B_true (fun q ↦ (compat q).g_q) (fun q ↦ (compat q).cp) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I
  let hL_pos (c : CuspPUnramFin p 𝔫) :=
    letI := hU_fin c; hL_pos_of_ne_bot hg (OC.chart c).hUL (hL_ne c)
  let epay (c : CuspPUnramFin p 𝔫) :=
    letI := hU_fin c
    mkExactPerCuspOptionCPayload_of_minor hg H_lin hLin OC c
      (chooseEvenFactorOfCompat hsqf I compat c) (hL_ne c) (B_true c) (hbdry_c c) (hL_pos c)
      (compat ⟦c⟧).hg_pos (compat ⟦c⟧).td (compat ⟦c⟧).hM_le
      (by
        change @ChartOrbQExpCompatProp F _ _ _ P p m_aux _ _ hpm U 𝔫 (orbIdx pkg ⟦c⟧)
          U.S.isAdicComplete_oUnr (I.chartOrb ⟦c⟧) (compat ⟦c⟧).g_q (compat ⟦c⟧).cp
          (compat ⟦c⟧).td (compat ⟦c⟧).hM_le
        exact (compat ⟦c⟧).hφ_spec)
      (chooseEvenFactorOfCompat_isEven hsqf I compat c)
      (chooseEvenFactorOfCompat_closedPoint_mem_inl0 hg hsqf I compat c)
      (fun hγ'_ev ϖ hϖ hf_ex ↦ by
        obtain ⟨φ, hφ⟩ := exists_fracHomℂ_extendsιO U
        obtain ⟨spkg⟩ := exists_genFormalChartSiegelPkg hg U 𝔫 (orbIdx pkg ⟦c⟧)
          (I.chartOrb ⟦c⟧) (compat ⟦c⟧) φ hφ
        have hL_stab : stabLattice spkg.Γ_stab (I.chartOrb ⟦c⟧).M_hi ≤ (I.chartOrb ⟦c⟧).L :=
          (stabChartTightenSpec hg hsqf (hL_ne c) (hU_fin c) spkg).hL_le
        exact exists_exact_tightened_minor_data hg hsqf spkg
          ((chooseEvenFactorOfCompat hsqf I compat c).1 *
            yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) (orbIdx pkg ⟦c⟧) (compQ pkg ⟦c⟧),
            (chooseEvenFactorOfCompat hsqf I compat c).2)
          hγ'_ev (OC.chart c).hL hL_stab (OC.chart c).hU (chart_U_le_stabUnitGroup spkg)
          (OC.chart c).hUL ϖ hϖ (hL_pos c) hf_ex)
      φO hφO
  { br :=
      { hbdry_c := hbdry_c
        j := chooseEvenFactorOfCompat hsqf I compat
        instIntUnr := fun _ ↦ instIntUnr_of_setup U _
        hL_pos := hL_pos
        ctx := fun c ↦
          letI := hU_fin c
          mkRMThetaChartCtx_of_OC hg H_lin OC c (chooseEvenFactorOfCompat hsqf I compat c)
            (hL_ne c) (B_true c) (hbdry_c c)
            (chooseEvenFactorOfCompat_closedPoint_mem_inl0 hg hsqf I compat c)
        compat := fun c ↦ (epay c).pay.compat
        compat_unr := fun c ↦ (epay c).pay.compat_unr
        Ych := fun c ↦ (epay c).pay.Ych
        i₃ := fun c ↦ (epay c).pay.i₃
        hunit₃ := fun c ↦ (epay c).pay.hunit₃
        eω_fac := e_fac }
    s_sign := fun c ↦ (epay c).s_sign
    h_glob := fun c ↦ (epay c).h_glob
    hh_glob := fun c ↦ (epay c).hh_glob
    hh_eval := fun c ↦ (epay c).hh_eval
    hctx_m₀ := fun _ ↦ rfl }

/-- Convenience builder producing `ExactTightenedOptionCBridge` on `mkTrueSetup P p 𝔫` with the
canonical cross-orbit Hodge isomorphism `canonicalFactorHodgeObjIso` and an automatically chosen
`φO` extending `ιO`, for any `I : S7OrbitChartInstData` and `compat : ∀ q, GenOrbitChartCompat`. -/
def mkExactTightenedOptionCBridge_trueSetup (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    {pkg : PrimeToPCuspPackage F p 𝔫} (I : S7OrbitChartInstData (mkTrueSetup P p 𝔫) 𝔫 pkg)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal (mkTrueSetup P p 𝔫).S.OUnr) (mkTrueSetup P p 𝔫).S.OUnr :=
        (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
      GenOrbitChartCompat (mkTrueSetup P p 𝔫) 𝔫 (orbIdx pkg q) (I.chartOrb q))
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).U.FiniteIndex)
    (B_true : ∀ c : CuspPUnramFin p 𝔫,
      CompletedStalkHFracBundle ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c))
    (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
      ∀ y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y',
        y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫 →
        y ⤳ ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).c →
        y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).c ∨
          y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I).chart c).genericPoint) :
    ExactTightenedOptionCBridge hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫) pkgHT
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I)
      hL_ne hU_fin B_true (fun q ↦ (compat q).g_q) (fun q ↦ (compat q).cp) :=
  let hφ := ThetaMinorBridge.exists_complex_embedding_extending_ιO (mkTrueSetup P p 𝔫)
  mkExactTightenedOptionCBridge hg (mkTrueSetup P p 𝔫) 𝔫 hsqf
    (trueCoverHodgeLinInput_trueSetup P p 𝔫) (hLinOrbCompat_trueSetup P p 𝔫) pkgHT I compat
    hL_ne hU_fin B_true hbdry_c
    (fun c ↦ canonicalFactorHodgeObjIso P p 𝔫 _ _ (chooseEvenFactorOfCompat hsqf I compat c))
    hφ.choose hφ.choose_spec

/-- Convenience builder producing `NormalizedOptionCTateTriv` from `ExactTightenedOptionCBridge`
using its `br.eω_fac` field. -/
def mkTightenedNormalizedTateTriv {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    {g_q : Quotient (cuspDiaSetoid p 𝔫) → GL (Fin 2) F}
    {cp_q : ∀ q, OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) (g_q q)}
    (ebr : ExactTightenedOptionCBridge hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true g_q cp_q) :
    NormalizedOptionCTateTriv U 𝔫 pkgHT OC (mkOptionCCuspTrivData_of_bridge ebr.br) ebr.br.eω_fac :=
  mkNormalizedTateTriv_of_bridge ebr.br ebr.br.eω_fac

end Assembly

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
