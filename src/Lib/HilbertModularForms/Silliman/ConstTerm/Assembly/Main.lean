module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.TateAndAnalyticGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelIntegrationDischarge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.Unconditional
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly

/-!
# Constant-Term Lifting Assembly (`g ≥ 2`, All Primes `p`)

Combines:
1. Orbit charts (`S7OrbitChartInstInput`, assembled via `OrbitChartAssembly` into `OC`);
2. Siegel algebraic bundles (`S7SiegelYOrbInstInput`, transported to `OC.chart c` via `HFracTransport`);
3. Glue data (`S7TateCoreCtx`, `S7TateCocycleProp`, and `S7AnalyticGlueBridgeData`);
4. `trueCoverHodgeLinInput_trueSetup`, `mkTrueCoverHodgeThetaPackage_trueSetup`, `evalDataGlob_trueSetup`,
   `mkTrueFormalTateTrivInput_of_optionC`, `mkTrueAnalyticTateBridgeInput_of_tateTriv`,
   `mkS7TateConstTermEvalData`, `mkTrueCuspStalkIdentOfTateEval`,
   `mkDesign2NormModelContractTrue_of_tateTriv`, `s7AutCTransportInput_unconditional`, and
   `LevelIntegrationDischarge.routeCppConstTermLift_ge2_of_design2Contract`

into:
- `design2NormModelContract_of_remainingTwo`;
- `s7GeomInput_of_remainingTwo`;
- `routeCppConstTermLift_ge2_of_remainingTwo`;
- `sillimanPillar_of_remainingTwo`.

Note: `ConstTerm.S7RouteCppFrontier` (`FrontierAssembly.lean`) uses Veronese exponent `1` rather
than `pkgHT.Q` exponent `M_key`; `LevelIntegrationDischarge` establishes `RouteCppConstTermLiftProp`
(for `2 ≤ [F : ℚ]`) and `Lib.BrumerStark.SillimanPillar` directly from `Design2NormModelContract`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
open Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section FinalGlueMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- On `trueCoverHodgeLinInput_trueSetup`, `factorToUnramifiedAbelian` agrees with
`levelCoverTrueSubOpenProj ≫ (yTrueSubOpenIsoμ ...).hom ≫ orbToAbelian`. -/
theorem factorToUnramifiedAbelian_trueSetup_eq
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫
    factorToUnramifiedAbelian U 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j =
      levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom ≫
        orbToAbelian U.G 𝔫 o j := by
  let U := mkTrueSetup P p 𝔫
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  change levelCoverTrueSubOpenProj U 𝔫 o q ≫
      ((trueCoverHodgeLinInput_trueSetup P p 𝔫).factorToAugOpen o q j ≫
        finiteToAbelianOfRmMinCompactAug _ _ _) = _
  rw [trueCoverHodgeLinInput_trueSetup_factorToAugOpen_comp_finiteToAbelian P p 𝔫 o q j]

/-- Any complex point `ξ` of `levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩` lying over
`yOrbAbelianComplexPt ... τ ≫ (yTrueSubOpenIsoμ ...).inv` maps under `factorToUnramifiedAbelian`
to `(U.G.X c_j).ηU (orbitElem ... j.1 j.2 • τ)`. -/
theorem factorToUnramifiedAbelian_trueSetup_complexPt
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (τ : HilbertHalfSpace F)
    (ξ : Spec (.of ℂ) ⟶ (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme)
    (hξ : ξ ≫ levelCoverTrueSubOpenProj (mkTrueSetup P p 𝔫) 𝔫 o q =
      yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) τ ≫
        (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).inv) :
    let U := mkTrueSetup P p 𝔫
    ξ ≫ factorToUnramifiedAbelian U 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j =
      (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
        (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 • τ) := by
  dsimp only
  rw [factorToUnramifiedAbelian_trueSetup_eq P p 𝔫 o q j, ← Category.assoc, hξ, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact yOrbAbelianComplexPt_comp_orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 o j τ

/-- Bundled downstream formal + analytic bridge obligations over fixed `(H_lin, pkgHT, OC, B_true)`
with prime-to-`p` squarefree level hypothesis `hsqf` and caller-supplied normalized/orbit-transported
`triv_cl` (matching `TT.trivHodge c` definitionally). -/
structure S7RemainingGlueBridgeData (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    [IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y']
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex)
    (hz_cl : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).c ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
    (hz_gen : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))) ∉
        levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
    (evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData (mkTrueSetup P p 𝔫).G 𝔫 H_lin.ω_glob H_lin.lin_glob
        (mkTrueSetup P p 𝔫).G.ιO)
    (B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)) : Type 2 where
  hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
    ∀ y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y',
      y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint
  triv_cl : ∀ c : CuspPUnramFin p 𝔫,
    let _ := hU_fin c
    (InvertibleSheaf.pullback
      ((B_true c).puncturedClosedMor hg (hL_ne c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫) (hbdry_c c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _
  triv_gen : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback
      ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
        (hbdry_η_of_trueCover OC c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _
  stab : S7TateStabData OC
  cocycle : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) stab
  E : ∀ hpos : HPosProp F p 𝔫,
    CuspMap.S7TateConstTermEvalData
      (trueClosedBoundary (mkTrueSetup P p 𝔫) 𝔫 OC.toS7OrbitCuspChartData)
      (hodgeOfPkg pkgHT) hpos :=
    toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl stab cocycle
  hE : E = toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl stab cocycle := by rfl
  analytic : S7AnalyticGlueBridgeData hg (mkTrueSetup P p 𝔫) 𝔫 H_lin pkgHT OC E
    (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl)
    evalDataGlob

/-- Smart constructor of `S7RemainingGlueBridgeData` from per-cusp `S7OptionCBridgeData` (with
explicit `opt.eω_fac`). -/
def S7RemainingGlueBridgeData.ofOptionC {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    {H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫}
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q}
    [IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y']
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {hz_cl : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).c ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫}
    {hz_gen : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))) ∉
        levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫}
    {evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData (mkTrueSetup P p 𝔫).G 𝔫 H_lin.ω_glob H_lin.lin_glob
        (mkTrueSetup P p 𝔫).G.ιO}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (opt : S7OptionCBridgeData hg (mkTrueSetup P p 𝔫) 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (triv_gen : ∀ c : CuspPUnramFin p 𝔫,
      (InvertibleSheaf.pullback
        ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
          (hbdry_η_of_trueCover OC c))).obj
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q.toPow.toQuot
          H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm).ω ≅ InvertibleSheaf.trivial _)
    (stab : S7TateStabData OC)
    (cocycle : S7TateCocycleProp (toS7TateCoreCtx opt triv_gen) stab)
    (analytic : S7AnalyticGlueBridgeData hg (mkTrueSetup P p 𝔫) 𝔫 H_lin pkgHT OC
      (toS7TateConstTermEvalData hz_cl hz_gen opt stab cocycle)
      (toTrueFormalTateTrivInput opt)
      evalDataGlob) :
    S7RemainingGlueBridgeData P p 𝔫 hg hsqf H_lin pkgHT OC
      hL_ne hU_fin hz_cl hz_gen evalDataGlob B_true where
  hbdry_c := opt.hbdry_c
  triv_cl := trivClOfFormalGlue opt
  triv_gen := triv_gen
  stab := stab
  cocycle := cocycle
  analytic := analytic

/-- Bundled downstream formal + analytic bridge input connecting `(OrbitChartInst, SiegelYOrbInst)`
to `P3Inst`, `TateEvalAssembly`, and `ComplexDlogBridge`. -/
structure S7RemainingGlueBridgeInput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (orbitIn : S7OrbitChartInstInput P p 𝔫)
    (siegelIn : S7SiegelYOrbInstInput P p 𝔫 orbitIn) : Type 2 where
  data :
    letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
      isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let pkgHT := mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q orbitIn
    S7RemainingGlueBridgeData P p 𝔫 hg hsqf H_lin pkgHT OC
      (hL_ne_of_orbitChart OC orbitIn.hL_ne_orb)
      (hU_fin_of_orbitChart OC orbitIn.hU_fin_orb)
      (hz_cl_of_trueOrbitChart OC orbitIn.hsec_cusp)
      (hz_gen_of_trueOrbitChart OC orbitIn.hsec_cusp)
      (evalDataGlob_trueSetup hg P p 𝔫)
      (completedStalkHFracBundle_trueCover_of_orbit OC siegelIn.hfrac_orb)

/-- Minimal combined input for closing the `S7` (`g ≥ 2`) Design-2 endgame once `OrbitChartInst`,
`SiegelYOrbInst`, and the downstream `P3Inst`/`TateEvalAssembly`/`ComplexDlogBridge` bridges
are instantiated. -/
structure S7RemainingTwoPackagesInput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    Type 2 where
  orbitIn : S7OrbitChartInstInput P p 𝔫
  siegelIn : S7SiegelYOrbInstInput P p 𝔫 orbitIn
  bridgeIn : S7RemainingGlueBridgeInput P p 𝔫 hg hsqf orbitIn siegelIn

def design2NormModelContract_of_bridgeData {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫)
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q)
    [IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y']
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {hz_cl : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).c ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫}
    {hz_gen : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'))) ∉
        levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫}
    {evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData (mkTrueSetup P p 𝔫).G 𝔫 H_lin.ω_glob H_lin.lin_glob
        (mkTrueSetup P p 𝔫).G.ιO}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (B : S7RemainingGlueBridgeData P p 𝔫 hg hsqf H_lin
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin) OC
      hL_ne hU_fin hz_cl hz_gen evalDataGlob B_true) :
    Design2NormModelContract P p 𝔫 hg :=
  match B with
  | ⟨hbdry_c, triv_cl, _, stab, cocycle, _, rfl, analytic⟩ =>
    mkDesign2NormModelContractTrue_of_tateTriv P p 𝔫 H_lin OC
      (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl stab cocycle)
      (hIdent_of_trivCl hz_cl hz_gen hbdry_c triv_cl stab cocycle)
      (toTrueAnalyticTateBridgeInputOfTrivCl hz_cl hz_gen hbdry_c triv_cl stab cocycle
        evalDataGlob analytic)

/-- **End-to-end normalized-model contract (`Design2NormModelContract P p 𝔫 hg`)** from
`S7RemainingTwoPackagesInput P p 𝔫 hg hsqf`. -/
def design2NormModelContract_of_remainingTwo {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7RemainingTwoPackagesInput P p 𝔫 hg hsqf) :
    Design2NormModelContract P p 𝔫 hg :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
  let pkgHT := mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin
  let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I.orbitIn
  design2NormModelContract_of_bridgeData H_lin OC I.bridgeIn.data

/-- **End-to-end `S7GeomInput p F P 𝔫`** combining `design2NormModelContract_of_remainingTwo` with
`s7AutCTransportInput_unconditional`. -/
def s7GeomInput_of_remainingTwo {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)
    (hLat : IntegralLatticeFullProp) :
    S7GeomInput p F P 𝔫 :=
  (design2NormModelContract_of_remainingTwo I).toS7GeomInput hLat
    (s7AutCTransportInput_unconditional hg P 𝔫) hsqf

/-- **End-to-end `g ≥ 2` odd-weight constant-term lifting theorem** for all primes `p`
(including `p = 2`), discharged directly from `S7RemainingTwoPackagesInput`. -/
theorem routeCppConstTermLift_ge2_of_remainingTwo {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (I : S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v :=
  routeCppConstTermLift_ge2_of_design2Contract hg hLat P 𝔫
    (s7AutCTransportInput_unconditional hg P 𝔫) hsqf
    (design2NormModelContract_of_remainingTwo I) R ψ₀

/-- **Full `Lib.BrumerStark.SillimanPillar` discharge** from rank-1 constant-term lifting, `S3`,
`ClassicalX1`, and universal `S7RemainingTwoPackagesInput`. -/
theorem sillimanPillar_of_remainingTwo
    (hLat : IntegralLatticeFullProp)
    (hHasse : RouteCppHasseLiftProp)
    (hPow : Lib.BrumerStark.DyadicPowerTwoProp)
    (hrank1 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
      Module.finrank ℚ F = 1 →
      ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
        IsAdmissibleWeight p k 𝔫 R →
        let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
          ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
        ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
          ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
            ∀ (φ : R →+* ℂ) (f : AdelicFn F),
              f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
              qExp P k f = QExpansion.map φ G_k →
              constTermMap P p k 𝔫 f = φ ∘ v)
    (hRem : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)) :
    Lib.BrumerStark.SillimanPillar := by
  have hge2 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      PrimeToPSquarefreeProp F p 𝔫 → 1 < Module.finrank ℚ F → Nonempty (S7GeomInput p F P 𝔫) := by
    intro p _ F _ _ _ P 𝔫 hsqf hgt1
    obtain ⟨I⟩ := hRem p P 𝔫 hgt1 hsqf
    exact ⟨s7GeomInput_of_remainingTwo I hLat⟩
  exact sillimanPillar_of_routeCpp_seams hLat hHasse
    (routeCppConstTermLiftProp_of_geomInput_and_rankOne hge2 hrank1) hPow

end FinalGlueMain

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

