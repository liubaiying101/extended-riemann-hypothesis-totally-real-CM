module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.TateAndAnalyticGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.OrbitCocycleWire
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ComplexDlogBridge

/-!
# Canonical Orbit Data and Minimal Input `S7PreAssemblyInput`

Exports canonical orbit-level definitions (`pkgHT_unconditional`, `oc_unconditional`,
`bTrue_unconditional`, `ι_orb_unconditional`, `hι_orb_unconditional`, `trivClOfOrbit`,
`tateTrivOfOrbit`) and `S7PreAssemblyInput`, containing only the remaining analytic convergence and
standard-`q`-expansion hypotheses from `ThetaMinorBridge` and `StandardQExp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section PreAssemblyInput

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical `TrueCoverHodgeThetaPackage` on `mkTrueSetup P p 𝔫`. -/
abbrev pkgHT_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) :=
  mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫)

/-- Canonical `TrueOrbitCuspChartInput` built from `orbitIn_unconditional`. -/
abbrev oc_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :=
  mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
    (orbitIn_unconditional P p 𝔫 hg hsqf)

/-- Canonical transported `CompletedStalkHFracBundle` at every cusp `c : CuspPUnramFin p 𝔫`. -/
abbrev bTrue_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :=
  completedStalkHFracBundle_trueCover_of_orbit (oc_unconditional P p 𝔫 hg hsqf)
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb

/-- Canonical per-orbit punctured-cusp morphism `ι_orb q` into the abelian locus. -/
def ι_orb_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    (formalPuncturedCusp (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
    (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).U'.toScheme :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  letI : (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).U.FiniteIndex :=
    (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb q
  (orbitEmbeddedBundle (oc_unconditional P p 𝔫 hg hsqf)
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q).puncturedClosedMor hg
    (show (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).L ≠ ⊥ from
      (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb q)
    (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
    (hbdry_orb_chart_unconditional P p 𝔫 hg hsqf q)

/-- Factorization identity for `ι_orb_unconditional`. -/
theorem hι_orb_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    orbIotaCompat (oc_unconditional P p 𝔫 hg hsqf)
      (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q
      (ι_orb_unconditional P p 𝔫 hg hsqf q) := by
  let _ : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  let _ : (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).U.FiniteIndex :=
    (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb q
  exact (orbitEmbeddedBundle (oc_unconditional P p 𝔫 hg hsqf)
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q).puncturedClosedMor_comp hg
    (show (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).L ≠ ⊥ from
      (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb q)
    (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
    (hbdry_orb_chart_unconditional P p 𝔫 hg hsqf q)

/-- Closed-point Hodge trivialization at all cusps obtained by transporting `triv_orb` via
`transportTrivClFromOrbit` on `oc_unconditional`. -/
def trivClOfOrbit (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (formalPuncturedCusp (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).U'.toScheme)
    (hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      orbIotaCompat (oc_unconditional P p 𝔫 hg hsqf)
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q (ι_orb q))
    (triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅
        InvertibleSheaf.trivial _)
    (c : CuspPUnramFin p 𝔫) :
    letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
      isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
    let OC := oc_unconditional P p 𝔫 hg hsqf
    letI := hU_fin_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb c
    (InvertibleSheaf.pullback
      ((bTrue_unconditional P p 𝔫 hg hsqf c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q c))).obj
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅ InvertibleSheaf.trivial _ :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  let I' := orbitIn_unconditional P p 𝔫 hg hsqf
  let pkgHT := pkgHT_unconditional P p 𝔫 hg
  let OC := oc_unconditional P p 𝔫 hg hsqf
  let B_orb := (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb
  let B_true := bTrue_unconditional P p 𝔫 hg hsqf
  let hL_ne := hL_ne_of_orbitChart OC I'.hL_ne_orb
  let hU_fin := hU_fin_of_orbitChart OC I'.hU_fin_orb
  let hbdry := hbdry_c_unconditional P p 𝔫 hg hsqf pkgHT.Q
  let ι_cl := fun c₀ ↦ letI := hU_fin c₀;
    (B_true c₀).puncturedClosedMor hg (hL_ne c₀) (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫)
      (hbdry c₀)
  let hι_cl := fun c₀ ↦ letI := hU_fin c₀;
    (B_true c₀).puncturedClosedMor_comp hg (hL_ne c₀)
      (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫) (hbdry c₀)
  transportTrivClFromOrbit OC ι_orb triv_orb ι_cl
    (fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (ι_orb ⟦c₀⟧) (hι_orb ⟦c₀⟧) (ι_cl c₀) (hι_cl c₀)) c

/-- `TrueFormalTateTrivInput` built from `trivClOfOrbit`. -/
def tateTrivOfOrbit (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (formalPuncturedCusp (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).U'.toScheme)
    (hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      orbIotaCompat (oc_unconditional P p 𝔫 hg hsqf)
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q (ι_orb q))
    (triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅
        InvertibleSheaf.trivial _) :
    TrueFormalTateTrivInput (mkTrueSetup P p 𝔫) 𝔫 (pkgHT_unconditional P p 𝔫 hg)
      (oc_unconditional P p 𝔫 hg hsqf) :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  let I' := orbitIn_unconditional P p 𝔫 hg hsqf
  let OC := oc_unconditional P p 𝔫 hg hsqf
  toTrueFormalTateTrivInputOfTrivCl
    (hL_ne_of_orbitChart OC I'.hL_ne_orb)
    (hU_fin_of_orbitChart OC I'.hU_fin_orb)
    (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
    (trivClOfOrbit P p 𝔫 hg hsqf ι_orb hι_orb triv_orb)

/-- Standard `q`-expansion convergence obligation (`StdQExpBridge`) matching
`S7AnalyticGlueBridgeData.hconv_std_compat`. -/
def PreAssemblyConvStdProp {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F}
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (stdQExpLinear : StdQExpLinear (mkTrueSetup P p 𝔫) 𝔫 pkgHT stdM) : Prop :=
  ∀ (hpos : HPosProp F p 𝔫)
    (φO' : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO' : φO'.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤))
    (c : NarrowClassGroup F),
    let U := mkTrueSetup P p 𝔫
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO' hφO'
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO' (stdQExpLinear q r c s₀))
      (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ))

/-- Orbit-representative raw constant-term matching obligation (`OptionCBridge`) matching
`S7AnalyticGlueBridgeData.hraw_orb`. -/
def PreAssemblyRawOrbProp {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F}
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q)
    (TT : TrueFormalTateTrivInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT OC) : Prop :=
  ∀ (hpos : HPosProp F p 𝔫)
    (φO' : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO' : φO'.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤)),
    let U := mkTrueSetup P p 𝔫
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO' hφO'
    normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift (hodgeOfPkg pkgHT)
          pkgHT.Q.hπ_over pkgHT.eℒ C q r s))
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO' (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s)

/-- Per-orbit consecutive-weight `hasConvCuspSection` obligation (`OptionCBridge`) at
`k₀ q` and `k₀ q + 1`. -/
def PreAssemblyConvWtProp (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (formalPuncturedCusp (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
      (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).U'.toScheme)
    (hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      orbIotaCompat (oc_unconditional P p 𝔫 hg hsqf)
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q (ι_orb q))
    (triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅
        InvertibleSheaf.trivial _)
    (k₀ : Quotient (cuspDiaSetoid p 𝔫) → ℕ) : Prop :=
  ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (k : ℕ), (k = k₀ q ∨ k = k₀ q + 1) →
    hasConvCuspSection (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)) hg
      (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q)
      (orbitEmbeddedBundle (oc_unconditional P p 𝔫 hg hsqf)
        (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb q)
      ((orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb q)
      (ι_orb q) (hι_orb q) (triv_orb q)
      (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
      (η_unr_unconditional P p 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)
        (compQ (mkPrimeToPCuspPackage p 𝔫) q)
        (compat_unconditional P p 𝔫 hg hsqf q).g_q φO hφO)
      (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO q) k

/-- Minimal remaining input for the `S7` (`g ≥ 2`) Design-2 endgame, containing ONLY the
outputs of `OptionCBridge` (`triv_orb`, `k₀`, `hconv_wt`, `hraw_orb`) and `StdQExpBridge`
(`stdM`, `stdQExpLinear`, `hconv_std_compat`). Use `ι_orb_unconditional` and
`hι_orb_unconditional` for the canonical punctured-cusp morphisms `ι_orb`, `hι_orb`. -/
structure S7PreAssemblyInput (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫) :
    Type 2 where
  φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ
  hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO
  ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (formalPuncturedCusp (embOrbChartOf (oc_unconditional P p 𝔫 hg hsqf) q).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')).toScheme ⟶
    (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).U'.toScheme
  hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    orbIotaCompat (oc_unconditional P p 𝔫 hg hsqf)
      (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q (ι_orb q)
  triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω ≅
      InvertibleSheaf.trivial _
  k₀ : Quotient (cuspDiaSetoid p 𝔫) → ℕ
  hconv_wt : PreAssemblyConvWtProp P p 𝔫 hg hsqf φO hφO ι_orb hι_orb triv_orb k₀
  stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  stdQExpLinear : StdQExpLinear (mkTrueSetup P p 𝔫) 𝔫 (pkgHT_unconditional P p 𝔫 hg) stdM
  hconv_std_compat : PreAssemblyConvStdProp (pkgHT_unconditional P p 𝔫 hg) stdM stdQExpLinear
  hraw_orb : PreAssemblyRawOrbProp (pkgHT_unconditional P p 𝔫 hg)
    (oc_unconditional P p 𝔫 hg hsqf) (tateTrivOfOrbit P p 𝔫 hg hsqf ι_orb hι_orb triv_orb)

private lemma hraw_orb_unfold_aux {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf) :
    letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
      isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
    PreAssemblyRawOrbProp (pkgHT_unconditional P p 𝔫 hg) (oc_unconditional P p 𝔫 hg hsqf)
      (toTrueFormalTateTrivInputOfTrivCl
        (hL_ne_of_orbitChart (oc_unconditional P p 𝔫 hg hsqf)
          (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb)
        (hU_fin_of_orbitChart (oc_unconditional P p 𝔫 hg hsqf)
          (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
        (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)) :=
  I.hraw_orb

/-- Unfolded form of `S7PreAssemblyInput.hraw_orb` stated directly on
`toTrueFormalTateTrivInputOfTrivCl`. -/
theorem S7PreAssemblyInput.hraw_orb_trivCl {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf) :
    letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
      isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
    ∀ (hpos : HPosProp F p 𝔫) (φO' : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
      (hφO' : φO'.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
      (q : ℕ) (r : Fin (pkgHT_unconditional P p 𝔫 hg).m) (q_orb : Quotient (cuspDiaSetoid p 𝔫))
      (s : Γ((TauCeti.tensorPow (pkgHT_unconditional P p 𝔫 hg).Q.toPow.toQuot.ℒ_even q).obj ⊗
        (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ℰ_O r, ⊤)),
      let k : ℤ := 2 * ((pkgHT_unconditional P p 𝔫 hg).m * q + r.1) + 1
      let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding (mkTrueSetup P p 𝔫) 𝔫
        (pkgHT_unconditional P p 𝔫 hg).Q.toPow.toQuot
        (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
        (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob
        (pkgHT_unconditional P p 𝔫 hg).m (pkgHT_unconditional P p 𝔫 hg).hm φO' hφO'
      normFactor (oc_unconditional P p 𝔫 hg hsqf).pkg.P' k
          ((oc_unconditional P p 𝔫 hg hsqf).pkg.rep q_orb).cl *
          rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg))
            (pkgHT_unconditional P p 𝔫 hg).Q.hπ_over (pkgHT_unconditional P p 𝔫 hg).eℒ C q r s))
            (cuspRepToGL (oc_unconditional P p 𝔫 hg hsqf).pkg.P'
              ((oc_unconditional P p 𝔫 hg hsqf).pkg.rep q_orb)) =
        φO' ((toTrueFormalTateTrivInputOfTrivCl
          (hL_ne_of_orbitChart (oc_unconditional P p 𝔫 hg hsqf)
            (orbitIn_unconditional P p 𝔫 hg hsqf).hL_ne_orb)
          (hU_fin_of_orbitChart (oc_unconditional P p 𝔫 hg hsqf)
            (orbitIn_unconditional P p 𝔫 hg hsqf).hU_fin_orb)
          (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
          (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)).tateConstTermLiftLinear
            q r (Quotient.out q_orb) s) :=
  hraw_orb_unfold_aux I

/-- Converts any `S7AnalyticGlueBridgeData` directly into `TrueAnalyticTateBridgeInput`. -/
def toTrueAnalyticTateBridgeInput_of_AG
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {hg : 2 ≤ Module.finrank ℚ F} {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData
      (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) (hodgeOfPkg pkgHT) hpos}
    {TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC}
    {evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO}
    (AG : S7AnalyticGlueBridgeData hg U 𝔫 H_lin pkgHT OC E TT evalDataGlob) :
    TrueAnalyticTateBridgeInput U 𝔫 pkgHT OC E where
  TT := TT
  evalDataGlob := evalDataGlob
  wTriv := AG.wTriv
  hwTriv := AG.hwTriv
  stdM := AG.stdM
  stdQExpLinear := AG.stdQExpLinear
  hconv_std hpos φO hφO q r s₀ c :=
    isConvergentQSeries_smul_twoPiIPow _ (AG.hconv_std_compat hpos φO hφO q r s₀ c)
  hraw_orb := AG.hraw_orb
  hbdry_orb := AG.hbdry_orb

end PreAssemblyInput

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
