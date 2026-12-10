module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalQExpMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.NormalizedBdryTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.TateSheafGenerators
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.TrueConstTermMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueAnalyticBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.Unconditional
import Mathlib.Tactic.HaveI

/-!
# Analytic-Frame Construction `mkTrueAnalyticFrameInput` (All Primes `p`, Including `p = 2`)

Combines the formal Tate `q`-expansion, rescaled complex uniformisation evaluation, normalized
boundary trivialization, and constant-term matching with `mkTrueCoverHodgeThetaPackage_trueSetup`:
1. `TrueAnalyticTateBridgeInput`: bundles `TrueFormalTateTrivInput` (matching
   `TateScheme/Interface.lean`), canonical `GlobalComplexHodgeEvalData ... U.G.ιO`, `G_dia`-invariant
   boundary renormalization unit `wTriv`, standard-cusp `IsConvergentQSeries` compatibility
   (`hconv_std`), and orbit-representative constant-term compatibility (`hraw_orb`, `hbdry_orb`).
2. `mkTrueAnalyticFrameInput`: constructs `TrueAnalyticFrameInput` with `eℒ`/`heℒ` from `pkgHT`,
   `qFormalO` and `hqExp_raw` via `FormalQExpMap`, `htrivO₀` via
   `NormalizedBdryTriv.htrivO₀_of_trueCover`, and `hconstTerm_cusp` via `TrueConstTermMatch`.
3. `mkTrueAnalyticFrameInput_trueSetup`, `mkDesign2NormModelContractTrue_of_tateTriv`, and
   `mkS7GeomInputTrue_of_tateTriv`: end-to-end construction for all primes `p` (including `p = 2`)
   on `mkTrueSetup P p 𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

section MainAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}

/-- Renormalized boundary trivialization typed directly on
`(mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary.iBdry_O`. -/
def htrivO₀_of_boundaryData (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) H hpos)
    (w : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hw : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → w c₁ = w c₂) :
    (InvertibleSheaf.pullback
      (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary.iBdry_O).obj
        Q.toPow.toQuot.ℒ_even ≅
      InvertibleSheaf.trivial _ :=
  letI : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  let D := mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E
  htriv_bdry_renormalized D.closedBoundary (fun _ _ hne ↦ OC.hsep hne)
    (htriv_bdry_any D.closedBoundary Q.toPow.toQuot.ℒ_even) w hw

/-- Standard-`∞` `StdQExpLinear` specialization obtained from `TT.tateQExpLiftLinear` at
`stdInftyCuspFin P p 𝔫 c` (kept for callers whose `OC.chart (stdInftyCuspFin ...)` is unshifted). -/
def stdQExpLinearOfTateTriv {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q} (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC) :
    StdQExpLinear U 𝔫 pkgHT (fun c ↦ (OC.chart (stdInftyCuspFin P p 𝔫 c)).M_hi) := fun q r c ↦
  letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨pkgHT.Q.toPow.toQuot.sBase⟩
  letI : Module (levelCoverTrue U 𝔫).E.O'
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  let c_inf := stdInftyCuspFin P p 𝔫 c
  letI : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c_inf).T :=
    (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
  let toFQ : (OC.chart c_inf).T →ₗ[(levelCoverTrue U 𝔫).E.O']
      FormalQSeries F (OC.chart c_inf).M_hi (levelCoverTrue U 𝔫).E.O' :=
    { toFun := fun x ↦ x.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  toFQ.comp (TT.tateQExpLiftLinear q r c_inf)

/-- Complete Tate-analytic bridge input assembling `TrueAnalyticFrameInput` from
`(H_lin, pkgHT, OC, E)`, a formal punctured-spectrum Tate trivialization `TT`, and an arbitrary
standard-`∞` `O'`-linear formal `q`-expansion family `stdQExpLinear` (decoupled from the possibly
Borel-shifted orbit-transported chart `OC.chart (stdInftyCuspFin P p 𝔫 c)`). -/
structure TrueAnalyticTateBridgeInput (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {H_lin : TrueCoverHodgeLinInput U.G 𝔫}
    (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm) hpos) : Type 2 where
  TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC
  evalDataGlob : HPosProp F p 𝔫 → GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO
  wTriv : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ
  hwTriv : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → wTriv c₁ = wTriv c₂
  stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  stdQExpLinear : StdQExpLinear U 𝔫 pkgHT stdM
  hconv_std : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤))
    (c : NarrowClassGroup F),
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (twoPiIPow F (k : ℤ) • TateCuspData.mapFormalQSeries φO (stdQExpLinear q r c s₀))
      (fun τ ↦ normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)
  hraw_orb : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm).ℰ_O r, ⊤)),
    normFactor OC.pkg.P' (2 * (pkgHT.m * q + r.1) + 1 : ℤ) (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P (2 * (pkgHT.m * q + r.1) + 1 : ℤ) 𝔫
          (anOOfLift (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob
            H_lin.lin_glob pkgHT.m pkgHT.hm) pkgHT.Q.hπ_over pkgHT.eℒ
            ((evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
              H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO) q r s))
          (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO (TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s)
  hbdry_orb : ∀ (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm).ℰ_O r, ⊤)),
    (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm) E)
        hpos (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC
          (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
            pkgHT.m pkgHT.hm) E wTriv hwTriv) q r s).1
        (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (Quotient.out q_orb) :
        (levelCoverTrue U 𝔫).E.O') *
        TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s

/-- **Lane A Main Export (`mkTrueAnalyticFrameInput`):** assembles a complete
`TrueAnalyticFrameInput` on `levelCoverTrue U 𝔫` from `(H_lin, pkgHT, OC, E, TateTriv)`. -/
def mkTrueAnalyticFrameInput (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm) hpos)
    (TateTriv : TrueAnalyticTateBridgeInput U 𝔫 pkgHT OC E) :
    TrueAnalyticFrameInput U 𝔫 pkgHT.Q OC H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm E where
  eℒ := pkgHT.eℒ
  heℒ := pkgHT.heℒ
  evalDataGlob := TateTriv.evalDataGlob
  qFormalO := qFormalOOfStdLinear TateTriv.stdQExpLinear
  hqExp_raw hpos φO hφO q r s₀ :=
    hqExp_raw_of_stdConvergence TateTriv.stdQExpLinear (TateTriv.evalDataGlob hpos) φO hφO q r s₀
      (TateTriv.hconv_std hpos φO hφO q r s₀)
  htrivO₀ := htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC
    (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm) E TateTriv.wTriv TateTriv.hwTriv
  hconstTerm_cusp hpos φO hφO q r s₀ :=
    hconstTerm_cusp_of_orbitRep hg
      (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm) E)
      OC.pkg pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ hpos
      (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm) E TateTriv.wTriv TateTriv.hwTriv)
      ((TateTriv.evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
        H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO)
      q r (fun q_orb s ↦ TateTriv.TT.tateConstTermLiftLinear q r (Quotient.out q_orb) s)
      (TateTriv.hraw_orb hpos φO hφO q r)
      (TateTriv.hbdry_orb hpos q r) s₀

/-- **Unconditional All-`p` (Including `p = 2`) `TrueAnalyticFrameInput` on `mkTrueSetup P p 𝔫`:**
eliminates `pkgHT` via `mkTrueCoverHodgeThetaPackage_trueSetup`, parameterized ONLY on
`(H_lin, OC, E, TateTriv)`. -/
def mkTrueAnalyticFrameInput_trueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫)
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData
        (trueClosedBoundary (mkTrueSetup P p 𝔫) 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q.toPow.toQuot
          H_lin.ω_glob H_lin.lin_glob
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).hm) hpos)
    (TateTriv : TrueAnalyticTateBridgeInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin) OC E) :
    TrueAnalyticFrameInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q OC
      H_lin.ω_glob H_lin.lin_glob
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).hm E :=
  mkTrueAnalyticFrameInput (mkTrueSetup P p 𝔫) 𝔫 H_lin
    (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin) OC E TateTriv

/-- **End-to-End All-`p` `Design2NormModelContract P p 𝔫 hg`** from `(H_lin, OC, E, hIdent, TateTriv)`. -/
def mkDesign2NormModelContractTrue_of_tateTriv (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫)
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData
        (trueClosedBoundary (mkTrueSetup P p 𝔫) 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q.toPow.toQuot
          H_lin.ω_glob H_lin.lin_glob
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).hm) hpos)
    (hIdent : ∀ (hpos : HPosProp F p 𝔫)
      (r : Fin (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m)
      (y : ↥(quotient (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (TrueCuspStalkIdentOfTateEval (mkTrueSetup P p 𝔫) 𝔫 OC.toS7OrbitCuspChartData
          (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫
            (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q.toPow.toQuot
            H_lin.ω_glob H_lin.lin_glob
            (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m
            (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).hm)
          hpos (E hpos) r y))
    (TateTriv : TrueAnalyticTateBridgeInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin) OC E) :
    Design2NormModelContract P p 𝔫 hg :=
  let pkgHT := mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin
  mkDesign2NormModelContractTrue (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q OC
    H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm E hIdent
    (mkTrueAnalyticFrameInput (mkTrueSetup P p 𝔫) 𝔫 H_lin pkgHT OC E TateTriv)

/-- **End-to-End All-`p` `S7GeomInput p F P 𝔫`** from `(hLat, T, hsqf, H_lin, OC, E, hIdent, TateTriv)`. -/
def mkS7GeomInputTrue_of_tateTriv (hLat : IntegralLatticeFullProp) (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫)
    (OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData
        (trueClosedBoundary (mkTrueSetup P p 𝔫) 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q.toPow.toQuot
          H_lin.ω_glob H_lin.lin_glob
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m
          (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).hm) hpos)
    (hIdent : ∀ (hpos : HPosProp F p 𝔫)
      (r : Fin (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m)
      (y : ↥(quotient (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (TrueCuspStalkIdentOfTateEval (mkTrueSetup P p 𝔫) 𝔫 OC.toS7OrbitCuspChartData
          (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫
            (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).Q.toPow.toQuot
            H_lin.ω_glob H_lin.lin_glob
            (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).m
            (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin).hm)
          hpos (E hpos) r y))
    (TateTriv : TrueAnalyticTateBridgeInput (mkTrueSetup P p 𝔫) 𝔫
      (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin) OC E) :
    S7GeomInput p F P 𝔫 :=
  (mkDesign2NormModelContractTrue_of_tateTriv P p 𝔫 H_lin OC E hIdent TateTriv).toS7GeomInput
    hLat T hsqf

end MainAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
