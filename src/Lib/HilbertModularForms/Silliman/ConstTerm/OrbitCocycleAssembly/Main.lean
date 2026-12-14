module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.BdryOrbTrivClWire
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.DiaCocycleWire
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.GenericTrivClWire
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.OrbitBorelStabWire
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelIntegrationDischarge
import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitCocycleBridge
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SillimanAssembly

/-!
# Orbit-Cocycle Constant-Term Assembly (`g ≥ 2`, All Primes `p`)

Combines `OrbitChartWiring`, `GeneralCuspSiegel`, `GenericBoundary`, and `StabilizerCocycle`
on the tightened split-cusp charts `(orbitIn_unconditional, siegelIn_unconditional)`, leaving only
`S7PreAssemblyInput` (supplied by `ThetaMinorBridge` and `StandardQExp`).

Exports:
- `cocycle_of_preAssembly`: full `S7TateCocycleProp` from `S7PreAssemblyInput`.
- Signed constant-term assembly using `repOutBorelSign`:
  - `design2NormModelContract_of_preAssembly`
  - `s7GeomInput_of_preAssembly`
  - `routeCppConstTermLift_ge2_of_preAssembly`
  - `sillimanPillar_of_preAssembly`
- `s7RemainingTwoPackagesInput_of_preAssembly_and_sign` (under `repOutBorelSign = 1`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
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
  Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section PreAssemblyMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section AbstractGlue
variable {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
  [IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y']

private lemma cocycle_of_dia_cl_trivCl
    {pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫)}
    {OC : TrueOrbitCuspChartInput (mkTrueSetup P p 𝔫) 𝔫 pkgHT.Q}
    {hL_ne : ∀ c, (OC.chart c).L ≠ ⊥} {hU_fin : ∀ c, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c, CompletedStalkHFracBundle (OC.chart c)}
    (hbdry : ∀ c (y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'),
      y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫 → y ⤳ (OC.chart c).c →
        y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (triv_cl : ∀ c, letI := hU_fin c;
      (InvertibleSheaf.pullback ((B_true c).puncturedClosedMor hg (hL_ne c)
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫) (hbdry c))).obj
        (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
    (S : S7TateStabData OC)
    (hring_cl : ∀ (c : CuspPUnramFin p 𝔫)
      (f : CuspFormalRing OC c (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'),
      (∀ (h : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫
            ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom = (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) (B_true c).e_cl (B_true c).e_cl f = f) ↔
        (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
        (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0))
    (hring_gen : ∀ (c : CuspPUnramFin p 𝔫)
      (f : CuspFormalRing OC c (FractionRing (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O')),
      (∀ (h : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫
            ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom = (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hfix) (B_true c).e_gen (B_true c).e_gen f = f) ↔
        (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
        (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0))
    (hdia_cl :
      let C := toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry triv_cl (triv_gen_of_trivCl hbdry triv_cl)
      HPosProp F p 𝔫 → ∀ (r : Fin (hodgeOfPkg pkgHT).m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
        (c : CuspPUnramFin p 𝔫) (g : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
        (_hg_dia : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).eDia (QuotientGroup.mk g) =
          rayClassMk (narrowRayModulus 𝔫) 𝔞)
        (hsec_g : (OC.chart c).section_ ≫
            ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom =
          (OC.chart (cuspDiaAct p 𝔞 c)).section_)
        (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) x) =
          FormalRingQ0Lat.constCoeffHom (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' x),
        evalUnitEndTop (formalCuspCocycleEnd (hodgeOfPkg pkgHT).linω (2 * r.1 + 1) g
            (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c))
            (formalPuncturedCuspIsoOfRingEquiv _ _ hconst)
            (formalPuncturedCuspIsoOfAut_comp_ι (hodgeOfPkg pkgHT) g (cuspClosedPt_act_eq OC hsec_g)
              _ (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) hconst (C.ι_cl c)
              (C.ι_cl (cuspDiaAct p 𝔞 c)) (C.hι_cl c) (C.hι_cl (cuspDiaAct p 𝔞 c)))
            (C.triv_cl c) (C.triv_cl (cuspDiaAct p 𝔞 c))) =
          puncturedCuspGlobalRingHom _ _
            (FormalRingQ0Lat.constHom _ (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c))) :
    S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry triv_cl
      (triv_gen_of_trivCl hbdry triv_cl)) S :=
  let hstab_cl := fun hpos ↦ hcocycle_stab_cl_of_dia_cl
    (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry triv_cl (triv_gen_of_trivCl hbdry triv_cl))
    hpos (hdia_cl hpos)
  { hstab_ring_cl := hring_cl
    hstab_ring_gen := hring_gen
    hcocycle_stab_cl := hstab_cl
    hcocycle_stab_gen := hcocycle_stab_gen_of_cl_of_trivCl hbdry triv_cl hstab_cl
    hcocycle_dia_cl := hdia_cl
    hcocycle_dia_gen := hcocycle_dia_gen_of_cl_of_trivCl hbdry triv_cl hdia_cl
    hconst_cl_gen := hconst_cl_gen_of_trivCl hbdry triv_cl }

section AbsU
variable {m_aux : ℕ} [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  {hL_ne : ∀ c, (OC.chart c).L ≠ ⊥} {hU_fin : ∀ c, (OC.chart c).U.FiniteIndex}
  (hz_cl : ∀ c, (OC.chart c).c ∉ levelCoverTrueAbelianOpen U 𝔫)
  (hz_gen : ∀ c, (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉
    levelCoverTrueAbelianOpen U 𝔫)
  {B_true : ∀ c, CompletedStalkHFracBundle (OC.chart c)}
  (hbdry : ∀ c (y : (levelCoverTrue U 𝔫).Y'), y ∉ levelCoverTrueAbelianOpen U 𝔫 →
    y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
  (triv_cl : ∀ c, letI := hU_fin c;
    (InvertibleSheaf.pullback ((B_true c).puncturedClosedMor hg (hL_ne c)
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
  {triv_gen : ∀ c,
    (InvertibleSheaf.pullback ((B_true c).puncturedGenericMor
      (levelCoverTrueAbelianOpen U 𝔫) (hbdry_η_of_trueCover OC c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _}
  (S : S7TateStabData OC)
  (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry triv_cl triv_gen) S)
  (evalDataGlob : HPosProp F p 𝔫 →
    GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
  (stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  (stdQExpLinear : StdQExpLinear U 𝔫 pkgHT stdM)
  (hconv_std : ∀ (hpos : HPosProp F p 𝔫) (φO' : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO' : φO'.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤))
    (c : NarrowClassGroup F),
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO' hφO'
    IsConvergentQSeries (TateCuspData.mapFormalQSeries φO' (stdQExpLinear q r c s₀))
      (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C k (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)))
  (hraw_orb : ∀ (hpos : HPosProp F p 𝔫) (φO' : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO' : φO'.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤)),
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO' hφO'
    normFactor OC.pkg.P' k (OC.pkg.rep q_orb).cl *
        rawConstTerm 𝔫 (ofComponents P k 𝔫 (anOOfLift (hodgeOfPkg pkgHT)
          pkgHT.Q.hπ_over pkgHT.eℒ C q r s)) (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      φO' ((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry triv_cl).tateConstTermLiftLinear
        q r (Quotient.out q_orb) s))

omit [IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'] in
/-- Abstract `S7AnalyticGlueBridgeData` for the signed evaluation data. -/
def mkAnalyticGlue_signed :
    S7AnalyticGlueBridgeData hg U 𝔫 H_lin pkgHT OC
      (toS7TateConstTermEvalDataSignedOfTrivCl hz_cl hz_gen hbdry triv_cl S HC)
      (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry triv_cl) evalDataGlob :=
  ⟨wTriv_of_trivCl hbdry triv_cl, hwTriv_of_trivCl hbdry triv_cl,
    stdM, stdQExpLinear, hconv_std, hraw_orb,
    hbdry_orb_of_signedEval_of_trivCl hz_cl hz_gen hbdry triv_cl S HC⟩

omit [IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'] in
private def mkAnalyticGlue_of_sign
    (hsign : ∀ q_orb : Quotient (cuspDiaSetoid p 𝔫),
      (repOutBorelSign OC.pkg (levelCoverTrue U 𝔫).E.O' q_orb : (levelCoverTrue U 𝔫).E.O') = 1) :
    S7AnalyticGlueBridgeData hg U 𝔫 H_lin pkgHT OC
      (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry triv_cl S HC)
      (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry triv_cl) evalDataGlob :=
  ⟨wTriv_of_trivCl hbdry triv_cl, hwTriv_of_trivCl hbdry triv_cl,
    stdM, stdQExpLinear, hconv_std, hraw_orb,
    hbdry_orb_of_sign_of_trivCl hz_cl hz_gen hbdry triv_cl S HC hsign⟩
end AbsU
end AbstractGlue

/-- Assembled `S7TateCocycleProp` from `S7PreAssemblyInput`. -/
theorem cocycle_of_preAssembly {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf) :
    letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
      isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
    let I' := orbitIn_unconditional P p 𝔫 hg hsqf
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let OC := oc_unconditional P p 𝔫 hg hsqf
    let hbdry := hbdry_c_unconditional P p 𝔫 hg hsqf pkgHT.Q
    let triv_cl := trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb
    S7TateCocycleProp
      (toS7TateCoreCtxOfTrivCl
        (hL_ne_of_orbitChart OC I'.hL_ne_orb)
        (hU_fin_of_orbitChart OC I'.hU_fin_orb)
        hbdry triv_cl (triv_gen_of_trivCl hbdry triv_cl))
      (s7TateStabData_unconditional P p 𝔫 hg hsqf pkgHT I.φO I.hφO) := by
  let _ : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  let pkgHT := pkgHT_unconditional P p 𝔫 hg
  let hbdry := hbdry_c_unconditional P p 𝔫 hg hsqf pkgHT.Q
  let triv_cl := trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb
  exact cocycle_of_dia_cl_trivCl hbdry triv_cl
    (s7TateStabData_unconditional P p 𝔫 hg hsqf pkgHT I.φO I.hφO)
    (hstab_ring_cl_unconditional P p 𝔫 hg hsqf pkgHT I.φO I.hφO)
    (hstab_ring_gen_unconditional P p 𝔫 hg hsqf pkgHT I.φO I.hφO)
    (hcocycle_dia_cl_unconditional P p 𝔫 hg hsqf pkgHT I.φO I.hφO
      I.ι_orb I.hι_orb I.triv_orb I.k₀ I.hconv_wt _ rfl (fun _ ↦ rfl))

/-- **Unconditional `Design2NormModelContract P p 𝔫 hg`** from `S7PreAssemblyInput`, using the
sign-adjusted `toS7TateConstTermEvalDataSignedOfTrivCl` (no `repOutBorelSign = 1` needed). -/
def design2NormModelContract_of_preAssembly {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf) :
    Design2NormModelContract P p 𝔫 hg :=
  letI : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  mkDesign2NormModelContractTrue_of_tateTriv P p 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫)
    (oc_unconditional P p 𝔫 hg hsqf)
    (toS7TateConstTermEvalDataSignedOfTrivCl
      (hz_cl_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
        (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
      (hz_gen_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
        (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
      (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
      (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)
      (s7TateStabData_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg) I.φO I.hφO)
      (cocycle_of_preAssembly I))
    (hIdent_signed_of_trivCl
      (hz_cl_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
        (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
      (hz_gen_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
        (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
      (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
      (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)
      (s7TateStabData_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg) I.φO I.hφO)
      (cocycle_of_preAssembly I))
    (toTrueAnalyticTateBridgeInput_of_AG
      (mkAnalyticGlue_signed
        (hz_cl_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
          (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
        (hz_gen_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
          (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
        (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)
        (s7TateStabData_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg) I.φO I.hφO)
        (cocycle_of_preAssembly I) (evalDataGlob_trueSetup hg P p 𝔫)
        I.stdM I.stdQExpLinear I.hconv_std_compat I.hraw_orb_trivCl))

/-- **Unconditional `S7GeomInput p F P 𝔫`** from `S7PreAssemblyInput`. -/
def s7GeomInput_of_preAssembly {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf) (hLat : IntegralLatticeFullProp) :
    S7GeomInput p F P 𝔫 :=
  (design2NormModelContract_of_preAssembly I).toS7GeomInput hLat
    (s7AutCTransportInput_unconditional hg P 𝔫) hsqf

/-- **End-to-end `g ≥ 2` odd-weight constant-term lifting theorem** from `S7PreAssemblyInput` and
fixed-`(F, P, 𝔫)` integral-lattice fullness. -/
theorem routeCppConstTermLift_ge2_of_preAssembly_of_full {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hLat : ∀ k : ℤ, 2 ≤ k → IntegralLatticeFull P k 𝔫)
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf)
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
  routeCppConstTermLift_ge2_of_design2Contract_of_full hg P 𝔫 hLat
    (s7AutCTransportInput_unconditional hg P 𝔫) hsqf
    (design2NormModelContract_of_preAssembly I) R ψ₀

/-- **End-to-end `g ≥ 2` odd-weight constant-term lifting theorem** from `S7PreAssemblyInput`. -/
theorem routeCppConstTermLift_ge2_of_preAssembly {p : ℕ} [Fact p.Prime]
    (hg : 2 ≤ Module.finrank ℚ F) (hLat : IntegralLatticeFullProp)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf)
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
  routeCppConstTermLift_ge2_of_preAssembly_of_full hg P 𝔫 (fun k hk ↦ (hLat F P k hk 𝔫).1)
    hsqf I R ψ₀

/-- **Full `Lib.BrumerStark.SillimanPillar` discharge** from universal `S7PreAssemblyInput`. -/
theorem sillimanPillar_of_preAssembly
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
    (hPre : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
      (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫),
      Nonempty (S7PreAssemblyInput P p 𝔫 hg hsqf)) :
    Lib.BrumerStark.SillimanPillar := by
  have hge2 : ∀ (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰),
      PrimeToPSquarefreeProp F p 𝔫 → 1 < Module.finrank ℚ F → Nonempty (S7GeomInput p F P 𝔫) := by
    intro p _ F _ _ _ P 𝔫 hsqf hgt1
    obtain ⟨I⟩ := hPre p P 𝔫 hgt1 hsqf
    exact ⟨s7GeomInput_of_preAssembly I hLat⟩
  exact sillimanPillar_of_routeCpp_seams hLat hHasse
    (routeCppConstTermLiftProp_of_geomInput_and_rankOne hge2 hrank1) hPow

/-- Exact `Nonempty (S7RemainingTwoPackagesInput P p 𝔫 hg hsqf)` from `S7PreAssemblyInput` plus
the `repOutBorelSign = 1` compatibility required by `S7RemainingGlueBridgeData.hE`. -/
theorem s7RemainingTwoPackagesInput_of_preAssembly_and_sign {P : PolarizationData F}
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F} {hsqf : PrimeToPSquarefreeProp F p 𝔫}
    (I : S7PreAssemblyInput P p 𝔫 hg hsqf)
    (hsign : ∀ q_orb : Quotient (cuspDiaSetoid p 𝔫),
      (repOutBorelSign (oc_unconditional P p 𝔫 hg hsqf).pkg
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' q_orb :
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O') = 1) :
    Nonempty (S7RemainingTwoPackagesInput P p 𝔫 hg hsqf) := by
  let _ : IsLocallyNoetherian (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y' :=
    isLocallyNoetherian_levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫
  exact ⟨{
    orbitIn := orbitIn_unconditional P p 𝔫 hg hsqf
    siegelIn := siegelIn_unconditional P p 𝔫 hg hsqf
    bridgeIn := ⟨{
      hbdry_c := hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q
      triv_cl := trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb
      triv_gen := triv_gen_of_trivCl
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
        (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)
      stab := s7TateStabData_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg) I.φO I.hφO
      cocycle := cocycle_of_preAssembly I
      analytic := mkAnalyticGlue_of_sign
        (hz_cl_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
          (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
        (hz_gen_of_trueOrbitChart (oc_unconditional P p 𝔫 hg hsqf)
          (orbitIn_unconditional P p 𝔫 hg hsqf).hsec_cusp)
        (hbdry_c_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg).Q)
        (trivClOfOrbit P p 𝔫 hg hsqf I.ι_orb I.hι_orb I.triv_orb)
        (s7TateStabData_unconditional P p 𝔫 hg hsqf (pkgHT_unconditional P p 𝔫 hg) I.φO I.hφO)
        (cocycle_of_preAssembly I) (evalDataGlob_trueSetup hg P p 𝔫)
        I.stdM I.stdQExpLinear I.hconv_std_compat I.hraw_orb_trivCl hsign
    }⟩
  }⟩

end PreAssemblyMain

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
