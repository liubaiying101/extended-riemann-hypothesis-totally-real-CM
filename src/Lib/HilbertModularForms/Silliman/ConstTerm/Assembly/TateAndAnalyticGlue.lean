module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTrivNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.EvalBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ComplexDlogBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.GenericStalkCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentBuilder

/-!
# Tate and Analytic Glue Assembly

Assembles `CompletedStalkHFracBundle`, `S7TateCoreCtx`, `S7TateCocycleProp`, and
`S7AnalyticGlueBridgeData` into:
1. `he_gen_O_of_bundle` & `he_gen_const_of_bundle` (linking `CompletedStalkHFracBundle` to
   `TrueCoverFormalHodgeTrivInput.he_gen_O` / `he_gen_const`);
2. `toOptionCCuspTrivData` & `toTrueFormalTateTrivInput`;
3. `toTrueCoverFormalHodgeTrivInput`, `toS7TateConstTermEvalData`, & `hIdent_of_formalGlue`;
4. `toTrueAnalyticTateBridgeInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section AssemblyBuilders

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F} {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}

/-- Builds `TrueFormalTateTrivInput` directly from any `hbdry_c` and `triv_cl`, ensuring
`(trivHodge c).ι = (B_true c).puncturedClosedMor ...` and `(trivHodge c).triv = triv_cl c`
definitionally. -/
def toTrueFormalTateTrivInputOfTrivCl [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex)
    (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
      ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
        y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (triv_cl : ∀ c : CuspPUnramFin p 𝔫,
      let _ := hU_fin c
      (InvertibleSheaf.pullback
        ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
          (hbdry_c c))).obj
        (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _) :
    TrueFormalTateTrivInput U 𝔫 pkgHT OC :=
  mkTrueFormalTateTrivInput_of_trivHodge U 𝔫 pkgHT OC hL_ne hU_fin
    (fun c ↦
      letI := hU_fin c
      { ι := (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c)
        triv := triv_cl c })
    (fun c ↦ letI := hU_fin c; puncturedClosedMor_hι_over hg OC c (hL_ne c) (B_true c) (hbdry_c c))

/-- Assembles `S7TateCoreCtx` directly from `B_true`, `hbdry_c`, `triv_cl`, and `triv_gen`. -/
def toS7TateCoreCtxOfTrivCl [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex)
    (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
      ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
        y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (triv_cl : ∀ c : CuspPUnramFin p 𝔫,
      let _ := hU_fin c
      (InvertibleSheaf.pullback
        ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
          (hbdry_c c))).obj
        (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
    (triv_gen : ∀ c : CuspPUnramFin p 𝔫,
      (InvertibleSheaf.pullback
        ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫)
          (hbdry_η_of_trueCover OC c))).obj
        (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _) :
    S7TateCoreCtx hg U 𝔫 H_lin pkgHT OC (hodgeOfPkg pkgHT) where
  hL_ne := hL_ne
  hU_fin := hU_fin
  e_cl c := (B_true c).e_cl
  e_gen c := (B_true c).e_gen
  ι_cl c :=
    letI := hU_fin c
    (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c)
  hι_cl c :=
    letI := hU_fin c
    (B_true c).puncturedClosedMor_comp hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c)
  ι_gen c :=
    (B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫) (hbdry_η_of_trueCover OC c)
  hι_gen c :=
    (B_true c).puncturedGenericMor_comp (levelCoverTrueAbelianOpen U 𝔫) (hbdry_η_of_trueCover OC c)
  triv_cl := triv_cl
  triv_gen := triv_gen

/-- Builds `OptionCCuspTrivData` from `S7OptionCBridgeData`. -/
def toOptionCCuspTrivData
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c : CuspPUnramFin p 𝔫) :
    OptionCCuspTrivData hg U 𝔫 H_lin OC c :=
  letI : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  { o := cuspCompOrbIdx OC c
    q := cuspCompQ OC c
    j := OPT.j c
    instIntUnr := OPT.instIntUnr c
    instFinIdx := hU_fin c
    hL_pos := OPT.hL_pos c
    ϖ := @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    hϖ := @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    ι_sub := letI := hU_fin c; ι_sub_of_ι_cl hg OC c (hL_ne c) (B_true c) (OPT.hbdry_c c)
    hι_over := letI := hU_fin c; ι_sub_hι_over_of_ι_cl hg OC c (hL_ne c) (B_true c) (OPT.hbdry_c c)
    ctx := OPT.ctx c
    compat := OPT.compat c
    compat_unr := OPT.compat_unr c
    Ych := OPT.Ych c
    i₃ := OPT.i₃ c
    hunit₃ := OPT.hunit₃ c }

/-- Normalized closed-point Hodge trivialisation from `S7OptionCBridgeData`, using the explicit
`OPT.eω_fac c` (minor normalization via `formalTateHodgeTriv_of_optionC_with_iso_spec`). -/
def trivClOfFormalGlue [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c : CuspPUnramFin p 𝔫) :
    let _ := hU_fin c
    (InvertibleSheaf.pullback
      ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
        (OPT.hbdry_c c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _ :=
  letI := hU_fin c
  let D := formalTateHodgeTriv_of_optionC_with_iso U 𝔫 pkgHT OC c
    (toOptionCCuspTrivData OPT c) (OPT.eω_fac c)
  have hι_eq : D.ι =
      (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (OPT.hbdry_c c) :=
    ι_sub_comp_eq_ι_cl hg OC c (hL_ne c) (B_true c) (OPT.hbdry_c c)
  eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj
      (hodgeOfPkg pkgHT).ω) hι_eq.symm) ≪≫ D.triv

/-- Builds `TrueFormalTateTrivInput` from `S7OptionCBridgeData` with `trivHodge c` matching
`trivClOfFormalGlue OPT c` definitionally. -/
def toTrueFormalTateTrivInput
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true) :
    TrueFormalTateTrivInput U 𝔫 pkgHT OC :=
  letI : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin OPT.hbdry_c (trivClOfFormalGlue OPT)

/-- Assembles `S7TateCoreCtx` from `B_true`, `OPT`, and `triv_gen`. -/
def toS7TateCoreCtx [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (triv_gen : ∀ c : CuspPUnramFin p 𝔫,
      (InvertibleSheaf.pullback
        ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫)
          (hbdry_η_of_trueCover OC c))).obj
        (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _) :
    S7TateCoreCtx hg U 𝔫 H_lin pkgHT OC (hodgeOfPkg pkgHT) :=
  toS7TateCoreCtxOfTrivCl hL_ne hU_fin OPT.hbdry_c (trivClOfFormalGlue OPT) triv_gen

def toTrueCoverFormalHodgeTrivInputOfCtx
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) pkgHT.Q.toPow.toQuot}
    (hz_cl : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).c ∉ H.U')
    (hz_gen : ∀ c : CuspPUnramFin p 𝔫,
      (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉ H.U')
    (C : S7TateCoreCtx hg U 𝔫 H_lin pkgHT OC H)
    (he_cl_lift : ∀ c : CuspPUnramFin p 𝔫,
      (C.e_cl c).toRingHom = formalRingQ0LatAdicLiftHom (OC.chart c).ψ)
    (he_gen_O : ∀ (c : CuspPUnramFin p 𝔫) (o : (levelCoverTrue U 𝔫).E.O'),
      let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
      (C.e_gen c (globalToCompletedStalk (levelCoverTrue U 𝔫).Y' z
          ((levelCoverTrue U 𝔫).sY'.appTop
            ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o)))).1.1 =
        FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O'
          (FractionRing (levelCoverTrue U 𝔫).E.O') o))
    (he_gen_const : ∀ (c : CuspPUnramFin p 𝔫)
        (a : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
            ((OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))))))
          ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
            ((OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))))),
      let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
      have hz : (levelCoverTrue U 𝔫).sY' z = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')) := by
        change ((OC.chart c).section_ ≫ (levelCoverTrue U 𝔫).sY') _ = _
        rw [(OC.chart c).section_over]; rfl
      FormalQSeries.constCoeffHom (C.e_gen c a).1.1 =
        cuspGenericPointRingEquiv (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).sY' z hz
          (secCompletedEval (levelCoverTrue U 𝔫).sY' (OC.chart c).section_ (OC.chart c).section_over
            (Set.mem_range_self _) a))
    (S : S7TateStabData OC) (HC : S7TateCocycleProp C S) :
    TrueCoverFormalHodgeTrivInput U 𝔫 pkgHT.Q OC H where
  hg := hg
  hL_ne := C.hL_ne
  hU_fin := C.hU_fin
  hz_cl := hz_cl
  hz_gen := hz_gen
  e_cl := C.e_cl
  he_cl_lift := he_cl_lift
  e_gen := C.e_gen
  he_gen_O := he_gen_O
  he_gen_const := he_gen_const
  ι_cl := C.ι_cl
  hι_cl := C.hι_cl
  ι_gen := C.ι_gen
  hι_gen := C.hι_gen
  triv_cl := C.triv_cl
  triv_gen := C.triv_gen
  Lat := S.Lat
  hLat_le := S.hLat_le
  U_grp := S.U_grp
  hU_le := S.hU_le
  hU_grp := S.hU_grp
  hUL_small := S.hUL_small
  hUL_big := S.hUL_big
  hstab_ring_cl := HC.hstab_ring_cl
  hstab_ring_gen := HC.hstab_ring_gen
  hcocycle_stab_cl := HC.hcocycle_stab_cl
  hcocycle_stab_gen := HC.hcocycle_stab_gen
  hcocycle_dia_cl := HC.hcocycle_dia_cl
  hcocycle_dia_gen := HC.hcocycle_dia_gen
  hconst_cl_gen := HC.hconst_cl_gen
  u₀ r c := tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' c
  hu₀_dia r 𝔞 c := by
    have hrel : (cuspDiaSetoid p 𝔫).r (cuspDiaAct p 𝔞 c) c :=
      Quotient.exact (cuspDiaAct_mk p 𝔞 c)
    change tateBOnlyWeightU₀Quot OC.pkg (2 * r.1 + 1) _ ⟦cuspDiaAct p 𝔞 c⟧ =
      tateBOnlyWeightU₀Quot OC.pkg (2 * r.1 + 1) _ ⟦c⟧
    rw [Quotient.sound hrel]

section TrivClBuilders

variable [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  (hz_cl : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).c ∉ levelCoverTrueAbelianOpen U 𝔫)
  (hz_gen : ∀ c : CuspPUnramFin p 𝔫,
    (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉
      levelCoverTrueAbelianOpen U 𝔫)
  {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
  {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
  {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
  (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
    ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
  (triv_cl : ∀ c : CuspPUnramFin p 𝔫,
    let _ := hU_fin c
    (InvertibleSheaf.pullback
      ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_c c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
  {triv_gen : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback
      ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_η_of_trueCover OC c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _}

/-- Builds `TrueCoverFormalHodgeTrivInput` from `hbdry_c`, `triv_cl`, `S`, and `HC`. -/
def toTrueCoverFormalHodgeTrivInputOfTrivCl (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S) :
    TrueCoverFormalHodgeTrivInput U 𝔫 pkgHT.Q OC (hodgeOfPkg pkgHT) :=
  toTrueCoverFormalHodgeTrivInputOfCtx hz_cl hz_gen
    (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen)
    (fun c ↦ (B_true c).he_cl_lift)
    (fun c o ↦ he_gen_O_of_bundle (OC.chart c) (B_true c) o)
    (fun c a ↦ he_gen_const_of_bundle (OC.chart c) (B_true c) _ a)
    S HC

/-- Builds `S7TateConstTermEvalData` from `hbdry_c`, `triv_cl`, `S`, and `HC`. -/
def toS7TateConstTermEvalDataOfTrivCl (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (hpos : HPosProp F p 𝔫) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) (hodgeOfPkg pkgHT) hpos :=
  mkS7TateConstTermEvalData
    (toTrueCoverFormalHodgeTrivInputOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC) hpos

/-- Builds `TrueCuspStalkIdentOfTateEval` from `hbdry_c`, `triv_cl`, `S`, and `HC`. -/
theorem hIdent_of_trivCl (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (hpos : HPosProp F p 𝔫) (r : Fin pkgHT.m)
    (y : ↥(quotient (levelCoverTrue U 𝔫).σY'))
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData (hodgeOfPkg pkgHT)
      hpos (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC hpos) r y) :=
  ⟨mkTrueCuspStalkIdentOfTateEval
    (toTrueCoverFormalHodgeTrivInputOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC) hpos r y hy⟩

/-- Builds `TrueAnalyticTateBridgeInput` directly from `S7AnalyticGlueBridgeData` with decoupled
`stdM` / `stdQExpLinear` and constant-term `hraw_orb`. -/
def toTrueAnalyticTateBridgeInputOfTrivCl (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (AG : S7AnalyticGlueBridgeData hg U 𝔫 H_lin pkgHT OC
      (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC)
      (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl) evalDataGlob) :
    TrueAnalyticTateBridgeInput U 𝔫 pkgHT OC
      (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC) where
  TT := toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl
  evalDataGlob := evalDataGlob
  wTriv := AG.wTriv
  hwTriv := AG.hwTriv
  stdM := AG.stdM
  stdQExpLinear := AG.stdQExpLinear
  hconv_std hpos φO hφO q r s₀ c :=
    isConvergentQSeries_smul_twoPiIPow _ (AG.hconv_std_compat hpos φO hφO q r s₀ c)
  hraw_orb := AG.hraw_orb
  hbdry_orb := AG.hbdry_orb

end TrivClBuilders

section OptionCWrappers

variable [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  (hz_cl : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).c ∉ levelCoverTrueAbelianOpen U 𝔫)
  (hz_gen : ∀ c : CuspPUnramFin p 𝔫,
    (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉
      levelCoverTrueAbelianOpen U 𝔫)
  {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
  {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
  {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
  (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
  {triv_gen : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback
      ((B_true c).puncturedGenericMor (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_η_of_trueCover OC c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _}

/-- Builds `TrueCoverFormalHodgeTrivInput` from `OC`, `OPT`, `S`, and `HC`. -/
def toTrueCoverFormalHodgeTrivInput (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtx OPT triv_gen) S) :
    TrueCoverFormalHodgeTrivInput U 𝔫 pkgHT.Q OC (hodgeOfPkg pkgHT) :=
  toTrueCoverFormalHodgeTrivInputOfTrivCl hz_cl hz_gen OPT.hbdry_c (trivClOfFormalGlue OPT) S HC

/-- Builds `S7TateConstTermEvalData` from `OPT`, `S`, and `HC`. -/
def toS7TateConstTermEvalData (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtx OPT triv_gen) S) (hpos : HPosProp F p 𝔫) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) (hodgeOfPkg pkgHT) hpos :=
  toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen OPT.hbdry_c (trivClOfFormalGlue OPT) S HC hpos

/-- Builds `TrueCuspStalkIdentOfTateEval` from `OPT`, `S`, and `HC`. -/
theorem hIdent_of_formalGlue (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtx OPT triv_gen) S)
    (hpos : HPosProp F p 𝔫) (r : Fin pkgHT.m)
    (y : ↥(quotient (levelCoverTrue U 𝔫).σY'))
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData (hodgeOfPkg pkgHT)
      hpos (toS7TateConstTermEvalData hz_cl hz_gen OPT S HC hpos) r y) :=
  hIdent_of_trivCl hz_cl hz_gen OPT.hbdry_c (trivClOfFormalGlue OPT) S HC hpos r y hy

/-- Builds `TrueAnalyticTateBridgeInput` from `OPT`, `S`, `HC`, and `AG`. -/
def toTrueAnalyticTateBridgeInput (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtx OPT triv_gen) S)
    (evalDataGlob : HPosProp F p 𝔫 →
      GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (AG : S7AnalyticGlueBridgeData hg U 𝔫 H_lin pkgHT OC
      (toS7TateConstTermEvalData hz_cl hz_gen OPT S HC) (toTrueFormalTateTrivInput OPT) evalDataGlob) :
    TrueAnalyticTateBridgeInput U 𝔫 pkgHT OC (toS7TateConstTermEvalData hz_cl hz_gen OPT S HC) :=
  toTrueAnalyticTateBridgeInputOfTrivCl hz_cl hz_gen OPT.hbdry_c (trivClOfFormalGlue OPT) S HC
    evalDataGlob AG

end OptionCWrappers

end AssemblyBuilders

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
