module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.BdryOrbCoreTrivCl
import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.GenericStalkCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryOrbFactorEval
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentBuilder

/-!
# Signed Boundary Evaluation and `hbdry_orb` for Cusp-Orbit Trivializations

Constructs signed and unsigned Tate constant-term evaluation inputs parameterized on `(hbdry_c, triv_cl)`:
- `toTrueCoverFormalHodgeTrivInputSignedOfTrivCl` (multiplying `u₀ r c` by `repOutBorelSign OC.pkg O' ⟦c⟧`),
- `toS7TateConstTermEvalDataSignedOfTrivCl` and `hIdent_signed_of_trivCl`,
- `hbdry_orb_of_signedEval_of_trivCl` (unconditional `hbdry_orb` for the signed evaluation data),
- `hbdry_orb_of_sign_of_trivCl` (`hbdry_orb` assuming `repOutBorelSign = 1`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing MonoidalCategory NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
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
open Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section BdryOrbTrivClWire

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
  {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
  {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
  (hz_cl : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).c ∉ levelCoverTrueAbelianOpen U 𝔫)
  (hz_gen : ∀ c : CuspPUnramFin p 𝔫,
    (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉
      levelCoverTrueAbelianOpen U 𝔫)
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

/-- Core orbit-representative evaluation at `(Quotient.out q_orb).1.out` for `mkS7TateConstTermEvalData`
with an arbitrary `G_dia`-invariant unit family `u₀` installed on `toTrueCoverFormalHodgeTrivInputOfTrivCl`. -/
theorem hbdry_orb_at_out_of_u₀_of_trivCl
    (D_in : TrueCoverFormalHodgeTrivInput U 𝔫 pkgHT.Q OC (hodgeOfPkg pkgHT))
    (hι_eq : ∀ c : CuspPUnramFin p 𝔫,
      ((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).ι =
        D_in.ι_cl c)
    (htriv_eq : ∀ c : CuspPUnramFin p 𝔫,
      D_in.triv_cl c =
        eqToIso (congrArg (fun f : (formalPuncturedSpec (OC.chart c).T
            (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
              (hodgeOfPkg pkgHT).U'.toScheme ↦
          (InvertibleSheaf.pullback f).obj (hodgeOfPkg pkgHT).ω) (hι_eq c).symm) ≪≫
          ((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).triv)
    (u₀ : Fin pkgHT.m → CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hu₀ : ∀ r 𝔞 c, u₀ r (cuspDiaAct p 𝔞 c) = u₀ r c)
    (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm).ℰ_O r, ⊤)) :
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm
    let E := fun hp ↦ (mkTrueTateQExpInput D_in hp).toRawEvalData.unitScale u₀ hu₀
    (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E) hpos
        (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC H E (wTriv_of_trivCl hbdry_c triv_cl)
          (hwTriv_of_trivCl hbdry_c triv_cl)) q r s).1 (Quotient.out q_orb).1.out =
      (u₀ r (Quotient.out q_orb) : (levelCoverTrue U 𝔫).E.O') *
        (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).tateConstTermLiftLinear
          q r (Quotient.out q_orb) s := by
  intro H E
  let TT := toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl
  let c₀ : CuspPUnramFin p 𝔫 := Quotient.out q_orb
  let ch := chosenBasicOpenTriv OC c₀
  let V' : (quotient (levelCoverTrue U 𝔫).σY').Opens :=
    (quotient (levelCoverTrue U 𝔫).σY').basicOpen ch.1
  let eV' := ch.2.2.some
  have hsecV' : Set.range (OC.toMultiCuspTateModel.sec c₀).base ⊆
      (V' : Set (quotient (levelCoverTrue U 𝔫).σY')) := fun _ ⟨z, hz⟩ ↦ hz ▸
    ((IsLocalRing.specializes_closedPoint z).map
      (OC.toMultiCuspTateModel.sec c₀).continuous).mem_open V'.isOpen ch.2.1
  have hpreV' : (⊤ : (Spec (.of (levelCoverTrue U 𝔫).E.O')).Opens) ≤
      OC.toMultiCuspTateModel.sec c₀ ⁻¹ᵁ V' := fun z _ ↦ hsecV' ⟨z, rfl⟩
  have hcW' : (OC.chart c₀).c ∈
      projection (levelCoverTrue U 𝔫).σY' pkgHT.Q.toPow.toQuot.hσ ⁻¹ᵁ V' := by
    change projection (levelCoverTrue U 𝔫).σY' pkgHT.Q.toPow.toQuot.hσ (OC.chart c₀).c ∈ V'
    rw [← (OC.chart c₀).section_closedPoint]; exact ch.2.1
  let _ : (OC.chart c₀).U.FiniteIndex := hU_fin c₀
  let _ : IsDomain (OC.chart c₀).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c₀).T := TT.instNoethT c₀
  let _ : IsIntegrallyClosed (OC.chart c₀).T := TT.instICT c₀
  have h1 := bdryEvalO_htrivO₀_of_boundaryData_out OC H E (wTriv_of_trivCl hbdry_c triv_cl)
    (hwTriv_of_trivCl hbdry_c triv_cl) hpos q r s c₀
  have h2 := bdryEvalO_ofTateEval_mk P OC.toS7OrbitCuspChartData.toMultiCuspTateModel.sec
    OC.toS7OrbitCuspChartData.toMultiCuspTateModel.hsec_over OC.toS7OrbitCuspChartData.hsec_dia H E
    (htriv_bdry_any
      (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary
      pkgHT.Q.toPow.toQuot.ℒ_even) hpos c₀ V' hsecV' hpreV' eV' q r s
  have h3 := factorHom_unitScale_qExp_eval_basicOpen OC H D_in u₀ hu₀ hpos r c₀ ch.1 ch.2.1
    hpreV' hcW' (localTrivSection V' pkgHT.Q.toPow.toQuot.ℒ_even (H.ℰ_O r) eV' q s)
  have h4 := tateConstTerm_eq_local_trivCl TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ (OC.chart c₀)
    (D_in.hU_fin c₀) D_in.hg (D_in.hL_ne c₀) (TT.trivHodge c₀) (TT.hcodim c₀)
    (D_in.e_cl c₀) (D_in.ι_cl c₀) (D_in.hι_cl c₀)
    (hι_eq c₀) (D_in.triv_cl c₀) (htriv_eq c₀)
    ((quotient (levelCoverTrue U 𝔫).σY').basicOpen ch.1) hcW'
    (range_trivHodge_proj_subset_of_trivCl hbdry_c triv_cl c₀ ch.2.1) eV' q r s
  have hw_eq : wTriv_of_trivCl hbdry_c triv_cl c₀ = wTrivOrb_of_trivCl hbdry_c triv_cl q_orb :=
    congrArg (wTrivOrb_of_trivCl hbdry_c triv_cl) (Quotient.out_eq q_orb)
  have hD : mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E =
      ⟨OC.toS7OrbitCuspChartData.toMultiCuspTateModel.sec,
        OC.toS7OrbitCuspChartData.toMultiCuspTateModel.hsec_over,
        OC.toS7OrbitCuspChartData.hsec_dia, H,
        S7TateConstTermEvalData.toS7CuspMapOInput P E⟩ := rfl
  have hbr := bdryEvalO_eq_of_eq_trivCl hD hpos
    (htriv_bdry_any (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary
      pkgHT.Q.toPow.toQuot.ℒ_even)
    (htriv_bdry_any (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary
      pkgHT.Q.toPow.toQuot.ℒ_even)
    HEq.rfl q r r HEq.rfl s s HEq.rfl c₀
  have h1b := h1.trans
    (congrArg ((wTriv_of_trivCl hbdry_c triv_cl c₀ : (levelCoverTrue U 𝔫).E.O') ^ q * ·) hbr)
  have h23 := h2.trans (congrArg (_ ^ q * ·) h3)
  have h4' := tateConstTermLiftLinear_apply_trivCl TT q r c₀ s
  rw [h4] at h4'
  have hmid := (congrArg₂
    (fun (w : (levelCoverTrue U 𝔫).E.O'ˣ) (y : (levelCoverTrue U 𝔫).E.O') ↦
      (w : (levelCoverTrue U 𝔫).E.O') ^ q * y) hw_eq h23).trans
    ((unit_cancel_mul_trivCl _ _ q (u₀ r c₀ : (levelCoverTrue U 𝔫).E.O') _).trans
      (congrArg ((u₀ r c₀ : (levelCoverTrue U 𝔫).E.O') * ·) h4'.symm))
  have hall := h1b.trans hmid
  dsimp only [c₀, TT] at hall
  exact hall

omit [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y'] in
def formalHodgeTrivOfCtxWithU₀
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) pkgHT.Q.toPow.toQuot}
    (hz_cl' : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).c ∉ H.U')
    (hz_gen' : ∀ c : CuspPUnramFin p 𝔫,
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
    (S : S7TateStabData OC) (HC : S7TateCocycleProp C S)
    (u₀ : Fin H.m → CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hu₀ : ∀ r 𝔞 c, u₀ r (cuspDiaAct p 𝔞 c) = u₀ r c) :
    TrueCoverFormalHodgeTrivInput U 𝔫 pkgHT.Q OC H :=
  ⟨hg, C.hL_ne, C.hU_fin, hz_cl', hz_gen', C.e_cl, he_cl_lift, C.e_gen, he_gen_O, he_gen_const,
    C.ι_cl, C.hι_cl, C.ι_gen, C.hι_gen, C.triv_cl, C.triv_gen,
    S.Lat, S.hLat_le, S.U_grp, S.hU_le, S.hU_grp, S.hUL_small, S.hUL_big,
    HC.hstab_ring_cl, HC.hstab_ring_gen, HC.hcocycle_stab_cl, HC.hcocycle_stab_gen,
    HC.hcocycle_dia_cl, HC.hcocycle_dia_gen, HC.hconst_cl_gen, u₀, hu₀⟩

/-- Sign-adjusted `TrueCoverFormalHodgeTrivInput` multiplying `tateBOnlyBaseU₀` by the
`G_dia`-invariant Borel sign `repOutBorelSign OC.pkg O' ⟦c⟧ ∈ {±1}`. -/
def toTrueCoverFormalHodgeTrivInputSignedOfTrivCl
    (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S) :
    TrueCoverFormalHodgeTrivInput U 𝔫 pkgHT.Q OC (hodgeOfPkg pkgHT) :=
  formalHodgeTrivOfCtxWithU₀ hz_cl hz_gen
    (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen)
    (fun c ↦ (B_true c).he_cl_lift)
    (fun c o ↦ he_gen_O_of_bundle (OC.chart c) (B_true c) o)
    (fun c a ↦ he_gen_const_of_bundle (OC.chart c) (B_true c) _ a)
    S HC
    (fun r c ↦ repOutBorelSign OC.pkg (levelCoverTrue U 𝔫).E.O' ⟦c⟧ *
      tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' c)
    (fun r 𝔞 c ↦ by
      rw [cuspDiaAct_mk p 𝔞 c]
      exact congrArg (_ * ·)
        ((toTrueCoverFormalHodgeTrivInputOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC).hu₀_dia r 𝔞 c))

/-- Sign-adjusted `S7TateConstTermEvalData` built from
`toTrueCoverFormalHodgeTrivInputSignedOfTrivCl`. -/
def toS7TateConstTermEvalDataSignedOfTrivCl
    (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (hpos : HPosProp F p 𝔫) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
      (hodgeOfPkg pkgHT) hpos :=
  mkS7TateConstTermEvalData
    (toTrueCoverFormalHodgeTrivInputSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC) hpos

/-- Unconditional `TrueCuspStalkIdentOfTateEval` for `toS7TateConstTermEvalDataSignedOfTrivCl`. -/
theorem hIdent_signed_of_trivCl
    (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (hpos : HPosProp F p 𝔫) (r : Fin pkgHT.m)
    (y : ↥(quotient (levelCoverTrue U 𝔫).σY'))
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData (hodgeOfPkg pkgHT)
      hpos (toS7TateConstTermEvalDataSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC hpos) r y) :=
  ⟨mkTrueCuspStalkIdentOfTateEval
    (toTrueCoverFormalHodgeTrivInputSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC)
    hpos r y hy⟩

/-- Unconditional `S7AnalyticGlueBridgeData.hbdry_orb` for
`toS7TateConstTermEvalDataSignedOfTrivCl`. -/
theorem hbdry_orb_of_signedEval_of_trivCl
    (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm).ℰ_O r, ⊤)) :
    (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm)
        (toS7TateConstTermEvalDataSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC))
        hpos
        (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC
          (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
            pkgHT.m pkgHT.hm)
          (toS7TateConstTermEvalDataSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC)
          (wTriv_of_trivCl hbdry_c triv_cl) (hwTriv_of_trivCl hbdry_c triv_cl)) q r s).1
        (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (Quotient.out q_orb) :
        (levelCoverTrue U 𝔫).E.O') *
        (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).tateConstTermLiftLinear
          q r (Quotient.out q_orb) s := by
  have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
  rw [C_pkSpace_eval_cuspRepToGL OC.pkg hk q_orb]
  let D_in := toTrueCoverFormalHodgeTrivInputSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC
  have h := hbdry_orb_at_out_of_u₀_of_trivCl hbdry_c triv_cl D_in
    (trivHodge_ι_eq_puncturedClosedMor_of_trivCl hbdry_c triv_cl)
    (fun _ ↦ iso_eq_eqToIso_trans_trivCl _ _)
    D_in.u₀ D_in.hu₀_dia hpos q r q_orb s
  dsimp only at h
  have hE : toS7TateConstTermEvalDataSignedOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC = fun hp ↦
      (mkTrueTateQExpInput D_in hp).toRawEvalData.unitScale D_in.u₀ D_in.hu₀_dia := rfl
  rw [hE]
  refine (congrArg ((repOutBorelSign OC.pkg (levelCoverTrue U 𝔫).E.O' q_orb :
      (levelCoverTrue U 𝔫).E.O') * ·) h).trans ?_
  change (repOutBorelSign OC.pkg (levelCoverTrue U 𝔫).E.O' q_orb : (levelCoverTrue U 𝔫).E.O') *
      (((repOutBorelSign OC.pkg (levelCoverTrue U 𝔫).E.O' ⟦Quotient.out q_orb⟧ *
        tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (Quotient.out q_orb) :
        (levelCoverTrue U 𝔫).E.O'ˣ) : (levelCoverTrue U 𝔫).E.O') * _) = _
  rw [Quotient.out_eq q_orb, Units.val_mul, mul_assoc, ← mul_assoc,
    repOutBorelSign_mul_self OC.pkg _ q_orb, one_mul]

/-- `S7AnalyticGlueBridgeData.hbdry_orb` for the unsigned `toS7TateConstTermEvalDataOfTrivCl`,
assuming `∀ q_orb, (repOutBorelSign OC.pkg O' q_orb : O') = 1`. -/
theorem hbdry_orb_of_sign_of_trivCl
    (S : S7TateStabData OC)
    (HC : S7TateCocycleProp (toS7TateCoreCtxOfTrivCl hL_ne hU_fin hbdry_c triv_cl triv_gen) S)
    (hsign : ∀ q_orb : Quotient (cuspDiaSetoid p 𝔫),
      (repOutBorelSign OC.pkg (levelCoverTrue U 𝔫).E.O' q_orb : (levelCoverTrue U 𝔫).E.O') = 1)
    (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin pkgHT.m)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫))
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
        pkgHT.m pkgHT.hm).ℰ_O r, ⊤)) :
    (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
        (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
          pkgHT.m pkgHT.hm)
        (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC))
        hpos
        (htrivO₀_of_boundaryData U 𝔫 pkgHT.Q OC
          (mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
            pkgHT.m pkgHT.hm)
          (toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC)
          (wTriv_of_trivCl hbdry_c triv_cl) (hwTriv_of_trivCl hbdry_c triv_cl)) q r s).1
        (cuspRepToGL OC.pkg.P' (OC.pkg.rep q_orb)) =
      (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (Quotient.out q_orb) :
        (levelCoverTrue U 𝔫).E.O') *
        (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).tateConstTermLiftLinear
          q r (Quotient.out q_orb) s := by
  have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
  rw [C_pkSpace_eval_cuspRepToGL OC.pkg hk q_orb, hsign q_orb, one_mul]
  let D_in := toTrueCoverFormalHodgeTrivInputOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC
  have h := hbdry_orb_at_out_of_u₀_of_trivCl hbdry_c triv_cl D_in
    (trivHodge_ι_eq_puncturedClosedMor_of_trivCl hbdry_c triv_cl)
    (fun _ ↦ iso_eq_eqToIso_trans_trivCl _ _)
    D_in.u₀ D_in.hu₀_dia hpos q r q_orb s
  dsimp only at h
  have hE : toS7TateConstTermEvalDataOfTrivCl hz_cl hz_gen hbdry_c triv_cl S HC = fun hp ↦
      (mkTrueTateQExpInput D_in hp).toRawEvalData.unitScale D_in.u₀ D_in.hu₀_dia := rfl
  rw [hE]
  exact h

end BdryOrbTrivClWire

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
