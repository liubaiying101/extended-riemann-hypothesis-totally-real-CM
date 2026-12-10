module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ComplexEmbedding
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.NormalizedTateTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.PerCuspPayload

/-!
# Assembly of `S7OptionCBridgeData` and `NormalizedOptionCTateTriv`

1. `mkS7OptionCBridgeData_of_spec_with_emb` and `mkS7OptionCBridgeData_of_spec`: constructs
   `S7OptionCBridgeData` for `mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I` from
   `hsqf : PrimeToPSquarefreeProp F p 𝔫`, `hLin : HLinOrbCompat`, `spec : OrbitChartQExpSpec`,
   `hbdry_c`, and `hU_minor : OptionCMinorUnitInvSpec hsqf I spec`.
2. `mkOptionCCuspTrivData_of_bridge` and `mkNormalizedTateTriv_of_bridge`: feeds `S7OptionCBridgeData`
   and explicit per-cusp factor Hodge isomorphisms `e_fac` into `mkNormalizedTrueFormalTateTrivInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section Assembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Assembles `S7OptionCBridgeData` with a specified complex embedding `φO : U.S.OUnr →+* ℂ`. -/
def mkS7OptionCBridgeData_of_spec_with_emb (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    {pkg : PrimeToPCuspPackage F p 𝔫} (I : S7OrbitChartInstData U 𝔫 pkg)
    (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb)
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
    (hU_minor : OptionCMinorUnitInvSpec hsqf I spec)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    S7OptionCBridgeData hg U 𝔫 H_lin pkgHT
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I) hL_ne hU_fin B_true :=
  let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I
  let pay (c : CuspPUnramFin p 𝔫) :=
    let _ := hU_fin c
    mkPerCuspOptionCPayload hg H_lin hLin OC c (chooseEvenFactor hsqf I spec c)
      (hL_ne c) (B_true c) (hbdry_c c) (spec.hL ⟦c⟧) (hL_pos_of_spec pkgHT.Q I spec c)
      (spec.hg_q_gl2 ⟦c⟧) (spec.td_q ⟦c⟧) (spec.hM ⟦c⟧) (spec.hφ ⟦c⟧)
      (chooseEvenFactor_isEven hsqf I spec c)
      (chooseEvenFactor_closedPoint_mem_inl0 hg hsqf I spec c)
      (hU_minor c) φO hφO
  { hbdry_c := hbdry_c
    j := chooseEvenFactor hsqf I spec
    instIntUnr := fun _ ↦ instIntUnr_of_setup U _
    hL_pos := hL_pos_of_spec pkgHT.Q I spec
    ctx := fun c ↦
      let _ := hU_fin c
      mkRMThetaChartCtx_of_OC hg H_lin OC c (chooseEvenFactor hsqf I spec c)
        (hL_ne c) (B_true c) (hbdry_c c)
        (chooseEvenFactor_closedPoint_mem_inl0 hg hsqf I spec c)
    compat := fun c ↦ (pay c).compat
    compat_unr := fun c ↦ (pay c).compat_unr
    Ych := fun c ↦ (pay c).Ych
    i₃ := fun c ↦ (pay c).i₃
    hunit₃ := fun c ↦ (pay c).hunit₃ }

/-- Assembles `S7OptionCBridgeData` choosing `φO` via `exists_complex_embedding_extending_ιO`. -/
def mkS7OptionCBridgeData_of_spec (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    {pkg : PrimeToPCuspPackage F p 𝔫} (I : S7OrbitChartInstData U 𝔫 pkg)
    (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb)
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
    (hU_minor : OptionCMinorUnitInvSpec hsqf I spec) :
    S7OptionCBridgeData hg U 𝔫 H_lin pkgHT
      (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I) hL_ne hU_fin B_true :=
  let hφ := exists_complex_embedding_extending_ιO U
  mkS7OptionCBridgeData_of_spec_with_emb hg U 𝔫 hsqf H_lin hLin pkgHT I spec
    hL_ne hU_fin B_true hbdry_c hU_minor hφ.choose hφ.choose_spec

/-- Converts any `S7OptionCBridgeData` into per-cusp `OptionCCuspTrivData`. -/
def mkOptionCCuspTrivData_of_bridge {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (br : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c : CuspPUnramFin p 𝔫) :
    OptionCCuspTrivData hg U 𝔫 H_lin OC c :=
  letI : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  let _ := hU_fin c
  { o := cuspCompOrbIdx OC c
    q := cuspCompQ OC c
    j := br.j c
    instIntUnr := br.instIntUnr c
    instFinIdx := hU_fin c
    hL_pos := br.hL_pos c
    ϖ := @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    hϖ := @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    ι_sub := ι_sub_of_ι_cl hg OC c (hL_ne c) (B_true c) (br.hbdry_c c)
    hι_over := ι_sub_hι_over_of_ι_cl hg OC c (hL_ne c) (B_true c) (br.hbdry_c c)
    ctx := br.ctx c
    compat := br.compat c
    compat_unr := br.compat_unr c
    Ych := br.Ych c
    i₃ := br.i₃ c
    hunit₃ := br.hunit₃ c }

/-- Builds `NormalizedOptionCTateTriv` directly from `S7OptionCBridgeData` and explicit per-cusp
factor Hodge isomorphisms `e_fac`. -/
def mkNormalizedTateTriv_of_bridge {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
    {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
    {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}
    (br : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (e_fac : ∀ c : CuspPUnramFin p 𝔫,
      ((InvertibleSheaf.pullback
          (factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) (br.j c))).obj
        (rmHodgeLine (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) (br.j c).2)))).obj ≅
      ((InvertibleSheaf.pullback
          (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι).obj
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)).obj) :
    NormalizedOptionCTateTriv U 𝔫 pkgHT OC (mkOptionCCuspTrivData_of_bridge br) e_fac :=
  mkNormalizedTrueFormalTateTrivInput U 𝔫 pkgHT OC (mkOptionCCuspTrivData_of_bridge br) e_fac

end Assembly

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
