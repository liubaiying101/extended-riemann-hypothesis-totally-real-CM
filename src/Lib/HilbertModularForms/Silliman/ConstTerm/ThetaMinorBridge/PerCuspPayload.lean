module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.AtImInftyEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ChartOrbQExpY
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.GeneralCuspMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorTubeQSeries
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Mathlib.Tactic.HaveI

/-!
# Single-Cusp Minor-Comparison Payload Builder

Constructs `PerCuspOptionCPayload` (`compat`, `compat_unr`, `Ych`, `i₃`, `hunit₃`) at a single cusp
`c : CuspPUnramFin p 𝔫` with `ctx.m₀ = 0`, `compat.φ_unr = φO`, and `compat.u_norm = 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter IsLocalRing Limits MonoidalCategory NumberField
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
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
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section PerCusp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma puncturedFun_mkPuncturedQExpHom_of_eq {T : Type} [CommRing T] [IsNoetherianRing T]
    [IsDomain T] [IsIntegrallyClosed T] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    {Z : Scheme.{0}} {f₁ f₂ : (formalPuncturedSpec T I).toScheme ⟶ Z} (hf : f₂ = f₁)
    (W : Z.Opens) (l₁ : ⊤ ≤ f₁ ⁻¹ᵁ W) (l₂ : ⊤ ≤ f₂ ⁻¹ᵁ W) (a : Γ(Z, W)) :
    f₁.appLE W ⊤ l₁ a = puncturedFun T I (mkPuncturedQExpHom I hcodim f₂ W l₂ a) := by
  cases hf; exact puncturedFun_mkPuncturedQExpHom I hcodim f₁ W l₁ a

attribute [local irreducible] mkPuncturedQExpHom in
lemma hq_eval_unr_of_hq_eval_Y_eq (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (m₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (B : BirationalFiniteToAbelianData U c)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) (γ_cusp : GL (Fin 2) F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (hN : IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr))
    (hD : IsDomain (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr))
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr))
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
      (FormalRingQ0Lat.augIdeal U.S.OUnr), 2 ≤ Order.coheight x) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let W_Y : (U.G.Y c).Opens := rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ⁻¹ᵁ
      (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl m₀)
    let U_Y : (U.G.Y c).Opens := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
    let p_ab := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
    ∀ (ι_unr : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
        (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme ⟶ unramifiedCurve U c)
      (ι_Y : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
        (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme ⟶ U_Y.toScheme)
      (_hι_open : ι_unr ≫ unramifiedToOpen U c = ι_Y)
      (_hι_base : ι_unr ≫ unramifiedToBase U c =
        (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
          (FormalRingQ0Lat.augIdeal U.S.OUnr)).ι ≫
          Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom U.S.OUnr)))
      (hle_Y : ⊤ ≤ (ι_Y ≫ U_Y.ι) ⁻¹ᵁ W_Y)
      (hle_u : ⊤ ≤ ι_unr ⁻¹ᵁ (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀))
      (q_Y : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_Y.toScheme))
      (_hq_ab : ∀ τ, q_Y τ ≫ p_ab = (U.G.X c).ηU (γ_cusp • τ))
      (_hq_eval_Y : ∀ f : Γ(U.G.Y c, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        LandsIn (q_Y τ ≫ U_Y.ι) W_Y ∧ QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO
          (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal U.S.OUnr) hcodim (ι_Y ≫ U_Y.ι) W_Y hle_Y f).1.1) τ
          (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)))
      (a : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀)),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∀ (hτ_bir : B.H_bir (fun w ↦ ((γ_cusp • τ) w : ℂ)) ≠ 0),
          ∃ _hτ : LandsIn ((U.G.X c).ηU (γ_cusp • τ)) (rmThetaOpen (U.G.X c) m₀),
            QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO
              (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal U.S.OUnr) hcodim ι_unr _ hle_u a).1.1) τ
              (ofSection a (.of ℂ) (liftComplexPtBir U c B φO hφO (γ_cusp • τ) hτ_bir)) := by
  intro _ _ _ ι_unr ι_Y hι_open hι_base hle_Y hle_u q_Y hq_ab hq_eval_Y
  cases hι_open
  exact @hq_eval_unr_of_hq_eval_Y F _ _ _ P p m_aux _ _ hpm hg U c m₀ B φO hφO γ_cusp
    L M_hi hL_hi U_grp hU hUL hN hD hIC hcodim ι_unr hι_base hle_Y hle_u q_Y hq_ab hq_eval_Y

/-- Per-cusp unit-invariance hypothesis on the shifted general-cusp theta minors along the even
factor `chooseEvenFactor hsqf I spec c`. -/
def OptionCMinorUnitInvSpec {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg) (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb) : Prop :=
  ∀ c : CuspPUnramFin p 𝔫,
    let o := orbIdx pkg ⟦c⟧
    let c₀ := orbitBaseClass 𝔫 o
    let h_c := yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o (compQ pkg ⟦c⟧)
    let j_c := chooseEvenFactor hsqf I spec c
    let k_ev := (j_c.1 * h_c, j_c.2)
    MinorUnitInvProp U.G (orbitClass 𝔫 c₀ j_c.2)
      (E12 ((spec.cp_q ⟦c⟧).m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * spec.g_q ⟦c⟧))
      (I.chartOrb ⟦c⟧).U (I.chartOrb ⟦c⟧).hU

/-- Bundled per-cusp Option-C payload `(compat, compat_unr, Ych, i₃, hunit₃)` for a fixed
`ctx : RMThetaChartCtx`. -/
structure PerCuspOptionCPayload (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (hL_pos : ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν)
    (ctx : RMThetaChartCtx (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2))
      (ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c ≫
        factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) j_c)) :
    Type 1 where
  compat : RMThetaQExpCompat (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2)) ctx
  compat_unr : RMThetaUnrQExpCompat U (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2)
    ctx compat
  Ych : AffineCuspChart (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2))
    ctx compat
  i₃ : Fin (Module.finrank ℚ F) →
    OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2)
  hunit₃ :
    let _ : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
    let ϖ : (levelCoverTrue U 𝔫).E.O' :=
      @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    let hϖ : Irreducible ϖ :=
      @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
    (⟨specialFiberPointOfDVR (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
        (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O' ϖ hϖ,
      specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme) ∈
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.basicOpen
        (puncturedFun (OC.chart c).T
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (compat.h_T i₃))

attribute [local irreducible] mkPuncturedQExpHom puncturedFun in
/-- Constructs `PerCuspOptionCPayload` at a single cusp `c` with `compat.φ_unr = φO` and
`compat.u_norm = 1`. -/
def mkPerCuspOptionCPayload (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (hL_eq : (OC.chart c).L = fullLat (OC.chart c).M_hi)
    (hL_pos : ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν)
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) cp)
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ (OC.chartOrb ⟦c⟧).M_hi)
    (hφ : @ChartOrbQExpCompatProp F _ _ _ P p m_aux _ _ hpm U 𝔫 (cuspCompOrbIdx OC c)
      U.S.isAdicComplete_oUnr (OC.chartOrb ⟦c⟧) g cp td hM)
    (hev :
      let o := cuspCompOrbIdx OC c
      let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      IsEvenCuspMat P (orbitClass 𝔫 c₀ j_c.2) (orbitElem U.G 𝔫 c₀ (j_c.1 * h_c) j_c.2 * g))
    (hc_V₀ :
      let o := cuspCompOrbIdx OC c
      let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) ∈
        (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 c₀ j_c.2))).opens (Sum.inl 0))
    (hU_minor :
      let o := cuspCompOrbIdx OC c
      let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      let k_ev := (j_c.1 * h_c, j_c.2)
      MinorUnitInvProp U.G (orbitClass 𝔫 c₀ j_c.2)
        (E12 (cp.m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g))
        (OC.chart c).U (OC.chart c).hU)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    PerCuspOptionCPayload hg H_lin OC c j_c hL_ne B_c hbdry_c hL_pos
      (mkRMThetaChartCtx_of_OC hg H_lin OC c j_c hL_ne B_c hbdry_c hc_V₀) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : IsDiscreteValuationRing (levelCoverTrue U 𝔫).E.O' := (levelCoverTrue U 𝔫).E.isDVR
  let instN : IsNoetherianRing (OC.chart c).T :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne (levelCoverTrue U 𝔫).E.O'
  let instD : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let instIC : IsIntegrallyClosed (OC.chart c).T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let o := cuspCompOrbIdx OC c; let q_c := cuspCompQ OC c
  let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j_c.2
  let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
  let k_ev : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫 := (j_c.1 * h_c, j_c.2)
  let γ' : GL (Fin 2) F := E12 (cp.m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g)
  have hγ' : γ' ∈ GL2Plus F :=
    mul_mem (E12_mem_GL2Plus (cp.m_shift k_ev))
      (mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k_ev.1 k_ev.2) hg_gl2)
  let ctx := mkRMThetaChartCtx_of_OC hg H_lin OC c j_c hL_ne B_c hbdry_c hc_V₀
  let ι_sub := ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c
  let ι_f := ι_sub ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q_c j_c
  let W_Y : (U.G.Y c_j).Opens := rmMinCompactAugToNull (U.G.X c_j) (U.G.C_aug c_j) ⁻¹ᵁ
    (rmAugC0Bundle (U.G.C0_aug c_j)).opens (Sum.inl 0)
  let U_Y : (U.G.Y c_j).Opens := augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)
  let p_ab := finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j)
  let ι_Y := ι_Y_of_OC hg H_lin OC c j_c hL_ne B_c hbdry_c
  let ι_unr := ι_sub ≫ trueSubOpenToUnramified U 𝔫 H_lin o q_c j_c
  have hι_Y : ι_Y ≫ p_ab = ι_f := by
    dsimp only [ι_Y, ι_Y_of_OC, ι_f, factorToUnramifiedAbelian, ι_sub, p_ab, c_j, o, q_c, c₀]
    simp only [Category.assoc]
  have hι_unr_open : ι_unr ≫ unramifiedToOpen U c_j = ι_Y := by
    have hfst : trueSubOpenToUnramified U 𝔫 H_lin o q_c j_c ≫ unramifiedToOpen U c_j =
        levelCoverTrueSubOpenProj U 𝔫 o q_c ≫ H_lin.factorToAugOpen o q_c j_c :=
      pullback.lift_fst _ _ _
    dsimp only [ι_unr, ι_Y, ι_Y_of_OC, ι_sub]
    rw [Category.assoc, hfst]
  have hι_unr_base : ι_unr ≫ unramifiedToBase U c_j =
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O')) := by
    have hsnd : trueSubOpenToUnramified U 𝔫 H_lin o q_c j_c ≫ unramifiedToBase U c_j =
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
          (levelCoverTrue U 𝔫).sY' := pullback.lift_snd _ _ _
    dsimp only [ι_unr]
    rw [Category.assoc, hsnd, ← Category.assoc]
    exact ι_sub_hι_over_of_ι_cl hg OC c hL_ne B_c hbdry_c
  have hfac : ι_unr ≫ unramifiedToUab U c_j = ι_f := by
    change ι_unr ≫ (unramifiedToOpen U c_j ≫ p_ab) = ι_f
    rw [← Category.assoc, hι_unr_open, hι_Y]
  have hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x :=
    fun x hx ↦ two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne x (not_not.mp hx)
  have hle_f0 : (⊤ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_f ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0 := ctx.htop_Dθ
  have hle_f : ⊤ ≤ (ι_Y ≫ p_ab) ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0 := by rw [hι_Y]; exact hle_f0
  have hle_Y : (⊤ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      (ι_Y ≫ U_Y.ι) ⁻¹ᵁ W_Y := by
    rw [Scheme.Hom.comp_preimage, ← preimage_rmThetaOpen_eq_preimage_WY U.G c_j 0,
      ← Scheme.Hom.comp_preimage]
    exact hle_f
  have hι_WY : New.LandsIn (ι_Y ≫ U_Y.ι) W_Y := fun x _ ↦ hle_Y (Set.mem_univ x)
  have hle_u : (⊤ : (formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_unr ⁻¹ᵁ (unramifiedToUab U c_j ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0) := by
    rw [← Scheme.Hom.comp_preimage, hfac]; exact ctx.htop_Dθ
  have hW_Y : IsAffineOpen W_Y :=
    have : IsFinite (rmMinCompactAugToNull (U.G.X c_j) (U.G.C_aug c_j)) :=
      (isFinite_and_isProper_rmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j)).1
    (((isProjEmbedding_rmAugC0Bundle (U.G.C0_aug c_j)).exists_affine_chart (Sum.inl 0)).1).preimage _
  let q_Y (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ U_Y.toScheme :=
    yOrbAbelianComplexPt U.G 𝔫 c₀ (g • τ) ≫ orbToAug U.G 𝔫 o k_ev
  have hq_ab (τ : HilbertHalfSpace F) : q_Y τ ≫ p_ab = (U.G.X c_j).ηU (γ' • τ) := by
    rw [orbAugPt_comp_pab U.G 𝔫 o k_ev g τ,
      ← (e12Shift_fiber_invariance U.G 𝔫 c_j (cp.hm_shift k_ev)
        ((orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g) • τ)).1,
      ← gl2_mul_smul]
  have hq_ev_Y := hq_eval_Y_of_OC hg H_lin hLin OC c j_c hL_ne B_c hbdry_c hg_gl2 td hM hφ hev
    hc_V₀ φO hφO hcodim hle_Y
  let qExp_Y := mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
    (ι_Y ≫ U_Y.ι) W_Y hle_Y
  let qExp_ab := mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
    (ι_Y ≫ p_ab) (rmThetaOpen (U.G.X c_j) 0) hle_f
  let qExp_unr := mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
    ι_unr (unramifiedToUab U c_j ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0) hle_u
  have hq_ev_ab := hq_eval_of_hq_eval_Y hg U.G c_j 0 hcodim φO (fun τ ↦ γ' • τ)
    ι_Y hle_Y hle_f q_Y hq_ab hq_ev_Y
  let B_bir : BirationalFiniteToAbelianData U c_j :=
    (exists_birational_open_finiteToAbelian U c_j).some
  have hq_ev_unr := hq_eval_unr_of_hq_eval_Y_eq hg U c_j 0 B_bir φO hφO γ' instN instD instIC hcodim
    ι_unr ι_Y hι_unr_open hι_unr_base hle_Y hle_u q_Y hq_ab hq_ev_Y
  have hlands : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn ((U.G.X c_j).ηU (γ' • τ)) (rmThetaOpen (U.G.X c_j) 0) :=
    (hq_ev_ab 0).mono fun _ h ↦ h.elim fun hτ _ ↦ hτ
  let ϖ : (levelCoverTrue U 𝔫).E.O' :=
    @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
  let hϖ : Irreducible ϖ :=
    @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
  have hφ_inj : Function.Injective φO := oUnr_hom_injective U φO
  have hmin := @exists_general_cusp_minor_data F _ _ _ P p m_aux _ _ hpm hg U 𝔫 c₀ g hg_gl2 cp k_ev
    (instIntUnr_of_setup U _) (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL hM hL_eq
    (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O' _
    (levelCoverTrue U 𝔫).E.isDomain (levelCoverTrue U 𝔫).E.isDVR ϖ hϖ hL_pos
    φO hφ_inj φO hφO B_bir ι_f ctx rfl ι_unr hfac qExp_unr
    (fun a ↦ puncturedFun_mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
      hcodim ι_unr _ hle_u a)
    hq_ev_unr (U.G.Y c_j) W_Y U_Y hW_Y p_ab ι_Y hι_Y hι_WY qExp_Y
    (fun f ↦ puncturedFun_mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
      hcodim (ι_Y ≫ U_Y.ι) W_Y hle_Y f)
    q_Y hq_ab hq_ev_Y hlands hU_minor
  let C_min := hmin.choose; let h_T := hmin.choose_spec.choose
  let i₃ := hmin.choose_spec.choose_spec.choose
  have hunit₃ := hmin.choose_spec.choose_spec.choose_spec.1
  have hmin_ev := hmin.choose_spec.choose_spec.choose_spec.2
  let compat : RMThetaQExpCompat (U.G.X c_j) ctx :=
    { φ_unr := φO, hφ_unr_inj := hφ_inj, τ_cusp := fun τ ↦ γ' • τ, qExp := qExp_ab
      hq_pull := fun a ↦ @puncturedFun_mkPuncturedQExpHom_of_eq (OC.chart c).T _ instN instD instIC
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
        (U.G.X c_j).U_ab.toScheme ι_f (ι_Y ≫ p_ab) hι_Y
        (rmThetaOpen (U.G.X c_j) 0) hle_f0 hle_f a
      hq_eval := hq_ev_ab, h_T := h_T, u_norm := 1, C_minor := C_min
      h_minor_eval := fun m ↦ by
        filter_upwards [hlands, hmin_ev m] with τ hτ hQ
        refine ⟨hτ, 1, ?_, ?_⟩
        · change QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO 1) τ 1
          rw [map_one, ← map_one (FormalQSeries.constHom (M := (OC.chart c).M_hi))]
          exact isConvergentQSeries_constHom (M := (OC.chart c).M_hi) (1 : ℂ) τ
        · dsimp only
          have hgl := hodgeLinePowComplexEval_gluedLocalMinor (U.G.X c_j) ctx.m₀ m (γ' • τ) hτ
          dsimp only at hgl
          refine (congrArg (QSeriesEvalP3 _ τ) ?_).mp hQ
          rw [hgl, Units.val_one, mul_one, mul_assoc (C_min : ℂ)⁻¹,
            mul_left_comm _ (RMChartMinorCtx.rmCoordSign F : ℂ)]
          rfl }
  let compat_unr : RMThetaUnrQExpCompat U c_j ctx compat :=
    { B := B_bir
      φ_O := φO
      hφ_O := hφO
      γ_cusp := γ'
      hγ_cusp := hγ'
      hτ_cusp := fun _ ↦ rfl
      ι_unr := ι_unr
      hfac := hfac
      qExp_unr := qExp_unr
      hq_pull_unr := fun a ↦ puncturedFun_mkPuncturedQExpHom
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim ι_unr _ hle_u a
      hq_eval_unr := hq_ev_unr }
  let Ych : AffineCuspChart (U.G.X c_j) ctx compat :=
    { Y := U.G.Y c_j
      W_Y := W_Y
      U_Y := U_Y
      hW_Y := hW_Y
      p_ab := p_ab
      ι_Y := ι_Y
      hι_Y := hι_Y
      hι_WY := hι_WY
      qExp_Y := qExp_Y
      hq_pull_Y := fun f ↦ puncturedFun_mkPuncturedQExpHom
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim (ι_Y ≫ U_Y.ι) W_Y hle_Y f
      q_Y := q_Y
      hq_ab := hq_ab
      hq_eval_Y := fun f ↦ (hq_ev_Y f).mono fun _ ⟨hW, hQ⟩ ↦ ⟨hW, hQ⟩ }
  exact ⟨compat, compat_unr, Ych, i₃, hunit₃⟩

end PerCusp

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
