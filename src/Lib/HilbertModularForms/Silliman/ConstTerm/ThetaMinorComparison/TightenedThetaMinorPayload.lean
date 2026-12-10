module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.PerCuspPayload
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorAssembly
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactTightenedMinor
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherRelHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactTightenedMinorAux
import Mathlib.Tactic.Ring

/-!
# Single-Cusp Minor Payload Without `L = fullLat M_hi`

Builds `ExactPerCuspOptionCPayload` for an abstract `OC : TrueOrbitCuspChartInput U 𝔫 Q` from any
`ExactTightenedMinorData` provider (replacing `GeneralCuspMinor`'s `L = fullLat M_hi` and existential
`C_minor` with the exact single-Poisson constant `evenCuspDlogConst P c_j γ' s_sign` and
`OGlob`-rational minor series `h_glob`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter IsLocalRing NumberField TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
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
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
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

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ExactPayload

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Per-cusp Option-C payload retaining the exact single-Poisson sign `s_sign : ℤˣ` and
`OGlob`-rational minor series `h_glob` (so evaluation holds for every `φO'` extending `U.G.ιO`). -/
structure ExactPerCuspOptionCPayload (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (γ' : GL (Fin 2) F)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (hL_pos : ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν)
    (ctx : RMThetaChartCtx (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2))
      (ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c ≫
        factorToUnramifiedAbelian U 𝔫 H_lin (cuspCompOrbIdx OC c) (cuspCompQ OC c) j_c)) :
    Type 1 where
  pay : PerCuspOptionCPayload hg H_lin OC c j_c hL_ne B_c hbdry_c hL_pos ctx
  s_sign : ℤˣ
  h_glob : (Fin (Module.finrank ℚ F) →
      OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2)) →
    FormalQSeries F (OC.chart c).M_hi U.G.OGlob
  hh_glob : ∀ m, (pay.compat.h_T m).1.1 = TateCuspData.mapFormalQSeries U.S.toUnr (h_glob m)
  hh_eval : ∀ m, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2
    QSeriesEvalP3 (TateCuspData.mapFormalQSeries U.G.ιO (h_glob m)) τ
      ((evenCuspDlogConst P c_j γ' s_sign)⁻¹ * rmSlash1MinorFn U.G c_j γ' m τ)

lemma exists_minor_tube_qSeries_of_unr (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    (cp : OrbitCuspParams U.G 𝔫 c₀ g) (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U (orbitClass 𝔫 c₀ k.2))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (B : BirationalFiniteToAbelianData U (orbitClass 𝔫 c₀ k.2))
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
      (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme ⟶ (U.G.X (orbitClass 𝔫 c₀ k.2)).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X (orbitClass 𝔫 c₀ k.2)) ι_f) (hm₀ : ctx.m₀ = 0)
    (ι_unr : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
      (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme ⟶ unramifiedCurve U (orbitClass 𝔫 c₀ k.2))
    (hfac : ι_unr ≫ unramifiedToUab U (orbitClass 𝔫 c₀ k.2) = ι_f)
    (qExp_unr : Γ(unramifiedCurve U (orbitClass 𝔫 c₀ k.2),
        unramifiedToUab U (orbitClass 𝔫 c₀ k.2) ⁻¹ᵁ rmThetaOpen (U.G.X (orbitClass 𝔫 c₀ k.2)) ctx.m₀) →+*
      FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
    (hq_eval_unr : ∀ a, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      let c_k := orbitClass 𝔫 c₀ k.2
      let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)
      ∀ (hτ_bir : B.H_bir (fun w ↦ ((γ' • τ) w : ℂ)) ≠ 0),
        ∃ _hτ : New.LandsIn ((U.G.X c_k).ηU (γ' • τ)) (rmThetaOpen (U.G.X c_k) ctx.m₀),
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO (qExp_unr a).1.1) τ
            (ofSection a (.of ℂ) (liftComplexPtBir U c_k B φO hφO (γ' • τ) hτ_bir)))
    (hlands : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn ((U.G.X (orbitClass 𝔫 c₀ k.2)).ηU
        ((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ))
        (rmThetaOpen (U.G.X (orbitClass 𝔫 c₀ k.2)) 0))
    (m : Fin (Module.finrank ℚ F) → OrbitT U.G (orbitClass 𝔫 c₀ k.2)) :
    ∃ f_m : FormalQSeries F M_hi ℂ, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      QSeriesEvalP3 f_m τ (thetaMinorAnalyticFn U.G (orbitClass 𝔫 c₀ k.2)
        (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) m τ) := by
  let c_k := orbitClass 𝔫 c₀ k.2
  let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)
  let N := unramifiedHodgeThetaExp hg U c_k
  have hN : 0 < N := unramifiedHodgeThetaExp_pos hg U c_k
  obtain ⟨c_koe, hc_koe⟩ := exists_const_kConstRatioUnr hg U c_k B φO hφO
  obtain ⟨g_m, -, hg_c⟩ := exists_localPowCoord_unr hg U c_k ι_unr hfac ctx m
  have hg_pow : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      B.H_bir (fun w ↦ ((γ' • τ) w : ℂ)) ≠ 0 →
      QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO (qExp_unr g_m).1.1) τ
        ((c_koe : ℂ) * (thetaMinorAnalyticFn U.G c_k γ' m τ) ^ N) := by
    filter_upwards [hq_eval_unr g_m] with τ hτ_ev hbir
    obtain ⟨hτ_L, hq_g⟩ := hτ_ev hbir
    let q_u := liftComplexPtBir U c_k B φO hφO (γ' • τ) hbir
    have hloc := hg_c (γ' • τ) hτ_L q_u (liftComplexPtBir_comp_uab U c_k B φO hφO _ hbir)
    have hkr := kConstRatioUnrAt_eq_of_bir_const hg U c_k B φO hφO c_koe hc_koe (γ' • τ) hbir
    have hgl := hodgeLinePowComplexEval_gluedLocalMinor (U.G.X c_k) ctx.m₀ m (γ' • τ) hτ_L
    have hθ_ne := thetaCoord_ne_zero_of_landsIn_rmThetaOpen (U.G.X c_k) ctx.m₀ hτ_L
    dsimp only at hloc hgl; rw [hkr, hgl] at hloc; simp only [hm₀] at hloc hθ_ne
    have hval : ofSection g_m (.of ℂ) q_u = (c_koe : ℂ) * (thetaMinorAnalyticFn U.G c_k γ' m τ) ^ N := by
      dsimp only [thetaMinorAnalyticFn]; apply mul_right_cancel₀ (pow_ne_zero (2 * N) hθ_ne)
      rw [hloc]
      set θ₀ := rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 0
      set S := (RMChartMinorCtx.rmCoordSign F : ℂ)
      set D := Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) (m l) z /
          rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 z)
          0 (Pi.single (rmPlaceEquiv F i) 1))
      change (c_koe : ℂ) * (S * D) ^ N = (c_koe : ℂ) * (S * (θ₀⁻¹ ^ 2 * D)) ^ N * θ₀ ^ (2 * N)
      rw [show S * (θ₀⁻¹ ^ 2 * D) = (S * D) * θ₀⁻¹ ^ 2 by ring, mul_pow (S * D), ← pow_mul,
        mul_assoc (c_koe : ℂ), mul_assoc _ _ (θ₀ ^ (2 * N)), ← mul_pow, inv_mul_cancel₀ hθ_ne,
        one_pow, mul_one]
    rwa [← hval]
  obtain ⟨f_m, -, -, -, -, -, -, -, -, hf_ev⟩ :=
    exists_minor_tube_qSeries hg_gl2 cp k hM B m hN c_koe
      (TateCuspData.mapFormalQSeries φO (qExp_unr g_m).1.1) hlands hg_pow
  exact ⟨f_m, hf_ev⟩

attribute [local irreducible] mkPuncturedQExpHom puncturedFun in
/-- Builds `ExactPerCuspOptionCPayload` for an abstract `OC : TrueOrbitCuspChartInput U 𝔫 Q` at `c`
from a provider `hmin_ex` of `ExactTightenedMinorData` (no `L = fullLat M_hi` required). -/
def mkExactPerCuspOptionCPayload_of_minor (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (hL_pos : ∃ ν ∈ (OC.chart c).L, NumberField.IsTotallyPositive ν)
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) cp)
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ (OC.chartOrb ⟦c⟧).M_hi)
    (hφ : @ChartOrbQExpCompatProp F _ _ _ P p m_aux _ _ hpm U 𝔫 (cuspCompOrbIdx OC c)
      U.S.isAdicComplete_oUnr (OC.chartOrb ⟦c⟧) g cp td hM)
    (hev :
      let o := cuspCompOrbIdx OC c; let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      IsEvenCuspMat P (orbitClass 𝔫 c₀ j_c.2) (orbitElem U.G 𝔫 c₀ (j_c.1 * h_c) j_c.2 * g))
    (hc_V₀ :
      let o := cuspCompOrbIdx OC c; let c₀ := orbitBaseClass 𝔫 o
      let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
      yOrbFactorμ U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) (yOrbUnrToGlobal U 𝔫 o (OC.chartOrb ⟦c⟧).c) ∈
        (rmAugC0Bundle (U.G.C0_aug (orbitClass 𝔫 c₀ j_c.2))).opens (Sum.inl 0))
    (hmin_ex :
      let o := cuspCompOrbIdx OC c; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j_c.2
      let k_ev := (j_c.1 * yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧), j_c.2)
      let γ' := E12 (cp.m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g)
      ∀ (hγ'_ev : IsEvenCuspMat P c_j γ') (ϖ : U.S.OUnr) (hϖ : Irreducible ϖ),
        (∀ m : Fin (Module.finrank ℚ F) → OrbitT U.G c_j,
          ∃ f_m : FormalQSeries F (OC.chart c).M_hi ℂ,
            ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
              QSeriesEvalP3 f_m τ (thetaMinorAnalyticFn U.G c_j γ' m τ)) →
        Nonempty (ExactTightenedMinorData U c_j γ' hγ'_ev (OC.chart c).M_hi (OC.chart c).L
          (OC.chart c).hL (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL ϖ hϖ hL_pos))
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    let o := cuspCompOrbIdx OC c; let c₀ := orbitBaseClass 𝔫 o
    let k_ev := (j_c.1 * yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧), j_c.2)
    ExactPerCuspOptionCPayload hg H_lin OC c j_c
      (E12 (cp.m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g))
      hL_ne B_c hbdry_c hL_pos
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
  let k_ev : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫 :=
    (j_c.1 * yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧), j_c.2)
  let γ' : GL (Fin 2) F := E12 (cp.m_shift k_ev) * (orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g)
  have hγ'_ev : IsEvenCuspMat P c_j γ' :=
    isEvenCuspMat_E12_mul hev (hm_shift_mem_two_period U.G c_j (cp.hm_shift k_ev))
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
      Limits.pullback.lift_fst _ _ _
    dsimp only [ι_unr, ι_Y, ι_Y_of_OC, ι_sub]; rw [Category.assoc, hfst]
  have hι_unr_base : ι_unr ≫ unramifiedToBase U c_j =
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O')) := by
    have hsnd : trueSubOpenToUnramified U 𝔫 H_lin o q_c j_c ≫ unramifiedToBase U c_j =
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
          (levelCoverTrue U 𝔫).sY' := Limits.pullback.lift_snd _ _ _
    dsimp only [ι_unr]; rw [Category.assoc, hsnd, ← Category.assoc]
    exact ι_sub_hι_over_of_ι_cl hg OC c hL_ne B_c hbdry_c
  have hfac : ι_unr ≫ unramifiedToUab U c_j = ι_f := by
    change ι_unr ≫ (unramifiedToOpen U c_j ≫ p_ab) = ι_f
    rw [← Category.assoc, hι_unr_open, hι_Y]
  have hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x :=
    fun x hx ↦ two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne x (not_not.mp hx)
  have hle_f0 : ⊤ ≤ ι_f ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0 := ctx.htop_Dθ
  have hle_f : ⊤ ≤ (ι_Y ≫ p_ab) ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0 := by rw [hι_Y]; exact hle_f0
  have hle_Y : ⊤ ≤ (ι_Y ≫ U_Y.ι) ⁻¹ᵁ W_Y := by
    rw [Scheme.Hom.comp_preimage, ← preimage_rmThetaOpen_eq_preimage_WY U.G c_j 0,
      ← Scheme.Hom.comp_preimage]; exact hle_f
  have hι_WY : New.LandsIn (ι_Y ≫ U_Y.ι) W_Y := fun x _ ↦ hle_Y (Set.mem_univ x)
  have hle_u : ⊤ ≤ ι_unr ⁻¹ᵁ (unramifiedToUab U c_j ⁻¹ᵁ rmThetaOpen (U.G.X c_j) 0) := by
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
        ((orbitElem U.G 𝔫 c₀ k_ev.1 k_ev.2 * g) • τ)).1, ← gl2_mul_smul]
  have hq_ev_Y := hq_eval_Y_of_OC hg H_lin hLin OC c j_c hL_ne B_c hbdry_c hg_gl2 td hM
    hφ hev hc_V₀ φO hφO hcodim hle_Y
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
  have hf_ex := @exists_minor_tube_qSeries_of_unr F _ _ _ P p m_aux _ _ hpm hg U 𝔫 c₀ g hg_gl2
    cp k_ev (instIntUnr_of_setup U c_j) (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL hM
    (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL φO hφO B_bir ι_f ctx rfl ι_unr hfac
    qExp_unr hq_ev_unr hlands
  let ϖ : (levelCoverTrue U 𝔫).E.O' :=
    @Classical.choose _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
  let hϖ : Irreducible ϖ :=
    @Classical.choose_spec _ _ (IsDiscreteValuationRing.exists_irreducible (levelCoverTrue U 𝔫).E.O')
  let md := Classical.choice (hmin_ex hγ'_ev ϖ hϖ hf_ex)
  let C_dlog_u : ℂˣ := Units.mk0 (evenCuspDlogConst P c_j γ' md.s_sign)
    (evenCuspDlogConst_ne_zero P c_j γ' md.s_sign)
  let C_min : ℂˣ := md.L₂⁻¹ * C_dlog_u
  have hϑ_ne_ev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, evenCuspTheta0Fn U.G c_j hγ'_ev τ ≠ 0 := by
    have ht := tendsto_atImInfty_of_isConvergentQSeries
      (isConvergentQSeries_evenCuspTheta0QSeries U.G c_j hγ'_ev)
    have hc : FormalQSeries.constCoeffHom
        (TateCuspData.mapFormalQSeries U.G.ιO (evenCuspTheta0QSeries U.G c_j hγ'_ev)) = 1 := by
      change U.G.ιO ((evenCuspTheta0QSeries U.G c_j hγ'_ev).coeff (PosSupport.zero _)) = 1
      rw [evenCuspTheta0QSeries_coeff_zero, map_one]
    rw [hc] at ht; exact ht.eventually_ne one_ne_zero
  let compat : RMThetaQExpCompat (U.G.X c_j) ctx :=
    { φ_unr := φO, hφ_unr_inj := oUnr_hom_injective U φO, τ_cusp := fun τ ↦ γ' • τ, qExp := qExp_ab
      hq_pull := fun a ↦ @puncturedFun_mkPuncturedQExpHom_of_eq (OC.chart c).T _ instN instD instIC
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim
        (U.G.X c_j).U_ab.toScheme ι_f (ι_Y ≫ p_ab) hι_Y
        (rmThetaOpen (U.G.X c_j) 0) hle_f0 hle_f a
      hq_eval := hq_ev_ab, h_T := md.h_T, u_norm := md.u_norm, C_minor := C_min
      h_minor_eval := fun m ↦ by
        filter_upwards [hlands, md.hh_eval m, hϑ_ne_ev] with τ hτ hQ hϑ
        have hu_map : TateCuspData.mapFormalQSeries φO (md.u_norm.1.1.1) =
            TateCuspData.mapFormalQSeries U.G.ιO md.u_glob := by
          rw [md.hu_glob, mapFormalQSeries_comp_apply, hφO]
        have hh_map : TateCuspData.mapFormalQSeries φO (md.h_T m).1.1 =
            TateCuspData.mapFormalQSeries U.G.ιO (md.h_glob m) := by
          rw [md.hh_glob m, mapFormalQSeries_comp_apply, hφO]
        refine ⟨hτ, Units.mk0 ((evenCuspTheta0Fn U.G c_j hγ'_ev τ) ^ 2) (pow_ne_zero 2 hϑ), ?_, ?_⟩
        · exact (congrArg (fun q ↦ QSeriesEvalP3 q τ _) hu_map).mpr (md.hu_conv τ)
        · have hgl := hodgeLinePowComplexEval_gluedLocalMinor (U.G.X c_j) ctx.m₀ m (γ' • τ) hτ
          have hθ_ne : rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j) (γ' • τ) 0 0 ≠ 0 :=
            thetaCoord_ne_zero_of_landsIn_rmThetaOpen (U.G.X c_j) ctx.m₀ hτ
          dsimp only at hgl
          have hval : (evenCuspDlogConst P c_j γ' md.s_sign)⁻¹ * rmSlash1MinorFn U.G c_j γ' m τ =
              (C_min : ℂ)⁻¹ * (evenCuspTheta0Fn U.G c_j hγ'_ev τ) ^ 2 *
                (rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j) (γ' • τ) 0 0)⁻¹ ^ 2 *
                ((RMChartMinorCtx.rmCoordSign F : ℂ) *
                  Matrix.det (Matrix.of fun i l ↦
                    fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j) (γ' • τ) (m l) z /
                      rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j) (γ' • τ) 0 z)
                      0 (Pi.single (rmPlaceEquiv F i) 1))) := by
            set θ₀ := rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j) (γ' • τ) 0 0
            have h1 : θ₀ ^ 2 * θ₀⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ_ne, one_pow]
            have hCm : (C_min : ℂ)⁻¹ = (evenCuspDlogConst P c_j γ' md.s_sign)⁻¹ * (md.L₂ : ℂ) := by
              simp [C_min, C_dlog_u, mul_inv_rev]
            rw [hCm, mul_assoc (evenCuspDlogConst P c_j γ' md.s_sign)⁻¹ (md.L₂ : ℂ), ← md.hθ_sq τ,
              mul_assoc _ (automorphyFactor 1 γ' τ * θ₀ ^ 2) (θ₀⁻¹ ^ 2),
              mul_assoc (automorphyFactor 1 γ' τ) (θ₀ ^ 2) (θ₀⁻¹ ^ 2), h1, mul_one,
              mul_assoc (evenCuspDlogConst P c_j γ' md.s_sign)⁻¹ (automorphyFactor 1 γ' τ)]
            rfl
          have hQ' : QSeriesEvalP3 (TateCuspData.mapFormalQSeries U.G.ιO (md.h_glob m)) τ _ :=
            (congrArg (QSeriesEvalP3 _ τ) (hval.trans (congrArg (_ * ·) hgl.symm))).mp hQ
          exact (congrArg (fun q ↦ QSeriesEvalP3 q τ _) hh_map).mpr hQ' }
  let compat_unr : RMThetaUnrQExpCompat U c_j ctx compat :=
    { B := B_bir, φ_O := φO, hφ_O := hφO, γ_cusp := γ', hγ_cusp := hγ'_ev.1, hτ_cusp := fun _ ↦ rfl
      ι_unr := ι_unr, hfac := hfac, qExp_unr := qExp_unr
      hq_pull_unr := fun a ↦ puncturedFun_mkPuncturedQExpHom
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim ι_unr _ hle_u a
      hq_eval_unr := hq_ev_unr }
  let Ych : AffineCuspChart (U.G.X c_j) ctx compat :=
    { Y := U.G.Y c_j, W_Y := W_Y, U_Y := U_Y, hW_Y := hW_Y, p_ab := p_ab, ι_Y := ι_Y
      hι_Y := hι_Y, hι_WY := hι_WY, qExp_Y := qExp_Y
      hq_pull_Y := fun f ↦ puncturedFun_mkPuncturedQExpHom
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') hcodim (ι_Y ≫ U_Y.ι) W_Y hle_Y f
      q_Y := q_Y, hq_ab := hq_ab
      hq_eval_Y := fun f ↦ (hq_ev_Y f).mono fun _ ⟨hW, hQ⟩ ↦ ⟨hW, hQ⟩ }
  exact ⟨⟨compat, compat_unr, Ych, md.i₃, md.hunit₃⟩, md.s_sign, md.h_glob, md.hh_glob, md.hh_eval⟩

end ExactPayload

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
