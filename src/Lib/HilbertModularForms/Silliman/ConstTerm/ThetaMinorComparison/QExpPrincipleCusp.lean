module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeFourier
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCuspFormal
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SheetSectionRatio
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.TightenedThetaMinorAssembly
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexFactorEval
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCuspAux
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCuspScalar
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Analytic–Formal `q`-Expansion Comparison Principle at a Cusp

Proves `qexp_principle_at_cusp`: for any cusp `c` with `cuspStepG U 𝔫 c = 1`, there is an explicit
sign `s_j : ℤˣ` (independent of `φO, k, t, τ`) such that
`K := (evenCuspDlogConst P c_j γ' (ebr.s_sign c))⁻¹ * detNormFactor 1 γ_j * ((s_j : ℤ) : ℂ)`
is nonzero and, for every complex embedding `φO` extending `ιO`, every weight `k`, and every
global section `t` of `ω^{⊗ k}`, the formal Tate `q`-expansion of `t` at `c` (mapped by `φO`)
converges to `fun τ ↦ K ^ k * evalViaTriv₁ (η_unr_unconditional ...) (liftTriv₁ ... cuspGlobTriv₁) k t`.

Also exports `qexp_principle_at_cusp_unconditional` phrased directly in terms of `orbComplexTriv₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter FractionalIdeal IsLocalRing MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular Topology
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
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section QExpPrinciple

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Analytic–formal `q`-expansion comparison principle at a cusp `c` with `cuspStepG U 𝔫 c = 1`.** -/
theorem qexp_principle_at_cusp
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (I' : S7OrbitChartInstData (mkTrueSetup P p 𝔫) 𝔫 (mkPrimeToPCuspPackage p 𝔫))
    (compat : ∀ q, letI := (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
      GenOrbitChartCompat (mkTrueSetup P p 𝔫) 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (I'.chartOrb q))
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q I').chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q I').chart c).U.FiniteIndex)
    (B_true : ∀ c : CuspPUnramFin p 𝔫,
      CompletedStalkHFracBundle
        ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q I').chart c))
    (hbdry : ∀ c : CuspPUnramFin p 𝔫,
      ∀ y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y',
        y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫 →
        y ⤳ ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q I').chart c).c →
        y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q I').chart c).c ∨
          y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q I').chart c).genericPoint)
    (c : CuspPUnramFin p 𝔫) (hstep : cuspStepG (mkTrueSetup P p 𝔫) 𝔫 c = 1) :
    let U := mkTrueSetup P p 𝔫
    let pkg := mkPrimeToPCuspPackage p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I'
    let ebr := mkExactTightenedOptionCBridge_trueSetup hg P p hsqf pkgHT I' compat hL_ne hU_fin B_true hbdry
    let NT := mkTightenedNormalizedTateTriv ebr
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart c).T := NT.TT.instNoethT c
    letI : IsIntegrallyClosed (OC.chart c).T := NT.TT.instICT c
    let o := orbIdx pkg ⟦c⟧; let q₀ := compQ pkg ⟦c⟧; let c₀ := orbitBaseClass 𝔫 o
    let j := ebr.br.j c; let c_j := orbitClass 𝔫 c₀ j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let g_q := (compat ⟦c⟧).g_q
    let m_s := (compat ⟦c⟧).cp.m_shift j
    let γ' := E12 m_s * (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q)
    ∃ (s_j : ℤˣ),
      let K : ℂ :=
        (evenCuspDlogConst P c_j γ' (ebr.s_sign c))⁻¹ * detNormFactor 1 γ_j * ((s_j : ℤ) : ℂ)
      K ≠ 0 ∧
      ∀ (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
        (k : ℕ) (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)),
        IsConvergentQSeries
          (TateCuspData.mapFormalQSeries φO
            ((NT.TT.trivHodge c).tateQExp (NT.TT.hcodim c) k ⊤ le_top t).1.1)
          (fun τ ↦ K ^ k *
            evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
              (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
                (trueCoverGluedHodgeSheaf P p 𝔫)
                (hη_p_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
                (cuspGlobTriv₁ P p 𝔫 o q₀ g_q τ)) k t) := by
  intro U pkg pkgHT OC ebr NT o q₀ c₀ j c_j γ_j g_q m_s γ'
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c).T := NT.TT.instNoethT c
  let _ : IsIntegrallyClosed (OC.chart c).T := NT.TT.instICT c
  let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
  let q_c := cuspCompQ OC c
  have hq_eq : q_c = q₀ := cuspCompQ_eq_compQ_of_cuspStepG_eq_one OC c hstep
  have hact1 : yTrueActElem U.G 𝔫 (OC.cuspStepG c) (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧) = 1 := by
    rw [show OC.cuspStepG c = 1 from hstep]; exact yTrueActElem_one_eq P p 𝔫 o q₀
  have hact1' : yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o q₀ = 1 := hact1
  refine ⟨factorCrossSign P p 𝔫 o j, factorCross_const_ne_zero P p 𝔫 o j γ' (ebr.s_sign c), ?_⟩
  intro φO hφO k t
  let K : ℂ :=
    (evenCuspDlogConst P c_j γ' (ebr.s_sign c))⁻¹ * detNormFactor 1 γ_j *
      ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ)
  let m := ebr.br.i₃ c
  let M_hi := (I'.chartOrb ⟦c⟧).M_hi
  let cp := (compat ⟦c⟧).cp; let td := (compat ⟦c⟧).td
  have hg_pos : g_q ∈ GL2Plus F := (compat ⟦c⟧).hg_pos
  have hm_s := cp.hm_shift j
  have hγ'_ev : IsEvenCuspMat P c_j γ' := by
    have hev := chooseEvenFactorOfCompat_isEven hsqf I' compat c
    dsimp only at hev; rw [hact1', mul_one] at hev
    exact isEvenCuspMat_E12_mul hev (hm_shift_mem_two_period U.G c_j hm_s)
  -- Step 1: Nonvanishing minor `H_series` and tube `{Im τ > Y₀}` with `τ₀` where `Hfn τ₀ ≠ 0`.
  let H_series : FormalQSeries F M_hi ℂ := TateCuspData.mapFormalQSeries U.G.ιO (ebr.h_glob c m)
  let Hfn : HilbertHalfSpace F → ℂ := fun τ ↦
    (evenCuspDlogConst P c_j γ' (ebr.s_sign c))⁻¹ * rmSlash1MinorFn U.G c_j γ' m τ
  have hH_ne : H_series ≠ 0 := ebr_h_glob_map_ne_zero ebr c
  have hev_eval : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, QSeriesEvalP3 H_series τ (Hfn τ) := by
    filter_upwards [ebr.hh_eval c m] with τ hτ
    dsimp only at hτ
    rw [hact1, mul_one] at hτ
    exact hτ
  have hev_θ := eventually_landsIn_rmThetaOpen_factorCross P p 𝔫 o j hg_pos hm_s hγ'_ev
  obtain ⟨Y₀, hY₀, htube⟩ := exists_tube_of_eventually_atImInfty (hev_eval.and hev_θ)
  have hτ₀_ex : ∃ τ₀ : HilbertHalfSpace F, (∀ w, Y₀ < (τ₀ w).im) ∧ Hfn τ₀ ≠ 0 := by
    by_contra hno; push Not at hno
    exact hH_ne (qSeries_eq_of_eval_on_tube hY₀ (f := fun _ ↦ (0 : ℂ))
      (fun τ hτ ↦ by rw [← hno τ hτ]; exact (htube τ hτ).1)
      (fun τ _ ↦ ⟨by change Summable (fun ν : PosSupport M_hi ↦ ‖(0 : ℂ) * eF ν.1 τ‖); simp,
        by change HasSum (fun ν : PosSupport M_hi ↦ (0 : ℂ) * eF ν.1 τ) 0; simp [hasSum_zero]⟩))
  obtain ⟨τ₀, hτ₀_im, hH₀_ne⟩ := hτ₀_ex
  have hθ₀ : LandsIn ((U.G.X c_j).ηU (γ_j • (g_q • τ₀))) (rmThetaOpen (U.G.X c_j) 0) :=
    (htube τ₀ hτ₀_im).2
  have hm₀_ne : rmSlash1MinorFn U.G c_j (γ_j * g_q) m τ₀ ≠ 0 := by
    intro h0
    have hsc := factorCross_scalar_mul_eq_evenCusp P p 𝔫 o j hg_pos hm_s (ebr.s_sign c) m τ₀ hθ₀
    dsimp only at hsc; rw [h0, mul_zero, zero_mul] at hsc; exact hH₀_ne hsc.symm
  -- Step 2: Sheet section ratio on `W := (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).toScheme`.
  let W := (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).toScheme
  let Y₀s := yOrbUnr U 𝔫 o; let r := subOpenToYOrbUnr U 𝔫 o q_c
  let p_L := factorToUnramifiedAbelian U 𝔫 H_lin o q_c j; let X := U.G.X c_j
  let E : W.Opens := p_L ⁻¹ᵁ rmThetaOpen X 0
  let x₀ := ηSub_unconditional P p 𝔫 o q_c g_q φO hφO τ₀
  have _ : Nonempty W := ⟨x₀ (closedPoint ℂ)⟩
  let _ : AlgebraicGeometry.IsIntegral W := isIntegral_levelCoverTrueSubOpen U 𝔫 o q_c
  let _ : AlgebraicGeometry.IsIntegral Y₀s := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace Y₀s := irr_of_int Y₀s
  let W_D : Y₀s.Opens := (OC.chartOrb ⟦c⟧).W
  have _ : Nonempty W_D := ⟨⟨(OC.chartOrb ⟦c⟧).c, (OC.chartOrb ⟦c⟧).hc_mem⟩⟩
  have _ : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
    Fintype.finite (U.G.instFin1 c_j)
  have hx₀E : LandsIn x₀ E := by
    rw [landsIn_preimage]
    have hz : x₀ ≫ p_L = X.ηU (γ_j • (g_q • τ₀)) := by
      let j₀ : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫 := j
      exact (congrArg (x₀ ≫ ·) (factorToUnramifiedAbelian_trueSetup_eq P p 𝔫 o q_c j₀)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ orbToAbelian U.G 𝔫 o j₀)
              (ηSub_unconditional_comp_subOpenToOrbAbelian P p 𝔫 o q_c g_q φO hφO τ₀)).trans
            ((yOrbAbelianComplexPt_comp_orbToAbelian U.G 𝔫 o j₀ (g_q • τ₀)).trans
              (congrArg X.ηU (factorCrossMat_smul P p 𝔫 o j₀ (g_q • τ₀)).symm))))
    rwa [hz]
  let L' := TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) k
  let x_sec : Γ(L'.obj, E) :=
    L'.obj.presheaf.map (homOfLE (le_top : E ≤ (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ⁻¹ᵁ ⊤)).op
      ((TauCeti.tensorPowMapIso (canonicalFactorHodgeIso P p 𝔫 o q_c j).symm k).hom.hom.app _
        ((monoidalTensorPowIso (InvertibleSheaf.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι)
            ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) k).hom.hom.app _
          ((eqToHom (InvertibleSheaf.pullback_obj_obj (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι
              (TauCeti.tensorPow ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj
                H_lin.ω_glob) k)).symm).app _
            ((levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι.pullbackSectionsLE _ ⊤ _ le_rfl t))))
  let y_sec : Γ(L'.obj, E) :=
    sectionTensorPow ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) k
      ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L (rmHodgeLine X)).symm).app E
        (p_L.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) E le_rfl
          (gluedLocalMinor X 0 m)))
  have hy_nz := pullbackSectionsLE_factorMinor_ne_zero P p 𝔫 o q_c j hg_pos φO hφO τ₀ hθ₀ k m
    hm₀_ne hx₀E
  obtain ⟨A, B, hA_ne, V₁, hV₁E, hx₀V₁, a₁, b₁, hb₁_ne, hrel_W₁_raw, hrel_V₁_raw, hff_rel⟩ :=
    exists_chart_and_local_section_rel r L' x_sec y_sec (W_D := W_D) (OC.chartOrb ⟦c⟧).hW x₀ hx₀E hy_nz
  -- Step 3: Formal relation + cleared-denominator cancellation.
  have hrel_W₁ := factorSectionRel_of_res _ _ _ _ (canonicalFactorHodgeIso P p 𝔫 o q_c j).symm
    k t (rmThetaOpen X 0) (gluedLocalMinor X 0 m) (E ⊓ r ⁻¹ᵁ W_D) inf_le_left
    ((r.appLE W_D _ inf_le_right).hom A)
    ((r.appLE W_D _ inf_le_right).hom B) le_top hrel_W₁_raw
  have hrel_V₁ := factorSectionRel_of_res _ _ _ _ (canonicalFactorHodgeIso P p 𝔫 o q_c j).symm
    k t (rmThetaOpen X 0) (gluedLocalMinor X 0 m) V₁ hV₁E b₁ a₁ le_top hrel_V₁_raw
  let T_ser : FormalQSeries F M_hi ℂ :=
    TateCuspData.mapFormalQSeries φO
      ((NT.TT.trivHodge c).tateQExp (NT.TT.hcodim c) k ⊤ le_top t).1.1
  have hform_C := formal_minor_rel_of_chartOrb_rel ebr c hstep
    (canonicalFactorHodgeIso P p 𝔫 o q_c j).symm rfl φO hφO k t m A B hrel_W₁
  have _ : Nonempty (r ''ᵁ V₁) :=
    ⟨⟨r (x₀ (closedPoint ℂ)), x₀ (closedPoint ℂ), landsIn_iff_mem.mp hx₀V₁, rfl⟩⟩
  let a₁' : Γ(Y₀s, r ''ᵁ V₁) := (r.appIso V₁).inv.hom a₁
  let b₁' : Γ(Y₀s, r ''ᵁ V₁) := (r.appIso V₁).inv.hom b₁
  have hb₁'_ne : b₁' ≠ 0 := fun h0 ↦ hb₁_ne <| by
    have h1 : b₁ = (r.appIso V₁).hom.hom b₁' := by
      dsimp only [b₁']; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    rw [h1, h0, map_zero]
  obtain ⟨U_Z, hU_Z, hτ₀Z⟩ := New.exists_isAffineOpen_landsIn (orbitBasePt U.G 𝔫 c₀ (g_q • τ₀))
  have _ : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτ₀Z⟩⟩
  have hφO_inj : Function.Injective φO := oUnr_hom_injective U φO
  obtain ⟨N_a, D_a, fNa, fDa, hDa_ne, -, hcNa, hcDa, hq_a, hev_a⟩ :=
    exists_yOrbUnr_section_cleared_denom U 𝔫 o φO hφO hφO_inj hg_pos td U_Z hU_Z (r ''ᵁ V₁) a₁'
  obtain ⟨N_b, D_b, fNb, fDb, hDb_ne, -, hcNb, hcDb, hq_b, hev_b⟩ :=
    exists_yOrbUnr_section_cleared_denom U 𝔫 o φO hφO hφO_inj hg_pos td U_Z hU_Z (r ''ᵁ V₁) b₁'
  obtain ⟨hD_tot_ne, hmul_hi⟩ := cleared_denom_formal_cancel U 𝔫 o (OC.chartOrb ⟦c⟧) (compat ⟦c⟧)
    φO hφO_inj A B hA_ne a₁' b₁' hb₁'_ne hff_rel N_a D_a N_b D_b hDa_ne hDb_ne hq_a hq_b
    T_ser H_series k hform_C
  -- Step 4: Analytic cleared-denominator identity on a neighborhood of `τ₀` + `HodgeOrbitQSeries`.
  let D_tot : FormalQSeries F M_hi ℂ :=
    formalQSeriesOfLe (compat ⟦c⟧).hM_le ℂ D_a * formalQSeriesOfLe (compat ⟦c⟧).hM_le ℂ N_b
  let N_tot : FormalQSeries F M_hi ℂ :=
    formalQSeriesOfLe (compat ⟦c⟧).hM_le ℂ D_b * formalQSeriesOfLe (compat ⟦c⟧).hM_le ℂ N_a *
      H_series ^ k
  let Ffn : HilbertHalfSpace F → ℂ := fun τ ↦
    K ^ k * evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
      (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
        (trueCoverGluedHodgeSheaf P p 𝔫)
        (hη_p_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
        (cuspGlobTriv₁ P p 𝔫 o q₀ g_q τ)) k t
  let Dfn : HilbertHalfSpace F → ℂ := fun τ ↦ fDa.1 τ * fNb.1 τ
  let Nfn : HilbertHalfSpace F → ℂ := fun τ ↦ fDb.1 τ * fNa.1 τ * Hfn τ ^ k
  have hD_conv : IsConvergentQSeries D_tot Dfn :=
    hasSum_formalQSeries_mul (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ hcDa)
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ hcNb)
  have hN_tube : ∀ τ, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 N_tot τ (Nfn τ) := fun τ hτ ↦
    qSeriesEvalP3_mul
      (hasSum_formalQSeries_mul (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ hcDb)
        (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ hcNa) τ)
      (qSeriesEvalP3_pow (htube τ hτ).1 k)
  obtain ⟨M_q, Qs, hQs⟩ :=
    evalViaTriv₁_cuspGlob_exists_convergentQSeries hg P p 𝔫 ⟦c⟧ hg_pos φO hφO K k t
  have hτ₀_im_nhd := eventually_tube_im_nhd hY₀ hτ₀_im
  have hτ₀_V₁ : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g_q • τ₀)) (r ''ᵁ V₁) := by
    rw [← ηSub_unconditional_comp_subOpenToYOrbUnr P p 𝔫 o q_c g_q φO hφO τ₀]
    exact landsIn_comp_image_of_isOpenImmersion r hx₀V₁
  have hnhd_V₁ := landsIn_yOrbUnrComplexPt_mobius_nhd U 𝔫 o φO hφO hg_pos (r ''ᵁ V₁) τ₀ hτ₀_V₁
  have hnhd_Z := landsIn_yOrbUnrComplexPt_mobius_nhd U 𝔫 o φO hφO hg_pos
    (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbToBaseμ U.G 𝔫 c₀ ⁻¹ᵁ U_Z)) τ₀
    ((landsIn_yOrbUnr_toBase_iff U 𝔫 o φO hφO U_Z (g_q • τ₀)).mpr hτ₀Z)
  have hev_eq : ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      Dfn (fun w ↦ UpperHalfPlane.ofComplex (z w)) * Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        Nfn (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
    filter_upwards [hτ₀_im_nhd, hnhd_V₁, hnhd_Z] with z hz_im ⟨_, hz_rV₁⟩ ⟨_, hz_Zpre⟩
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hz_Z : LandsIn (orbitBasePt U.G 𝔫 c₀ (g_q • τ)) U_Z :=
      (landsIn_yOrbUnr_toBase_iff U 𝔫 o φO hφO U_Z (g_q • τ)).mp hz_Zpre
    have hz_V₁ : LandsIn (ηSub_unconditional P p 𝔫 o q_c g_q φO hφO τ) V₁ := by
      have h1 : LandsIn (ηSub_unconditional P p 𝔫 o q_c g_q φO hφO τ ≫ r) (r ''ᵁ V₁) := by
        rwa [ηSub_unconditional_comp_subOpenToYOrbUnr]
      rw [← r.preimage_image_eq V₁]; exact landsIn_preimage.mpr h1
    have hθτ : LandsIn ((U.G.X c_j).ηU (γ_j • (g_q • τ))) (rmThetaOpen (U.G.X c_j) 0) :=
      (htube τ hz_im).2
    have hcm := evalViaTriv₁_cuspGlob_minor_rel_mul P p 𝔫 o q_c j hg_pos φO hφO τ hθτ k t m V₁
      (hV₁E.trans le_top) hV₁E hz_V₁ b₁ a₁ hrel_V₁
    dsimp only at hcm
    rw [cuspGlob_eval_congr_q P p 𝔫 o hq_eq g_q φO hφO k hg t τ,
      ofSection_eq_ofSection_appIso_inv r b₁ hz_V₁,
      ofSection_eq_ofSection_appIso_inv r a₁ hz_V₁,
      ηSub_unconditional_comp_subOpenToYOrbUnr] at hcm
    have hsc := factorCross_scalar_mul_eq_evenCusp P p 𝔫 o j hg_pos hm_s (ebr.s_sign c) m τ hθτ
    dsimp only at hsc
    have hcm_K : PointFn.ofSection b₁' (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g_q • τ)) * Ffn τ =
        PointFn.ofSection a₁' (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g_q • τ)) * Hfn τ ^ k := by
      dsimp only [Ffn, Hfn]
      calc _ = (PointFn.ofSection b₁' (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g_q • τ)) *
              evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
                (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
                  (trueCoverGluedHodgeSheaf P p 𝔫)
                  (hη_p_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
                  (cuspGlobTriv₁ P p 𝔫 o q₀ g_q τ)) k t) * K ^ k := by ring
        _ = PointFn.ofSection a₁' (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g_q • τ)) *
              (((detNormFactor 1 γ_j)⁻¹ * rmSlash1MinorFn U.G c_j (γ_j * g_q) m τ) * K) ^ k := by
            rw [hcm, mul_assoc, ← mul_pow]
        _ = _ := by rw [hsc]
    change fDa.1 τ * fNb.1 τ * Ffn τ = fDb.1 τ * fNa.1 τ * Hfn τ ^ k
    rw [hev_a τ hz_Z hz_rV₁, hev_b τ hz_Z hz_rV₁]
    linear_combination fDa.1 τ * fDb.1 τ * hcm_K
  -- Step 5: Tube cancellation on `M_sup := M_hi ⊔ M_q` and pullback to `M_hi`.
  have hsup_ne : (M_hi : FractionalIdeal (𝓞 F)⁰ F) ⊔ (M_q : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h0; exact M_hi.ne_zero (le_antisymm (le_sup_left.trans_eq h0) (FractionalIdeal.zero_le _))
  let M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hsup_ne
  have hle_hi : (M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_left
  have hle_q : (M_q : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_right
  have hq_eq_sup : formalQSeriesOfLe hle_hi ℂ T_ser = formalQSeriesOfLe hle_q ℂ Qs :=
    (qSeriesEvalP3_on_tube_of_mul_eq_cancel hY₀
      (formalQSeriesOfLe_ne_zero' hle_hi hD_tot_ne)
      (fun τ _ ↦ qSeriesEvalP3_formalQSeriesOfLe hle_hi D_tot (hD_conv τ))
      (fun τ hτ ↦ qSeriesEvalP3_formalQSeriesOfLe hle_hi N_tot (hN_tube τ hτ))
      (fun τ _ ↦ qSeriesEvalP3_formalQSeriesOfLe hle_q Qs (hQs τ))
      (((formalQSeriesOfLe hle_hi ℂ).map_mul D_tot T_ser).symm.trans
        (congrArg (formalQSeriesOfLe hle_hi ℂ) hmul_hi)) hτ₀_im hev_eq).1
  have hconv_sup : IsConvergentQSeries (formalQSeriesOfLe hle_hi ℂ T_ser) Ffn := by
    rw [hq_eq_sup]; exact OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hle_q hQs
  exact isConvergentQSeries_of_formalQSeriesOfLe hle_hi hconv_sup

/-- Unconditional specialization of `qexp_principle_at_cusp` phrased directly in terms of
`orbComplexTriv₁` (when `compat = compat_unconditional P p 𝔫 hg hsqf`). -/
theorem qexp_principle_at_cusp_unconditional
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (hL_ne : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
        (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).L ≠ ⊥)
    (hU_fin : ∀ c : CuspPUnramFin p 𝔫,
      ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
        (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).U.FiniteIndex)
    (B_true : ∀ c : CuspPUnramFin p 𝔫,
      CompletedStalkHFracBundle
        ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c))
    (hbdry : ∀ c : CuspPUnramFin p 𝔫,
      ∀ y : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y',
        y ∉ levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫 →
        y ⤳ ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).c →
        y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
          (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).c ∨
          y = ((mkTrueOrbitCuspChartInput_of_orbitChartInst (pkgHT_unconditional P p 𝔫 hg).Q
            (orbitIn_unconditional P p 𝔫 hg hsqf)).chart c).genericPoint)
    (c : CuspPUnramFin p 𝔫) (hstep : cuspStepG (mkTrueSetup P p 𝔫) 𝔫 c = 1) :
    let U := mkTrueSetup P p 𝔫
    let pkg := mkPrimeToPCuspPackage p 𝔫
    let pkgHT := pkgHT_unconditional P p 𝔫 hg
    let I' := orbitIn_unconditional P p 𝔫 hg hsqf
    let compat := compat_unconditional P p 𝔫 hg hsqf
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I'
    let ebr := mkExactTightenedOptionCBridge_trueSetup hg P p hsqf pkgHT I' compat hL_ne hU_fin B_true hbdry
    let NT := mkTightenedNormalizedTateTriv ebr
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart c).T := NT.TT.instNoethT c
    letI : IsIntegrallyClosed (OC.chart c).T := NT.TT.instICT c
    let o := orbIdx pkg ⟦c⟧; let q₀ := compQ pkg ⟦c⟧; let c₀ := orbitBaseClass 𝔫 o
    let j := ebr.br.j c; let c_j := orbitClass 𝔫 c₀ j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let g_q := (compat ⟦c⟧).g_q
    let m_s := (compat ⟦c⟧).cp.m_shift j
    let γ' := E12 m_s * (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q)
    ∃ (s_j : ℤˣ),
      let K : ℂ :=
        (evenCuspDlogConst P c_j γ' (ebr.s_sign c))⁻¹ * detNormFactor 1 γ_j * ((s_j : ℤ) : ℂ)
      K ≠ 0 ∧
      ∀ (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
        (k : ℕ) (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)),
        IsConvergentQSeries
          (TateCuspData.mapFormalQSeries φO
            ((NT.TT.trivHodge c).tateQExp (NT.TT.hcodim c) k ⊤ le_top t).1.1)
          (fun τ ↦ K ^ k *
            evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
              (orbComplexTriv₁ P p 𝔫 hg hsqf φO hφO ⟦c⟧ τ) k t) :=
  qexp_principle_at_cusp P p 𝔫 hg hsqf (orbitIn_unconditional P p 𝔫 hg hsqf)
    (compat_unconditional P p 𝔫 hg hsqf) hL_ne hU_fin B_true hbdry c hstep

end QExpPrinciple

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
