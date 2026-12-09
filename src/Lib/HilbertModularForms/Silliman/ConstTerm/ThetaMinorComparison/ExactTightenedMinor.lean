module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorVoronoi
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactTightenedMinorAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorAux
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorInvariance
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Exact Single-Poisson Minor `q`-Series on Tightened Cusp Charts (`ExactTightenedMinor`)

Constructs `ExactTightenedMinorData` on any chart lattice `L ≥ stabLattice spkg.Γ_stab D.M_hi`
and unit group `U_grp ≤ stabUnitGroup spkg.Γ_stab` (no `L = fullLat M_hi` required), with all
coefficients defined over `U.G.OGlob` and exact constant `evenCuspDlogConst P c_k γ' s_sign`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter FractionalIdeal IsLocalRing NumberField
  NumberField.InfinitePlace TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ExactMinor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Exact single-Poisson minor `q`-series data on any chart lattice `L` and unit group `U_grp`,
with all coefficients defined over `U.G.OGlob` (independent of `φO`). -/
structure ExactTightenedMinorData (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c_k : NarrowClassGroup F) (γ' : GL (Fin 2) F) (hγ' : IsEvenCuspMat P c_k γ')
    (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (L : Submodule ℤ F)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U_grp : Subgroup (𝓞 F)ˣ)
    (hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (ϖ : U.S.OUnr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν) where
  s_sign : ℤˣ
  L₂ : ℂˣ
  u_glob : FormalQSeries F M_hi U.G.OGlob
  h_glob : (Fin (Module.finrank ℚ F) → OrbitT U.G c_k) → FormalQSeries F M_hi U.G.OGlob
  u_norm : (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)ˣ
  h_T : (Fin (Module.finrank ℚ F) → OrbitT U.G c_k) →
    FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr
  i₃ : Fin (Module.finrank ℚ F) → OrbitT U.G c_k
  hθ_sq : ∀ τ : HilbertHalfSpace F,
    automorphyFactor 1 γ' τ * rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 0 ^ 2 =
      (L₂ : ℂ) * (evenCuspTheta0Fn U.G c_k hγ' τ) ^ 2
  hu_glob : (u_norm : FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr).1.1 =
    TateCuspData.mapFormalQSeries U.S.toUnr u_glob
  hh_glob : ∀ m, (h_T m).1.1 = TateCuspData.mapFormalQSeries U.S.toUnr (h_glob m)
  hu_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries U.G.ιO u_glob)
    fun τ ↦ (evenCuspTheta0Fn U.G c_k hγ' τ) ^ 2
  hh_eval : ∀ m, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
    QSeriesEvalP3 (TateCuspData.mapFormalQSeries U.G.ιO (h_glob m)) τ
      ((evenCuspDlogConst P c_k γ' s_sign)⁻¹ * rmSlash1MinorFn U.G c_k γ' m τ)
  hunit₃ :
    let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr
    let I := FormalRingQ0Lat.augIdeal U.S.OUnr
    (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL U.S.OUnr ϖ hϖ,
        specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
      (formalPunctured T I).toScheme) ∈
      (formalPunctured T I).toScheme.basicOpen (puncturedFun T I (h_T i₃))

/-- Constructs `ExactTightenedMinorData` given per-tuple complex tube `q`-series `hf_ex` (from
`exists_minor_tube_qSeries`), with NO `L = fullLat D.M_hi` assumption. -/
theorem exists_exact_tightened_minor_data (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (spkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hγ' : IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
      (E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * C.g_q)))
    {L : Submodule ℤ F}
    (hL_hi : L ≤ ((D.M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hL_stab : stabLattice spkg.Γ_stab D.M_hi ≤ L)
    {U_grp : Subgroup (𝓞 F)ˣ}
    (hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hU_stab : U_grp ≤ stabUnitGroup spkg.Γ_stab)
    (hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (ϖ : U.S.OUnr) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    (hf_ex : ∀ m : Fin (Module.finrank ℚ F) → OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2),
      ∃ f_m : FormalQSeries F D.M_hi ℂ,
        ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
          QSeriesEvalP3 f_m τ (thetaMinorAnalyticFn U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
            (E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * C.g_q)) m τ)) :
    Nonempty (ExactTightenedMinorData U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
      (E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * C.g_q)) hγ'
      D.M_hi L hL_hi U_grp hU hUL ϖ hϖ hL_pos) := by
  classical
  let c₀ := orbitBaseClass 𝔫 o; let c_k := orbitClass 𝔫 c₀ k.2
  let γ' := E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q)
  let gd := Module.finrank ℚ F
  let ϑ₀ := evenCuspTheta0Fn U.G c_k hγ'
  let ϑQ := evenCuspTheta0QSeries U.G c_k hγ'
  have hϑ_conv := isConvergentQSeries_evenCuspTheta0QSeries U.G c_k hγ'
  have hϑ_tend : Tendsto ϑ₀ atImInfty (𝓝 1) := by
    have ht := tendsto_atImInfty_of_isConvergentQSeries hϑ_conv
    have hc : FormalQSeries.constCoeffHom (TateCuspData.mapFormalQSeries U.G.ιO ϑQ) = 1 := by
      change U.G.ιO (ϑQ.coeff (PosSupport.zero _)) = 1
      rw [evenCuspTheta0QSeries_coeff_zero, map_one]
    rwa [hc] at ht
  obtain ⟨s_sign, L₂, hθ_sq, hdet_ex⟩ := evenCusp_minor_det_exact U.G c_k hγ'
  let C_dlog := evenCuspDlogConst P c_k γ' s_sign
  have hCd_ne : C_dlog ≠ 0 := evenCuspDlogConst_ne_zero P c_k γ' s_sign
  have hα : (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := C.cp.hγ'_00 k
  let c_aut : ℂ := detNormFactor 1 γ' *
    ∏ w : InfinitePlace F, (realEmb w ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ'.det : F)) : ℂ)
  obtain ⟨Q₀, hQ₀_conv⟩ := exists_bruhat_theta0_qSeries C.hg_pos C.cp k
  let g₂_hi : FormalQSeries F D.M_hi ℂ :=
    formalQSeriesOfLe C.hM_le ℂ (FormalQSeries.constHom ((L₂ : ℂ)⁻¹ * c_aut) * Q₀ ^ 2)
  have hg₂_conv : IsConvergentQSeries g₂_hi (fun τ ↦ (ϑ₀ τ) ^ 2) := by
    have hc := OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le
      (hasSum_formalQSeries_mul (isConvergentQSeries_constHom ((L₂ : ℂ)⁻¹ * c_aut)) (hQ₀_conv.pow 2))
    intro τ; obtain ⟨hs, hh⟩ := hc τ; refine ⟨hs, ?_⟩
    have hb_ne := bruhatAutomorphy_ne_zero hγ'.1 hα τ
    have hval : (L₂ : ℂ)⁻¹ * c_aut *
        ((bruhatAutomorphy hγ'.1 hα τ)⁻¹ *
          rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 0) ^ 2 = (ϑ₀ τ) ^ 2 := by
      dsimp only [c_aut]
      rw [← automorphyFactor_one_mul_bruhatAutomorphy_sq hγ'.1 hα τ, mul_pow, inv_pow,
        mul_assoc (L₂ : ℂ)⁻¹, mul_assoc (automorphyFactor 1 γ' τ),
        ← mul_assoc ((bruhatAutomorphy hγ'.1 hα τ) ^ 2),
        mul_inv_cancel₀ (pow_ne_zero 2 hb_ne), one_mul, hθ_sq τ, inv_mul_cancel_left₀ L₂.ne_zero]
    dsimp only; rwa [← hval]
  let M_ev := evenCuspQLat U.G c_k γ'
  have hsup_ne : (M_ev : FractionalIdeal (𝓞 F)⁰ F) ⊔ (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    intro h0; exact M_ev.ne_zero (le_antisymm (le_sup_left.trans_eq h0) (FractionalIdeal.zero_le _))
  let M_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hsup_ne
  have hle_ev : (M_ev : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_left
  have hle_hi : (D.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_sup := le_sup_right
  have hg₂_sup : formalQSeriesOfLe hle_hi ℂ g₂_hi =
      TateCuspData.mapFormalQSeries U.G.ιO (formalQSeriesOfLe hle_ev U.G.OGlob (ϑQ ^ 2)) := by
    rw [mapFormalQSeries_formalQSeriesOfLe, map_pow]
    exact qSeries_eq_of_eval_on_tube (Y₀ := 0) le_rfl
      (fun τ _ ↦ qSeriesEvalP3_formalQSeriesOfLe hle_hi g₂_hi (hg₂_conv τ))
      (fun τ _ ↦ qSeriesEvalP3_formalQSeriesOfLe hle_ev _ ((hϑ_conv.pow 2) τ))
  obtain ⟨u_glob, hu_map, hu_sup⟩ :=
    formalQSeries_lift_of_le_map hle_hi U.G.ιO U.G.hιO g₂_hi _ hg₂_sup
  have hu_c0 : u_glob.coeff (PosSupport.zero D.M_hi) = 1 := by
    have h0 := congrArg (fun q ↦ q.coeff (PosSupport.zero M_sup)) hu_sup
    have hl : (formalQSeriesOfLe hle_hi U.G.OGlob u_glob).coeff (PosSupport.zero M_sup) =
        u_glob.coeff (PosSupport.zero D.M_hi) := dite_eq_left (PosSupport.zero D.M_hi).2.1
    have hr : (formalQSeriesOfLe hle_ev U.G.OGlob (ϑQ ^ 2)).coeff (PosSupport.zero M_sup) =
        (ϑQ ^ 2).coeff (PosSupport.zero M_ev) := dite_eq_left (PosSupport.zero M_ev).2.1
    have hsq1 : (ϑQ ^ 2).coeff (PosSupport.zero M_ev) = 1 := by
      change FormalQSeries.constCoeffHom (ϑQ ^ 2) = 1
      rw [map_pow]; change (ϑQ.coeff (PosSupport.zero M_ev)) ^ 2 = 1
      rw [evenCuspTheta0QSeries_coeff_zero, one_pow]
    rw [hl, hr, hsq1] at h0; exact h0
  let ϑ_sup : FormalQSeries F M_sup U.G.OGlob := formalQSeriesOfLe hle_ev U.G.OGlob ϑQ
  have hϑ_sup_u : IsUnit ϑ_sup := by
    refine (isUnit_iff_constCoeff_formalQSeries ϑ_sup).mpr ?_
    have hc : ϑ_sup.coeff (PosSupport.zero M_sup) = ϑQ.coeff (PosSupport.zero M_ev) :=
      dite_eq_left (PosSupport.zero M_ev).2.1
    rw [hc, evenCuspTheta0QSeries_coeff_zero]; exact isUnit_one
  let ϑ_u := hϑ_sup_u.unit
  choose f_m hf_ev using hf_ex
  have hrel_minor (m) {τ : HilbertHalfSpace F} (hϑ : ϑ₀ τ ≠ 0) :
      (L₂ : ℂ) * C_dlog⁻¹ * (ϑ₀ τ) ^ 2 * thetaMinorAnalyticFn U.G c_k γ' m τ =
        C_dlog⁻¹ * rmSlash1MinorFn U.G c_k γ' m τ := by
    set θ₀ := rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 0
    have hθ_ne : θ₀ ≠ 0 := fun h0 ↦ by
      have h := hθ_sq τ; change _ * θ₀ ^ 2 = _ at h; rw [h0, zero_pow two_ne_zero, mul_zero] at h
      exact (mul_ne_zero L₂.ne_zero (pow_ne_zero 2 hϑ)) h.symm
    rw [mul_right_comm (L₂ : ℂ) C_dlog⁻¹, mul_comm ((L₂ : ℂ) * (ϑ₀ τ) ^ 2) C_dlog⁻¹,
      ← hθ_sq τ, mul_assoc C_dlog⁻¹]; congr 1
    dsimp only [thetaMinorAnalyticFn, rmSlash1MinorFn]
    change automorphyFactor 1 γ' τ * θ₀ ^ 2 * (_ * (θ₀⁻¹ ^ 2 * _)) = _
    have h1 : θ₀ ^ 2 * θ₀⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ_ne, one_pow]
    linear_combination automorphyFactor 1 γ' τ * (RMChartMinorCtx.rmCoordSign F : ℂ) *
      Matrix.det (Matrix.of fun (i l : Fin gd) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) (m l) z /
          rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 z) 0
          (Pi.single (rmPlaceEquiv F i) 1)) * h1
  let h_C (m) : FormalQSeries F D.M_hi ℂ :=
    FormalQSeries.constHom ((L₂ : ℂ) * C_dlog⁻¹) * g₂_hi * f_m m
  have hhC_ev_prod (m) : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      QSeriesEvalP3 (h_C m) τ ((L₂ : ℂ) * C_dlog⁻¹ * (ϑ₀ τ) ^ 2 * thetaMinorAnalyticFn U.G c_k γ' m τ) :=
    (hf_ev m).mono fun τ hf ↦ qSeriesEvalP3_mul (qSeriesEvalP3_constHom_mul_p3 _ (hg₂_conv τ)) hf
  have hhC_ev (m) : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      QSeriesEvalP3 (h_C m) τ (C_dlog⁻¹ * rmSlash1MinorFn U.G c_k γ' m τ) := by
    filter_upwards [hhC_ev_prod m, hϑ_tend.eventually_ne one_ne_zero] with τ hq hϑ
    rwa [hrel_minor m hϑ] at hq
  have hh_lift (m) : ∃ hg_m : FormalQSeries F D.M_hi U.G.OGlob,
      TateCuspData.mapFormalQSeries U.G.ιO hg_m = h_C m ∧
      ϑ_sup ^ gd * formalQSeriesOfLe hle_hi U.G.OGlob hg_m =
        formalQSeriesOfLe hle_ev U.G.OGlob (evenCuspMinorMat U.G c_k hγ' m).det := by
    let A_sup := formalQSeriesOfLe hle_ev U.G.OGlob (evenCuspMinorMat U.G c_k hγ' m).det
    let a_fn (τ : HilbertHalfSpace F) : ℂ :=
      (fracIdealBasisEmbMatrix (evenCuspDerivIdeal P c_k γ')).det⁻¹ *
        Matrix.det (Matrix.of fun i l ↦ evenCuspDerivFn U.G c_k hγ' (m l) (rmPlaceEquiv F i) τ)
    have ha_conv := isConvergentQSeries_evenCuspMinorMat_det U.G c_k hγ' m
    have hprod_C : TateCuspData.mapFormalQSeries U.G.ιO (ϑ_sup ^ gd) *
        formalQSeriesOfLe hle_hi ℂ (h_C m) = TateCuspData.mapFormalQSeries U.G.ιO A_sup := by
      rw [map_pow, mapFormalQSeries_formalQSeriesOfLe, mapFormalQSeries_formalQSeriesOfLe]
      obtain ⟨Y₀, hY₀, htube⟩ :=
        exists_tube_of_eventually_atImInfty ((hhC_ev m).and (hϑ_tend.eventually_ne one_ne_zero))
      refine qSeries_eq_of_eval_on_tube hY₀ (f := a_fn) (fun τ hτ ↦ ?_)
        (fun τ _ ↦ qSeriesEvalP3_formalQSeriesOfLe hle_ev _ (ha_conv τ))
      obtain ⟨hq, hϑ⟩ := htube τ hτ
      have hm := qSeriesEvalP3_mul
        (qSeriesEvalP3_pow (qSeriesEvalP3_formalQSeriesOfLe hle_ev _ (hϑ_conv τ)) gd)
        (qSeriesEvalP3_formalQSeriesOfLe hle_hi _ hq)
      have hd : ϑ₀ τ ^ gd * rmSlash1MinorFn U.G c_k γ' m τ = C_dlog * a_fn τ := hdet_ex m τ hϑ
      have hval : ϑ₀ τ ^ gd * (C_dlog⁻¹ * rmSlash1MinorFn U.G c_k γ' m τ) = a_fn τ := by
        rw [mul_left_comm, hd, inv_mul_cancel_left₀ hCd_ne]
      rwa [hval] at hm
    have hdiv_C : formalQSeriesOfLe hle_hi ℂ (h_C m) =
        TateCuspData.mapFormalQSeries U.G.ιO
          (((ϑ_u⁻¹ : (FormalQSeries F M_sup U.G.OGlob)ˣ) : FormalQSeries F M_sup U.G.OGlob) ^ gd *
            A_sup) := by
      rw [map_mul (TateCuspData.mapFormalQSeries U.G.ιO), ← hprod_C, ← mul_assoc, ← map_mul, ← mul_pow,
        show ((ϑ_u⁻¹ : (FormalQSeries F M_sup U.G.OGlob)ˣ) : FormalQSeries F M_sup U.G.OGlob) *
          ϑ_sup = 1 from ϑ_u.inv_mul,
        one_pow, map_one, one_mul]
    obtain ⟨hg_m, hmap, hsup⟩ := formalQSeries_lift_of_le_map hle_hi U.G.ιO U.G.hιO (h_C m) _ hdiv_C
    refine ⟨hg_m, hmap, ?_⟩
    rw [hsup, ← mul_assoc, ← mul_pow,
      show ϑ_sup * ((ϑ_u⁻¹ : (FormalQSeries F M_sup U.G.OGlob)ˣ) : FormalQSeries F M_sup U.G.OGlob) = 1
        from ϑ_u.mul_inv, one_pow, one_mul]
  choose h_glob hh_map hh_sup using hh_lift
  obtain ⟨hinv_u, hinv_b⟩ := stab_evenCusp_full_inv hg hsqf spkg k hγ'
  obtain ⟨u_T, hu_T⟩ := lift_formalRingQ0Lat_of_map U.S.toUnr U.G.ιO U.G.hιO hL_hi hL_stab hU hUL u_glob
    (fun u ↦ by
      rw [hu_map]; exact smulUnit_eq_self_of_eval_inv u.1 (hU u.2) (Eventually.of_forall hg₂_conv)
        (hinv_u (hU_stab u.2) (hU u.2)).1)
    (fun ν hν ↦ by
      rw [hu_map]; by_contra hne
      exact hν (qSeries_supp_le_stabLattice_of_unip_inv (Eventually.of_forall hg₂_conv)
        (fun γ hγ h10 h00 ↦ (hinv_b γ hγ h10 h00).1) ν hne))
  have hu_unit : IsUnit u_T := by
    rw [isUnit_iff_constCoeff_formalRingQ0Lat, hu_T]
    change IsUnit (U.S.toUnr (u_glob.coeff (PosSupport.zero D.M_hi)))
    rw [hu_c0, map_one]; exact isUnit_one
  have hhT_ex (m) : ∃ t : FormalRingQ0Lat L D.M_hi hL_hi U_grp hU hUL U.S.OUnr,
      t.1.1 = TateCuspData.mapFormalQSeries U.S.toUnr (h_glob m) :=
    lift_formalRingQ0Lat_of_map U.S.toUnr U.G.ιO U.G.hιO hL_hi hL_stab hU hUL (h_glob m)
      (fun u ↦ by
        rw [hh_map m]; refine smulUnit_eq_self_of_eval_inv u.1 (hU u.2) (hhC_ev_prod m) ?_
        filter_upwards [(hinv_u (hU_stab u.2) (hU u.2)).1, (hinv_u (hU_stab u.2) (hU u.2)).2 m] with τ h1 h2
        rw [h1, h2])
      (fun ν hν ↦ by
        rw [hh_map m]; by_contra hne
        exact hν (qSeries_supp_le_stabLattice_of_unip_inv (hhC_ev_prod m) (fun γ hγ h10 h00 ↦ by
          filter_upwards [(hinv_b γ hγ h10 h00).1, (hinv_b γ hγ h10 h00).2 m] with τ h1 h2
          rw [h1, h2]) ν hne))
  choose h_T hh_T using hhT_ex
  let I_p : Ideal U.G.OGlob := (Ideal.span {ϖ}).comap U.S.toUnr
  obtain ⟨i₃, μ₃, hμ₃⟩ := exists_evenCuspMinor_det_not_mem U.G c_k hγ' (I := I_p) fun z hz ↦ by
    have hz' : U.S.toUnr (z : U.G.OGlob) ∈ Ideal.span {ϖ} := hz
    rw [map_intCast] at hz'
    exact int_dvd_of_mem_span_irreducible_oUnr U ϖ hϖ hz'
  have hcoeff : ∃ μ : PosSupport D.M_hi, (h_T i₃).1.1.coeff μ ∉ Ideal.span {ϖ} := by
    by_contra! hall
    let π : U.G.OGlob →+* U.S.OUnr ⧸ Ideal.span {ϖ} :=
      (Ideal.Quotient.mk (Ideal.span {ϖ})).comp U.S.toUnr
    have h0 : TateCuspData.mapFormalQSeries π (h_glob i₃) = 0 :=
      FormalQSeries.ext <| funext fun ν ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <| by
        have hν := hall ν; rwa [hh_T i₃] at hν
    have hprod0 := congrArg (TateCuspData.mapFormalQSeries π) (hh_sup i₃)
    rw [map_mul, mapFormalQSeries_formalQSeriesOfLe, h0, map_zero, mul_zero] at hprod0
    have hμ0 := congrArg (fun q ↦ q.coeff ⟨μ₃.1, hle_ev μ₃.2.1, μ₃.2.2⟩) hprod0.symm
    have hcoe : (TateCuspData.mapFormalQSeries π
        (formalQSeriesOfLe hle_ev U.G.OGlob (evenCuspMinorMat U.G c_k hγ' i₃).det)).coeff
          ⟨μ₃.1, hle_ev μ₃.2.1, μ₃.2.2⟩ =
        π ((evenCuspMinorMat U.G c_k hγ' i₃).det.coeff μ₃) :=
      congrArg π (dite_eq_left μ₃.2.1)
    rw [hcoe] at hμ0
    change Ideal.Quotient.mk (Ideal.span {ϖ}) (U.S.toUnr ((evenCuspMinorMat U.G c_k hγ' i₃).det.coeff μ₃)) = 0 at hμ0
    exact hμ₃ (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hμ0))
  have h_mem := specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
    (M_hi := D.M_hi) (hL_hi := hL_hi) (U := U_grp) (hU := hU) (hUL := hUL)
  exact ⟨⟨s_sign, L₂, u_glob, h_glob, hu_unit.unit, h_T, i₃,
    hθ_sq, hu_T, hh_T, by rw [hu_map]; exact hg₂_conv,
    fun m ↦ by rw [hh_map m]; exact hhC_ev m,
    mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem (FormalRingQ0Lat.augIdeal U.S.OUnr)
      ϖ hϖ h_mem (h_T i₃) hcoeff⟩⟩

end ExactMinor

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
