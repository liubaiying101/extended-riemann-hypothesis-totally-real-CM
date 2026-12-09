module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.PerCuspPayload
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchLattice
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorVoronoi
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonGauss
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabBorelInv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkg
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.StabChartTighten
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherRelHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Cusp-Stabilizer Invariance of `ϑ₀²` and `thetaMinorAnalyticFn`

Proves `stabUnitGroup pkg.Γ_stab` and unipotent-`pkg.Γ_stab` invariance of `evenCuspTheta0Fn ^ 2`,
`rmSlash1MinorFn`, and `thetaMinorAnalyticFn` at any even cusp factor `k`, and constructs
`OptionCMinorUnitInvSpec` for any `S7OrbitChartInstData` with `OrbitChartQExpSpec`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter FractionalIdeal IsLocalRing Limits
  NumberField NumberField.InfinitePlace TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section StabInv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [IsTotallyReal F] in
private lemma ofComplex_coe_fun (τ : HilbertHalfSpace F) :
    (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
  funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos

/-- `liftComplexPtBir` depends on `τ` only through `(U.G.X c).ηU τ`. -/
lemma liftComplexPtBir_eq_of_etaU_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (B : BirationalFiniteToAbelianData U c)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη : (U.G.X c).ηU τ₁ = (U.G.X c).ηU τ₂)
    (h₁ : B.H_bir (fun w ↦ (τ₁ w : ℂ)) ≠ 0) (h₂ : B.H_bir (fun w ↦ (τ₂ w : ℂ)) ≠ 0) :
    liftComplexPtBir U c B φO hφO τ₁ h₁ = liftComplexPtBir U c B φO hφO τ₂ h₂ := by
  dsimp only [liftComplexPtBir]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullback.lift_fst]
    congr 1; apply (cancel_mono B.W_ab.ι).mp
    exact (IsOpenImmersion.lift_fac B.W_ab.ι ((U.G.X c).ηU τ₁) _).trans
      (hη.trans (IsOpenImmersion.lift_fac B.W_ab.ι ((U.G.X c).ηU τ₂) _).symm)
  · rw [pullback.lift_snd, pullback.lift_snd]

/-- If `X.ηU z₁ = X.ηU z₂` and both lie in `{H_bir ≠ 0}` and `{θ₀ ≠ 0}`, then the `N`-th powers of
`thetaMinorAnalyticFn ... 1 m` coincide at `z₁` and `z₂`. -/
lemma thetaMinor_pow_eq_of_etaU_eq (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    {z₁ z₂ : HilbertHalfSpace F} (hη : (U.G.X c).ηU z₁ = (U.G.X c).ηU z₂)
    (hθ₁ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z₁ 0 0 ≠ 0)
    (hθ₂ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z₂ 0 0 ≠ 0)
    (hb₁ : B.H_bir (fun w ↦ (z₁ w : ℂ)) ≠ 0) (hb₂ : B.H_bir (fun w ↦ (z₂ w : ℂ)) ≠ 0) :
    (thetaMinorAnalyticFn U.G c 1 m z₁) ^ (unramifiedHodgeThetaExp hg U c) =
      (thetaMinorAnalyticFn U.G c 1 m z₂) ^ (unramifiedHodgeThetaExp hg U c) := by
  let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
  let V'_unr : (unramifiedCurve U c).Opens := unramifiedToUab U c ⁻¹ᵁ rmThetaOpen X 0
  let ctx : RMThetaChartCtx X (V'_unr.ι ≫ unramifiedToUab U c) := ⟨0, fun x _ ↦ x.2⟩
  obtain ⟨g_m, -, hg_c⟩ := exists_localPowCoord_unr hg U c V'_unr.ι rfl ctx m
  obtain ⟨c_koe, hc_koe⟩ := exists_const_kConstRatioUnr hg U c B φO hφO
  have hval (z : HilbertHalfSpace F) (hθ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z 0 0 ≠ 0)
      (hb : B.H_bir (fun w ↦ (z w : ℂ)) ≠ 0) :
      ofSection g_m (.of ℂ) (liftComplexPtBir U c B φO hφO z hb) =
        (c_koe : ℂ) * (thetaMinorAnalyticFn U.G c 1 m z) ^ N := by
    have hL : New.LandsIn (X.ηU z) (rmThetaOpen X 0) :=
      (rmThetaNull_isHomogeneousCoords X z 0).1.mpr hθ.isUnit
    let q_u := liftComplexPtBir U c B φO hφO z hb
    have hloc := hg_c z hL q_u (liftComplexPtBir_comp_uab U c B φO hφO z hb)
    have hkr := kConstRatioUnrAt_eq_of_bir_const hg U c B φO hφO c_koe hc_koe z hb
    have hgl := hodgeLinePowComplexEval_gluedLocalMinor X 0 m z hL
    dsimp only at hloc hgl; rw [hkr, hgl] at hloc
    apply mul_right_cancel₀ (pow_ne_zero (2 * N) hθ)
    rw [hloc]; dsimp only [thetaMinorAnalyticFn]; simp only [one_smul]
    set θ₀ := rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z 0 0
    set S := (RMChartMinorCtx.rmCoordSign F : ℂ)
    set D := Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
      fderiv ℂ (fun w ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z (m l) w /
        rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z 0 w) 0 (Pi.single (rmPlaceEquiv F i) 1))
    change (c_koe : ℂ) * (S * D) ^ N = (c_koe : ℂ) * (S * (θ₀⁻¹ ^ 2 * D)) ^ N * θ₀ ^ (2 * N)
    rw [show S * (θ₀⁻¹ ^ 2 * D) = (S * D) * θ₀⁻¹ ^ 2 by ring, mul_pow (S * D), ← pow_mul,
      mul_assoc (c_koe : ℂ), mul_assoc _ _ (θ₀ ^ (2 * N)), ← mul_pow, inv_mul_cancel₀ hθ,
      one_pow, mul_one]
  apply mul_left_cancel₀ c_koe.ne_zero
  rw [← hval z₁ hθ₁ hb₁, ← hval z₂ hθ₂ hb₂, liftComplexPtBir_eq_of_etaU_eq U c B φO hφO hη hb₁ hb₂]

private lemma mobius_map_diff {g : GL (Fin 2) F} (hg_pos : g ∈ GL2Plus F) :
    let M_mob (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ :=
      UpperHalfPlane.num (toGLReal w g) (z w) / UpperHalfPlane.denom (toGLReal w g) (z w)
    Set.MapsTo M_mob (halfSpaceSet F) (halfSpaceSet F) ∧
    (∀ z ∈ halfSpaceSet F, AnalyticAt ℂ M_mob z) ∧
    (∀ τ : HilbertHalfSpace F, M_mob (fun w ↦ (τ w : ℂ)) = fun w ↦ ((g • τ) w : ℂ)) := by
  intro M_mob
  refine ⟨fun z hz w ↦ ?_, fun z hz ↦ ?_, fun τ ↦ funext fun w ↦
    (UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hg_pos w) (τ w)).symm⟩
  · let τ : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (z v)
    have hτ : (τ w : ℂ) = z w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w))
    change 0 < (M_mob z w).im
    rw [show M_mob z w = ((toGLReal w g • τ w : UpperHalfPlane) : ℂ) by
      rw [UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hg_pos w), hτ]]
    exact (toGLReal w g • τ w).im_pos
  · rw [analyticAt_pi_iff]; intro w
    have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w).analyticAt z
    exact ((analyticAt_const.mul hp).add analyticAt_const).div
      ((analyticAt_const.mul hp).add analyticAt_const)
      (UpperHalfPlane.denom_ne_zero_of_im _ (hz w).ne')

omit [IsTotallyReal F] in
private lemma eventually_eq_one_of_pow_eq_one_and_tendsto {N : ℕ} (hN : 0 < N)
    {R : HilbertHalfSpace F → ℂ} (hpow : ∀ᶠ τ in atImInfty, (R τ) ^ N = 1)
    (ht : Tendsto R atImInfty (𝓝 1)) : ∀ᶠ τ in atImInfty, R τ = 1 := by
  let S : Set ℂ := {ζ : ℂ | ζ ^ N = 1} \ {1}
  have hS_fin : S.Finite := by
    refine Set.Finite.subset (Set.Finite.subset
      ((Polynomial.X ^ N - 1 : Polynomial ℂ).roots.toFinset.finite_toSet) fun ζ hζ ↦ ?_) Set.sdiff_subset
    have hp0 : (Polynomial.X ^ N - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN (1 : ℂ)
    have hζ' : ζ ^ N = 1 := hζ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
    simp [hζ']
  have hmem : Sᶜ ∈ 𝓝 (1 : ℂ) := hS_fin.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
  filter_upwards [hpow, ht.eventually hmem] with τ hp hc
  by_contra hne; exact hc ⟨hp, hne⟩

/-- Unified `BorelPlus` invariance: if `σ ∈ BorelPlus F` preserves `X.ηU (γ' • ·)` and
`rmSlash1MinorFn γ' m` on `{θ₀ ≠ 0}`, then at any even cusp `γ'`, `σ` eventually preserves
`evenCuspTheta0Fn ^ 2` and `thetaMinorAnalyticFn γ' m` along `atImInfty`. -/
theorem evenCusp_theta0Sq_and_minor_inv_of_borel (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {γ' : GL (Fin 2) F} (hγ' : IsEvenCuspMat P c γ')
    {σ : GL (Fin 2) F} (hσ : σ ∈ BorelPlus F)
    (hη_inv : ∀ τ : HilbertHalfSpace F, (U.G.X c).ηU (γ' • (σ • τ)) = (U.G.X c).ηU (γ' • τ))
    (hh_inv : ∀ (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
      (τ : HilbertHalfSpace F),
      rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • τ) 0 0 ≠ 0 →
      rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • (σ • τ)) 0 0 ≠ 0 →
      rmSlash1MinorFn U.G c γ' m (σ • τ) = rmSlash1MinorFn U.G c γ' m τ) :
    (∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      (evenCuspTheta0Fn U.G c hγ' (σ • τ)) ^ 2 = (evenCuspTheta0Fn U.G c hγ' τ) ^ 2) ∧
    (∀ m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        thetaMinorAnalyticFn U.G c γ' m (σ • τ) = thetaMinorAnalyticFn U.G c γ' m τ) := by
  let _ : AlgebraicGeometry.IsIntegral (unramifiedCurve U c) :=
    isIntegral_unramifiedCurve_unconditional U c
  let ϑ₀ := evenCuspTheta0Fn U.G c hγ'
  have hϑ_conv := isConvergentQSeries_evenCuspTheta0QSeries U.G c hγ'
  have hϑ_tend : Tendsto ϑ₀ atImInfty (𝓝 1) := by
    have ht := tendsto_atImInfty_of_isConvergentQSeries hϑ_conv
    have hc : FormalQSeries.constCoeffHom
        (TateCuspData.mapFormalQSeries U.G.ιO (evenCuspTheta0QSeries U.G c hγ')) = 1 := by
      change U.G.ιO ((evenCuspTheta0QSeries U.G c hγ').coeff (PosSupport.zero _)) = 1
      rw [evenCuspTheta0QSeries_coeff_zero, map_one]
    rwa [hc] at ht
  have hϑσ_tend : Tendsto (fun τ ↦ ϑ₀ (σ • τ)) atImInfty (𝓝 1) :=
    hϑ_tend.comp (tendsto_atImInfty_borel hσ)
  obtain ⟨s_sign, L₂, hθ_sq, hdet_ex⟩ := evenCusp_minor_det_exact U.G c hγ'
  have hθ_ne_of_ϑ {τ : HilbertHalfSpace F} (hϑ : ϑ₀ τ ≠ 0) :
      rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • τ) 0 0 ≠ 0 := fun h0 ↦ by
    have := hθ_sq τ; rw [h0, zero_pow two_ne_zero, mul_zero] at this
    exact (mul_ne_zero L₂.ne_zero (pow_ne_zero 2 hϑ)) this.symm
  have hrel (m) {τ : HilbertHalfSpace F} (hϑ : ϑ₀ τ ≠ 0) :
      (L₂ : ℂ) * (ϑ₀ τ) ^ 2 * thetaMinorAnalyticFn U.G c γ' m τ = rmSlash1MinorFn U.G c γ' m τ := by
    rw [← hθ_sq τ]; dsimp only [thetaMinorAnalyticFn, rmSlash1MinorFn]
    have h1 : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • τ) 0 0 ^ 2 *
        (rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • τ) 0 0)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hθ_ne_of_ϑ hϑ), one_pow]
    linear_combination automorphyFactor 1 γ' τ * (RMChartMinorCtx.rmCoordSign F : ℂ) *
      Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • τ) (m l) z /
          rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (γ' • τ) 0 z) 0
          (Pi.single (rmPlaceEquiv F i) 1)) * h1
  have hϑ_ne_ev : ∀ᶠ τ in atImInfty, ϑ₀ τ ≠ 0 ∧ ϑ₀ (σ • τ) ≠ 0 :=
    (hϑ_tend.eventually_ne one_ne_zero).and (hϑσ_tend.eventually_ne one_ne_zero)
  obtain ⟨Y₀, hY₀, hY₀_ne⟩ := exists_tube_of_eventually_atImInfty hϑ_ne_ev
  let _ : CharZero U.G.OGlob := U.G.charZero_OGlob
  obtain ⟨i₃, μ, hμ_ne⟩ := exists_evenCuspMinor_det_not_mem U.G c hγ' (I := ⊥) fun z hz ↦ by
    rw [Int.cast_eq_zero.mp (Ideal.mem_bot.mp hz)]; exact dvd_zero _
  let a_fn (τ : HilbertHalfSpace F) : ℂ :=
    (fracIdealBasisEmbMatrix (evenCuspDerivIdeal P c γ')).det⁻¹ *
      Matrix.det (Matrix.of fun i l ↦ evenCuspDerivFn U.G c hγ' (i₃ l) (rmPlaceEquiv F i) τ)
  have ha_conv := isConvergentQSeries_evenCuspMinorMat_det U.G c hγ' i₃
  have ha_nz : ∃ z₃ ∈ halfSpaceSet F, a_fn (fun w ↦ UpperHalfPlane.ofComplex (z₃ w)) ≠ 0 := by
    by_contra! hall
    have h0 : TateCuspData.mapFormalQSeries U.G.ιO (evenCuspMinorMat U.G c hγ' i₃).det = 0 :=
      qSeries_eq_of_eval_on_tube (Y₀ := 0) le_rfl (f := fun _ ↦ 0)
        (fun τ hτ ↦ by
          have hc : QSeriesEvalP3 _ τ (a_fn τ) := ha_conv τ
          have hz : a_fn τ = 0 := by simpa only [ofComplex_coe_fun τ] using hall (fun w ↦ (τ w : ℂ)) hτ
          rwa [hz] at hc)
        (fun τ _ ↦ by
          have hc := isConvergentQSeries_constHom (M := evenCuspQLat U.G c γ') (0 : ℂ) τ
          rwa [map_zero] at hc)
    have hc0 : U.G.ιO ((evenCuspMinorMat U.G c hγ' i₃).det.coeff μ) = 0 :=
      congrArg (fun q ↦ q.coeff μ) h0
    exact hμ_ne (Ideal.mem_bot.mpr (U.G.hιO (hc0.trans (map_zero _).symm)))
  let B := (exists_birational_open_finiteToAbelian U c).some
  obtain ⟨φ, hφ⟩ := exists_fracHomℂ_extendsιO U
  let φO : U.S.OUnr →+* ℂ := complexBaseHom U.S.OUnr φ
  obtain ⟨hM1_m, hM1_a, hM1_s⟩ := mobius_map_diff hγ'.1
  obtain ⟨hM2_m, hM2_a, hM2_s⟩ := mobius_map_diff (mul_mem hγ'.1 hσ.1)
  obtain ⟨hMσ_m, hMσ_a, hMσ_s⟩ := mobius_map_diff hσ.1
  dsimp only at hM1_s hM2_s hMσ_s
  let H₁ (z : InfinitePlace F → ℂ) : ℂ := B.H_bir fun w ↦ UpperHalfPlane.num (toGLReal w γ') (z w) / UpperHalfPlane.denom (toGLReal w γ') (z w)
  let H₂ (z : InfinitePlace F → ℂ) : ℂ := B.H_bir fun w ↦ UpperHalfPlane.num (toGLReal w (γ' * σ)) (z w) / UpperHalfPlane.denom (toGLReal w (γ' * σ)) (z w)
  let H₃ (z : InfinitePlace F → ℂ) : ℂ := a_fn (fun w ↦ UpperHalfPlane.ofComplex (z w))
  have hH₁_d : DifferentiableOn ℂ H₁ (halfSpaceSet F) := fun z hz ↦ ((B.hH_an _ (hM1_m hz)).comp (hM1_a z hz)).differentiableAt.differentiableWithinAt
  have hH₂_d : DifferentiableOn ℂ H₂ (halfSpaceSet F) := fun z hz ↦ ((B.hH_an _ (hM2_m hz)).comp (hM2_a z hz)).differentiableAt.differentiableWithinAt
  have hH₃_d : DifferentiableOn ℂ H₃ (halfSpaceSet F) := differentiableOn_of_isConvergentQSeries ha_conv
  have hH₁_nz : H₁ (fun w ↦ ((γ'⁻¹ • (U.G.X c).τ₀) w : ℂ)) ≠ 0 := by dsimp only [H₁]; rw [hM1_s, ← gl2_mul_smul, mul_inv_cancel, one_smul]; exact B.hH_τ₀
  have hH₂_nz : H₂ (fun w ↦ (((γ' * σ)⁻¹ • (U.G.X c).τ₀) w : ℂ)) ≠ 0 := by dsimp only [H₂]; rw [hM2_s, ← gl2_mul_smul, mul_inv_cancel, one_smul]; exact B.hH_τ₀
  obtain ⟨z₃, hz₃, hH₃_nz⟩ := ha_nz
  let N := unramifiedHodgeThetaExp hg U c; have hN : 0 < N := unramifiedHodgeThetaExp_pos hg U c
  let ϑC (z : InfinitePlace F → ℂ) : ℂ := ϑ₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))
  let Mσ (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ := UpperHalfPlane.num (toGLReal w σ) (z w) / UpperHalfPlane.denom (toGLReal w σ) (z w)
  have hϑC_d : DifferentiableOn ℂ ϑC (halfSpaceSet F) := differentiableOn_of_isConvergentQSeries hϑ_conv
  have hϑσC_d : DifferentiableOn ℂ (fun z ↦ ϑC (Mσ z)) (halfSpaceSet F) := hϑC_d.comp (fun z hz ↦ (hMσ_a z hz).differentiableAt.differentiableWithinAt) hMσ_m
  let G (z : InfinitePlace F → ℂ) : ℂ := (ϑC (Mσ z) ^ 2) ^ N - (ϑC z ^ 2) ^ N
  have hG_d : DifferentiableOn ℂ G (cuspTubeSet F Y₀) := (((hϑσC_d.pow 2).pow N).sub ((hϑC_d.pow 2).pow N)).mono (cuspTubeSet_subset_halfSpaceSet hY₀)
  have hMσ_of (τ : HilbertHalfSpace F) : (fun w ↦ UpperHalfPlane.ofComplex (Mσ (fun v ↦ (τ v : ℂ)) w)) = σ • τ :=
    funext fun w ↦ by dsimp only [Mσ]; rw [congrFun (hMσ_s τ) w]; exact UpperHalfPlane.ofComplex_apply_of_im_pos ((σ • τ) w).im_pos
  have hvan (z : InfinitePlace F → ℂ) (hz : z ∈ cuspTubeSet F Y₀)
      (h1 : H₁ z ≠ 0) (h2 : H₂ z ≠ 0) (h3 : H₃ z ≠ 0) : G z = 0 := by
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hcoe : (fun w ↦ (τ w : ℂ)) = z := funext fun w ↦
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w)))
    obtain ⟨hϑτ, hϑστ⟩ := hY₀_ne τ fun w ↦ by
      change Y₀ < (τ w : ℂ).im; rw [congrFun hcoe w]; exact hz w
    have hMσ_eq : (fun w ↦ UpperHalfPlane.ofComplex (Mσ z w)) = σ • τ := by rw [← hcoe]; exact hMσ_of τ
    have hb1 : B.H_bir (fun w ↦ ((γ' • τ) w : ℂ)) ≠ 0 := by rw [← hM1_s τ]; simpa only [H₁, ← hcoe] using h1
    have hb2 : B.H_bir (fun w ↦ ((γ' • (σ • τ)) w : ℂ)) ≠ 0 := by
      rw [← gl2_mul_smul, ← hM2_s τ]; simpa only [H₂, ← hcoe] using h2
    have hfp : (thetaMinorAnalyticFn U.G c γ' i₃ (σ • τ)) ^ N =
        (thetaMinorAnalyticFn U.G c γ' i₃ τ) ^ N := by
      simpa only [thetaMinorAnalyticFn, one_smul] using
        thetaMinor_pow_eq_of_etaU_eq hg U c B φO hφ i₃ (hη_inv τ)
          (hθ_ne_of_ϑ hϑστ) (hθ_ne_of_ϑ hϑτ) hb2 hb1
    have hh_ne : rmSlash1MinorFn U.G c γ' i₃ τ ≠ 0 := fun hh0 ↦ by
      have hd := hdet_ex i₃ τ hϑτ
      change ϑ₀ τ ^ _ * rmSlash1MinorFn U.G c γ' i₃ τ = evenCuspDlogConst P c γ' s_sign * a_fn τ at hd
      rw [hh0, mul_zero] at hd
      exact (mul_ne_zero (evenCuspDlogConst_ne_zero P c γ' s_sign) h3) hd.symm
    have hf_ne : thetaMinorAnalyticFn U.G c γ' i₃ τ ≠ 0 := fun hf0 ↦
      hh_ne (by rw [← hrel i₃ hϑτ, hf0, mul_zero])
    have hpow_eq : ((L₂ : ℂ) * (ϑ₀ (σ • τ)) ^ 2) ^ N * (thetaMinorAnalyticFn U.G c γ' i₃ (σ • τ)) ^ N =
        ((L₂ : ℂ) * (ϑ₀ τ) ^ 2) ^ N * (thetaMinorAnalyticFn U.G c γ' i₃ τ) ^ N := by
      rw [← mul_pow, ← mul_pow, hrel i₃ hϑστ, hrel i₃ hϑτ,
        hh_inv i₃ τ (hθ_ne_of_ϑ hϑτ) (hθ_ne_of_ϑ hϑστ)]
    rw [hfp] at hpow_eq
    have hLϑ := mul_right_cancel₀ (pow_ne_zero N hf_ne) hpow_eq
    rw [mul_pow, mul_pow] at hLϑ
    have hϑN := mul_left_cancel₀ (pow_ne_zero N L₂.ne_zero) hLϑ
    change (ϑ₀ (fun w ↦ UpperHalfPlane.ofComplex (Mσ z w)) ^ 2) ^ N - (ϑ₀ τ ^ 2) ^ N = 0
    rw [hMσ_eq, hϑN, sub_self]
  have hstep1 : ∀ z ∈ cuspTubeSet F Y₀, H₂ z * (H₃ z * G z) = 0 :=
    eqOn_tube_of_ne_zero_differentiableOn hY₀ hH₁_d (fun w ↦ (γ'⁻¹ • (U.G.X c).τ₀) w |>.im_pos) hH₁_nz
      ((hH₂_d.mono (cuspTubeSet_subset_halfSpaceSet hY₀)).mul
        ((hH₃_d.mono (cuspTubeSet_subset_halfSpaceSet hY₀)).mul hG_d))
      fun z hz h1 ↦ by
        by_cases h2 : H₂ z = 0; · simp [h2]
        by_cases h3 : H₃ z = 0; · simp [h3]
        simp [hvan z hz h1 h2 h3]
  have hstep2 : ∀ z ∈ cuspTubeSet F Y₀, H₃ z * G z = 0 :=
    eqOn_tube_of_ne_zero_differentiableOn hY₀ hH₂_d (fun w ↦ ((γ' * σ)⁻¹ • (U.G.X c).τ₀) w |>.im_pos) hH₂_nz
      ((hH₃_d.mono (cuspTubeSet_subset_halfSpaceSet hY₀)).mul hG_d)
      fun z hz h2 ↦ (mul_eq_zero.mp (hstep1 z hz)).resolve_left h2
  have hstep3 : ∀ z ∈ cuspTubeSet F Y₀, G z = 0 :=
    eqOn_tube_of_ne_zero_differentiableOn hY₀ hH₃_d hz₃ hH₃_nz hG_d
      fun z hz h3 ↦ (mul_eq_zero.mp (hstep2 z hz)).resolve_left h3
  have hG_ev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, (ϑ₀ (σ • τ) ^ 2) ^ N = (ϑ₀ τ ^ 2) ^ N := by
    have htube_ev : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, ∀ w, Y₀ < (τ w).im :=
      Filter.eventually_all.mpr fun w ↦ (Filter.tendsto_pi.mp (Filter.tendsto_comap :
        Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty _) w).eventually (Ioi_mem_atTop Y₀)
    filter_upwards [htube_ev] with τ hτ
    have h0 := sub_eq_zero.mp (hstep3 (fun w ↦ (τ w : ℂ)) hτ)
    dsimp only [ϑC] at h0; rwa [hMσ_of τ, ofComplex_coe_fun τ] at h0
  let R (τ : HilbertHalfSpace F) : ℂ := ϑ₀ (σ • τ) ^ 2 / ϑ₀ τ ^ 2
  have hR_pow : ∀ᶠ τ in atImInfty, (R τ) ^ N = 1 := by
    filter_upwards [hG_ev, hϑ_ne_ev] with τ hG ⟨hϑτ, _⟩
    dsimp only [R]; rw [div_pow, hG, div_self (pow_ne_zero N (pow_ne_zero 2 hϑτ))]
  have hR_tend : Tendsto R atImInfty (𝓝 1) := by simpa only [R, Pi.div_def, one_pow, _root_.div_one] using (hϑσ_tend.pow 2).div (hϑ_tend.pow 2) (by norm_num)
  have hϑ2_eq : ∀ᶠ τ in atImInfty, ϑ₀ (σ • τ) ^ 2 = ϑ₀ τ ^ 2 := by
    filter_upwards [eventually_eq_one_of_pow_eq_one_and_tendsto hN hR_pow hR_tend, hϑ_ne_ev] with τ hR ⟨hϑτ, _⟩
    exact (div_eq_one_iff_eq (pow_ne_zero 2 hϑτ)).mp hR
  refine ⟨hϑ2_eq, fun m ↦ ?_⟩
  filter_upwards [hϑ2_eq, hϑ_ne_ev] with τ hsq ⟨hϑτ, hϑστ⟩
  apply mul_left_cancel₀ (mul_ne_zero L₂.ne_zero (pow_ne_zero 2 hϑτ))
  calc (L₂ : ℂ) * ϑ₀ τ ^ 2 * thetaMinorAnalyticFn U.G c γ' m (σ • τ)
      = (L₂ : ℂ) * ϑ₀ (σ • τ) ^ 2 * thetaMinorAnalyticFn U.G c γ' m (σ • τ) := by rw [hsq]
    _ = rmSlash1MinorFn U.G c γ' m (σ • τ) := hrel m hϑστ
    _ = rmSlash1MinorFn U.G c γ' m τ := hh_inv m τ (hθ_ne_of_ϑ hϑτ) (hθ_ne_of_ϑ hϑστ)
    _ = (L₂ : ℂ) * ϑ₀ τ ^ 2 * thetaMinorAnalyticFn U.G c γ' m τ := (hrel m hϑτ).symm

/-- Extract `GenOrbitChartCompat` for orbit `q` directly from an `OrbitChartQExpSpec`. -/
def genOrbitChartCompat_of_spec {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {pkg : PrimeToPCuspPackage F p 𝔫}
    {chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx pkg q))}
    (spec : OrbitChartQExpSpec U 𝔫 pkg chartOrb) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    GenOrbitChartCompat U 𝔫 (orbIdx pkg q) (chartOrb q) :=
  ⟨spec.g_q q, spec.hg_q_gl2 q, spec.cp_q q, spec.td_q q, spec.hM q, spec.hφ q⟩

/-- Full `stabUnitGroup` and unipotent-`pkg.Γ_stab` invariance of `evenCuspTheta0Fn ^ 2`,
`rmSlash1MinorFn`, and `thetaMinorAnalyticFn` at any even cusp factor `k`. -/
theorem stab_evenCusp_full_inv (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hγ' : IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
      (E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * C.g_q))) :
    let c₀ := orbitBaseClass 𝔫 o; let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q)
    (∀ {u : (𝓞 F)ˣ}, u ∈ stabUnitGroup pkg.Γ_stab →
      ∀ (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)),
        (∀ᶠ τ in atImInfty, (evenCuspTheta0Fn U.G c_k hγ' (scaleUnitTau u hu τ)) ^ 2 =
          (evenCuspTheta0Fn U.G c_k hγ' τ) ^ 2) ∧
        (∀ m, ∀ᶠ τ in atImInfty, thetaMinorAnalyticFn U.G c_k γ' m (scaleUnitTau u hu τ) =
          thetaMinorAnalyticFn U.G c_k γ' m τ)) ∧
    (∀ γ ∈ pkg.Γ_stab, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
      let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1
      (∀ᶠ τ in atImInfty, (evenCuspTheta0Fn U.G c_k hγ' (E12 b • τ)) ^ 2 =
        (evenCuspTheta0Fn U.G c_k hγ' τ) ^ 2) ∧
      (∀ m, ∀ᶠ τ in atImInfty, thetaMinorAnalyticFn U.G c_k γ' m (E12 b • τ) =
        thetaMinorAnalyticFn U.G c_k γ' m τ)) := by
  refine ⟨fun {u} hu_mem hu ↦ ?_, fun γ hγ h10 h00 ↦ ?_⟩
  · obtain ⟨u_k, huk_sq, -, hσ, hη, hh⟩ := stab_unit_borel_inv hsqf pkg k hu_mem
    obtain ⟨h1, h2⟩ := evenCusp_theta0Sq_and_minor_inv_of_borel hg U _ hγ' hσ hη hh
    have hsc : ∀ τ, diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k⁻¹) • τ = scaleUnitTau u hu τ := by
      subst huk_sq; exact diag_unit_inv_smul_eq_scaleUnitTau u_k hu
    exact ⟨by simpa only [hsc] using h1, fun m ↦ by simpa only [hsc] using h2 m⟩
  · obtain ⟨hσ, hη, hh⟩ := stab_unip_borel_inv pkg k hγ h10 h00
    exact evenCusp_theta0Sq_and_minor_inv_of_borel hg U _ hγ' hσ hη hh

/-- Unconditional discharge of `OptionCMinorUnitInvSpec` under `hg : 2 ≤ [F : ℚ]` and
`hsqf : PrimeToPSquarefreeProp F p 𝔫`. -/
theorem optionCMinorUnitInvSpec_of_spec (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg) (spec : OrbitChartQExpSpec U 𝔫 pkg I.chartOrb) :
    OptionCMinorUnitInvSpec hsqf I spec := by
  dsimp only [OptionCMinorUnitInvSpec]; intro c
  let C := genOrbitChartCompat_of_spec spec ⟦c⟧
  obtain ⟨φ, hφ⟩ := exists_fracHomℂ_extendsιO U
  obtain ⟨spkg⟩ := exists_genFormalChartSiegelPkg hg U 𝔫 (orbIdx pkg ⟦c⟧) (I.chartOrb ⟦c⟧) C φ hφ
  let o := orbIdx pkg ⟦c⟧; let j_c := chooseEvenFactor hsqf I spec c
  let k_ev := (j_c.1 * yTrueActElem U.G 𝔫 (cuspStepG U 𝔫 c) o (compQ pkg ⟦c⟧), j_c.2)
  have hγ' := isEvenCuspMat_E12_mul (chooseEvenFactor_isEven hsqf I spec c)
    (hm_shift_mem_two_period U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j_c.2) (C.cp.hm_shift k_ev))
  intro u m
  exact ((stab_evenCusp_full_inv hg hsqf spkg k_ev hγ').1
    (chart_U_le_stabUnitGroup spkg u.2) ((I.chartOrb ⟦c⟧).hU u.2)).2 m

end StabInv

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
