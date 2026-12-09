module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.DualBasisDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameGoingDown
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Unramified Standard-`∞` Koecher Unit (`TameKoecherUnit`)

Proves `exists_koecherUnit_std`: on `unramifiedCurve U c`, the Koecher constant relating the
`q`-expansion of any local theta-minor coordinate `g_m` (`exists_localPowCoord_unr`) to the
normalized Jacobian determinant `rmThetaRatioJacDet` is a unit `u₀ ∈ U.S.OUnrˣ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section KoecherUnit

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma kConstRatioUnrAt_eq_of_spec (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (τ : HilbertHalfSpace F)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) (c₀ : ℂ)
    (hc₀ :
      let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
      let e_unr := unramifiedPullbackHodgeThetaIso hg U c
      let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr hq_ab ≪≫
        (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
        (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr hq_ab).symm
      letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
          (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
        Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
      iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
          (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) =
        c₀ • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
          (rmThetaNull_isHomogeneousCoords X τ) (2 * N)) :
    kConstRatioUnrAt hg U c q_unr τ hq_ab = c₀ := by
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback ((U.G.X c).ηU τ)).obj
      (TauCeti.tensorPow (rmThetaNullLine (U.G.X c)) (2 * unramifiedHodgeThetaExp hg U c))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  have hsub := sub_eq_zero.mpr ((kConstRatioUnrAt_spec hg U c q_unr τ hq_ab).symm.trans hc₀)
  rw [← sub_smul] at hsub
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (thetaNullCanPowSection_ne_zero _ _ _ _))

private lemma tame_minor_qSeries_eq_complex (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (c₀ : ℂˣ)
    (hc₀ : ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
      kConstRatioUnrAt hg U c (liftComplexPtBir U c B φO hφO τ hτ) τ
        (liftComplexPtBir_comp_uab U c B φO hφO τ hτ) = (c₀ : ℂ))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (g_m : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0))
    (hg_m : IsMinorCoordAnalytic hg U c m g_m) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let N := unramifiedHodgeThetaExp hg U c
    let g := Module.finrank ℚ F
    let hM := rmThetaQLattice_le_rmLevelTorsionQLattice U c
    let θ₀_tor := formalQSeriesOfLe hM U.S.OUnr
      (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0 (stdZetaO U c))
    let jac_tor := formalQSeriesOfLe hM U.S.OUnr
      (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m (stdZetaO U c))
    let C_minor : ℂ := (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ g *
      (rmThetaDualBasisMatrix (P.t c) (U.G.he c)).det
    TateCuspData.mapFormalQSeries φO
        (tameChartQSeries U hg c ((unramifiedToDZEquiv U hg c).symm g_m) *
          θ₀_tor ^ ((2 + g) * N)) =
      FormalQSeries.constHom ((c₀ : ℂ) * C_minor ^ N) *
        TateCuspData.mapFormalQSeries φO (jac_tor ^ N) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : Fintype (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) := U.G.instFin1 c
  let _ : Fintype (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1))) :=
    U.G.instFin2 c
  let N := unramifiedHodgeThetaExp hg U c
  let g := Module.finrank ℚ F
  let hM := rmThetaQLattice_le_rmLevelTorsionQLattice U c
  let s_m := (unramifiedToDZEquiv U hg c).symm g_m
  let θ₀_tor := formalQSeriesOfLe hM U.S.OUnr
    (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0 (stdZetaO U c))
  let jac_tor := formalQSeriesOfLe hM U.S.OUnr
    (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m (stdZetaO U c))
  let C_minor : ℂ := (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ g *
    (rmThetaDualBasisMatrix (P.t c) (U.G.he c)).det
  let C_tot : ℂ := (c₀ : ℂ) * C_minor ^ N
  let fθ : HilbertHalfSpace F → ℂ := fun τ ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0
  let fJac : HilbertHalfSpace F → ℂ := fun τ ↦
    ∑' ν, (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m
      (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c))).coeff ν * eF ν.1 τ
  have hθ_map : TateCuspData.mapFormalQSeries φO θ₀_tor =
      formalQSeriesOfLe hM ℂ
        (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0
          (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c))) := by
    dsimp only [θ₀_tor]
    rw [mapFormalQSeries_ofLe, rmLevelThetaNullQSeries_map, stdZetaO_map_eq U c φO hφO]
  have hjac_map : TateCuspData.mapFormalQSeries φO jac_tor =
      formalQSeriesOfLe hM ℂ
        (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m
          (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c))) := by
    dsimp only [jac_tor]
    rw [mapFormalQSeries_ofLe, rmThetaRawJacDet_map, stdZetaO_map_eq U c φO hφO]
  have hθ_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries φO θ₀_tor) fθ := by
    rw [hθ_map]
    exact OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM (isConvergentQSeries_rmLevelThetaNull_zero U c)
  have hjac_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries φO jac_tor) fJac := by
    rw [hjac_map]
    exact OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM (isConvergentQSeries_rmThetaRawJacDet_tsum U c m)
  obtain ⟨N_s, D_s, hD_ne, hD_mul, fN, fD, hfN_c, hfD_c, hev_s⟩ :=
    tameChart_cleared_denom_eval U hg c φO hφO B s_m
  let θ_pow := (TateCuspData.mapFormalQSeries φO θ₀_tor) ^ ((2 + g) * N)
  let jac_pow := (TateCuspData.mapFormalQSeries φO jac_tor) ^ N
  have hθ_pow_c : IsConvergentQSeries θ_pow (fun τ ↦ fθ τ ^ ((2 + g) * N)) :=
    hθ_conv.pow ((2 + g) * N)
  have hjac_pow_c : IsConvergentQSeries jac_pow (fun τ ↦ fJac τ ^ N) := hjac_conv.pow N
  have hmul_alg : D_s * (TateCuspData.mapFormalQSeries φO (tameChartQSeries U hg c s_m) * θ_pow) =
      N_s * θ_pow := by rw [← mul_assoc, hD_mul]
  obtain ⟨τ₀, hH₀, hθ₀, hseg₀⟩ := exists_good_tau_tame U hg c B
  have hz₀ : (fun w ↦ (τ₀ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hH_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)), B.H_bir z ≠ 0 :=
    (B.hH_an _ hz₀).continuousAt.eventually_ne hH₀
  have hθ_cont : ContinuousAt (fun z : InfinitePlace F → ℂ ↦
      fθ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (fun w ↦ (τ₀ w : ℂ)) :=
    ((differentiableOn_of_isConvergentQSeries hθ_conv).differentiableAt
      (isOpen_halfSpaceSet.mem_nhds hz₀)).continuousAt
  have hθ_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      fθ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0 :=
    hθ_cont.eventually_ne (by
      rwa [show (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ from
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos])
  have hseg_nhd := landsIn_segreOpens_nhd (tameGlobalSetupOfSetup U c).C_aug
    (canonYTamePkgCuspData U hg c).dQ.b₀ τ₀ hseg₀
  have hev_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      fD τ * (C_tot * fJac τ ^ N) = fN τ * fθ τ ^ ((2 + g) * N) := by
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀, hH_nhd, hθ_nhd, hseg_nhd] with z hz hHz hθz hsegz
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hz_eq : (fun w ↦ (τ w : ℂ)) = z := funext fun w ↦
      congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w))
    have hHτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0 := hz_eq.symm ▸ hHz
    have hτ_open : New.LandsIn ((U.G.X c).ηU τ) (rmThetaOpen (U.G.X c) 0) :=
      landsIn_rmThetaOpen_of_ne_zero U c τ hθz
    let q_unr := liftComplexPtBir U c B φO hφO τ hHτ
    have hq_ab := liftComplexPtBir_comp_uab U c B φO hφO τ hHτ
    have hq_V' : New.LandsIn q_unr (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0) := fun w hw ↦ by
      change (q_unr ≫ unramifiedToUab U c) w ∈ rmThetaOpen (U.G.X c) 0
      rw [hq_ab]; exact hτ_open hw
    have hgs : PointFn.ofSection g_m (.of ℂ) q_unr =
        PointFn.ofSection s_m (.of ℂ) (q_unr ≫ unramifiedToYTame U c) := by
      have happ : g_m = ((unramifiedToYTame U c).appLE (canonYTameUnrChart U hg c).W
          (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)
          (unramifiedToYTame_preimage_W U hg c).ge).hom s_m :=
        ((unramifiedToDZEquiv U hg c).apply_symm_apply g_m).symm
      conv_lhs => rw [happ]
      exact PointFn.ofSection_appLE (unramifiedToYTame U c)
        (unramifiedToYTame_preimage_W U hg c).ge s_m hq_V'
    have h1 := hg_m τ hτ_open q_unr hq_ab
    rw [hc₀ τ hHτ, hgs] at h1
    have h2 := congrArg (· ^ N) (gluedLocalMinor_complex_eq_dlog (U.G.X c) m τ hτ_open hθz)
    dsimp only at h2
    rw [mul_pow, mul_pow, ← pow_mul] at h2
    have h3 := hev_s τ hHτ hθz hsegz
    have hpow : fθ τ ^ ((2 + g) * N) = fθ τ ^ (2 * N) * fθ τ ^ (g * N) := by
      rw [add_mul, pow_add]
    change fD τ * ((c₀ : ℂ) * C_minor ^ N * fJac τ ^ N) = fN τ * fθ τ ^ ((2 + g) * N)
    rw [hpow, ← h3]
    linear_combination fD τ * (c₀ : ℂ) * h2.symm - fD τ * fθ τ ^ (g * N) * h1
  have heq := (isConvergentQSeries_of_mul_eq_cancel hD_ne hfD_c
    (hasSum_formalQSeries_mul hfN_c hθ_pow_c)
    (hasSum_formalQSeries_mul (isConvergentQSeries_constHom C_tot) hjac_pow_c)
    hmul_alg hev_nhd).1
  change TateCuspData.mapFormalQSeries φO
      (tameChartQSeries U hg c s_m * θ₀_tor ^ ((2 + g) * N)) =
    FormalQSeries.constHom C_tot * TateCuspData.mapFormalQSeries φO (jac_tor ^ N)
  rw [map_mul, map_pow, map_pow]; exact heq

/-- **Standard-`∞` Koecher Unit Theorem**: there is a unit `u₀ ∈ U.S.OUnrˣ` such that for every
minor `m` and local coordinate `g_m` satisfying `IsMinorCoordAnalytic`,
`q(g_m) * θ₀^(2N) = u₀ * ratioJacDet_m^N` in `FormalQSeries F M_tor U.S.OUnr`. -/
theorem exists_koecherUnit_std (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let N := unramifiedHodgeThetaExp hg U c
    let hM := rmThetaQLattice_le_rmLevelTorsionQLattice U c
    let θ₀_tor := formalQSeriesOfLe hM U.S.OUnr
      (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0 (stdZetaO U c))
    ∃ u₀ : U.S.OUnrˣ,
      ∀ (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
        (g_m : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)),
        IsMinorCoordAnalytic hg U c m g_m →
        tameChartQSeries U hg c ((unramifiedToDZEquiv U hg c).symm g_m) * θ₀_tor ^ (2 * N) =
          FormalQSeries.constHom (u₀ : U.S.OUnr) *
            (formalQSeriesOfLe hM U.S.OUnr
              (rmThetaRatioJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m (stdZetaO U c))) ^ N := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let N := unramifiedHodgeThetaExp hg U c
  have hN : 0 < N := unramifiedHodgeThetaExp_pos hg U c
  let g := Module.finrank ℚ F
  let hM := rmThetaQLattice_le_rmLevelTorsionQLattice U c
  let M_tor := rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  let θ₀_tor := formalQSeriesOfLe hM U.S.OUnr
    (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0 (stdZetaO U c))
  let jac_tor (m) := formalQSeriesOfLe hM U.S.OUnr
    (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m (stdZetaO U c))
  obtain ⟨B⟩ := exists_birational_open_finiteToAbelian U c
  obtain ⟨φO, hφO⟩ := exists_oUnr_complex_embedding U
  obtain ⟨c₀, hc₀_spec⟩ := exists_const_kConstRatioUnr hg U c B φO hφO
  have hc₀ : ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
      kConstRatioUnrAt hg U c (liftComplexPtBir U c B φO hφO τ hτ) τ
        (liftComplexPtBir_comp_uab U c B φO hφO τ hτ) = (c₀ : ℂ) :=
    fun τ hτ ↦ kConstRatioUnrAt_eq_of_spec hg U c _ τ _ (c₀ : ℂ) (hc₀_spec τ hτ)
  let C_tot : ℂ := (c₀ : ℂ) * ((RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ g *
    (rmThetaDualBasisMatrix (P.t c) (U.G.he c)).det) ^ N
  let V'_unr := unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0
  let ctx_unr : RMThetaChartCtx (U.G.X c) (V'_unr.ι ≫ unramifiedToUab U c) := ⟨0, fun x _ ↦ x.2⟩
  let r_k : U.S.OUnr →+* ResidueField U.S.OUnr := IsLocalRing.residue U.S.OUnr
  let _ : IsDomain (FormalQSeries F M_tor (ResidueField U.S.OUnr)) := isDomain_formalQSeries
  have hmax_eq : maximalIdeal U.S.OUnr = Ideal.span {stdUniformizer U} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (stdUniformizer_irreducible U)
  have hmem_max : ∀ x : U.S.OUnr, r_k x = 0 ↔ x ∈ maximalIdeal U.S.OUnr := fun x ↦
    RingHom.mem_ker.symm.trans (by rw [IsLocalRing.ker_residue (R := U.S.OUnr)])
  -- Step 1: Use Voronoi minor `i₃` to descend `C_tot` to `u ∈ U.S.OUnr`.
  let i₃ := stdVoronoiMinor U c
  obtain ⟨g₃, -, hg₃_an⟩ := exists_localPowCoord_unr hg U c V'_unr.ι rfl ctx_unr i₃
  have hjac₃_res_ne : TateCuspData.mapFormalQSeries r_k (jac_tor i₃) ≠ 0 := by
    obtain ⟨μ₀, hμ₀⟩ := stdVoronoiMinor_rawJacDet_not_mem_span U c
    intro h0
    apply hμ₀
    have hc := congrArg (fun q : FormalQSeries F M_tor (ResidueField U.S.OUnr) ↦
      q.coeff ⟨μ₀.1, hM μ₀.2.1, μ₀.2.2⟩) h0
    have hcoeff : (jac_tor i₃).coeff ⟨μ₀.1, hM μ₀.2.1, μ₀.2.2⟩ =
        (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) i₃ (stdZetaO U c)).coeff μ₀ := by
      classical exact dite_eq_left μ₀.2.1
    change r_k ((jac_tor i₃).coeff ⟨μ₀.1, hM μ₀.2.1, μ₀.2.2⟩) = 0 at hc
    rw [hcoeff] at hc
    exact hmax_eq ▸ (hmem_max _).mp hc
  have hjac₃_pow_ne : TateCuspData.mapFormalQSeries r_k (jac_tor i₃ ^ N) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero N hjac₃_res_ne
  obtain ⟨μ₃, hμ₃⟩ : ∃ μ₃ : PosSupport M_tor, r_k ((jac_tor i₃ ^ N).coeff μ₃) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hjac₃_pow_ne (FormalQSeries.ext (funext hall))
  have hd₀_unit : IsUnit ((jac_tor i₃ ^ N).coeff μ₃) :=
    IsLocalRing.notMem_maximalIdeal.mp (mt (hmem_max _).mpr hμ₃)
  let n₀ : U.S.OUnr :=
    (tameChartQSeries U hg c ((unramifiedToDZEquiv U hg c).symm g₃) * θ₀_tor ^ ((2 + g) * N)).coeff μ₃
  let u : U.S.OUnr := n₀ * ((hd₀_unit.unit⁻¹ : U.S.OUnrˣ) : U.S.OUnr)
  have hφ_u : φO u = C_tot := by
    have heq₃ := congrArg (fun q : FormalQSeries F M_tor ℂ ↦ q.coeff μ₃)
      (tame_minor_qSeries_eq_complex hg U c B φO hφO c₀ hc₀ i₃ g₃ hg₃_an)
    rw [FormalQSeries.coeff_constHom_mul] at heq₃
    change φO n₀ = C_tot * φO ((jac_tor i₃ ^ N).coeff μ₃) at heq₃
    dsimp only [u]; rw [map_mul, heq₃, mul_assoc, ← map_mul, hd₀_unit.mul_val_inv, map_one, mul_one]
  have hraw_all : ∀ m g_m, IsMinorCoordAnalytic hg U c m g_m →
      tameChartQSeries U hg c ((unramifiedToDZEquiv U hg c).symm g_m) * θ₀_tor ^ ((2 + g) * N) =
        FormalQSeries.constHom u * jac_tor m ^ N := by
    intro m g_m hg_m
    apply mapFormalQSeries_injective (oUnr_hom_injective U φO)
    conv_rhs => rw [map_mul, mapFormalQSeries_constHom_eq, hφ_u]
    exact tame_minor_qSeries_eq_complex hg U c B φO hφO c₀ hc₀ m g_m hg_m
  -- Step 2: Prove `IsUnit u` using the special-fiber generic point `η_ϖ ∈ U_tame_unr` and P4.
  have hθ_unit : IsUnit θ₀_tor :=
    (isUnit_rmLevelThetaNullQSeries_zero (P.t c) (U.G.he c) odd_one (U.G.hr c) (stdZetaO U c)).map
      (formalQSeriesOfLe hM U.S.OUnr)
  let D_Z := canonYTameUnrChart U hg c
  let q_sp : Spec (.of D_Z.T) :=
    specialFiberPointOfDVR D_Z.L D_Z.M_hi D_Z.hL D_Z.U D_Z.hU D_Z.hUL U.S.OUnr
      (stdUniformizer U) (stdUniformizer_irreducible U)
  let y_ϖ : Y_tame_unr U c := D_Z.hW.fromSpec (Spec.map (CommRingCat.ofHom D_Z.φ) q_sp)
  have hy_U : y_ϖ ∈ (unramifiedToYTame U c).opensRange := by
    rw [unramifiedToYTame_opensRange U c]; exact specialFiberImage_mem_U_tame_unr U hg c
  obtain ⟨η_unr, hη_eq⟩ := hy_U
  have hy_W : y_ϖ ∈ D_Z.W := by
    rw [← IsAffineOpen.opensRange_fromSpec D_Z.hW]; exact ⟨_, rfl⟩
  have hη_V' : η_unr ∈ V'_unr := by
    dsimp only [V'_unr]; rw [← unramifiedToYTame_preimage_W U hg c]
    change unramifiedToYTame U c η_unr ∈ D_Z.W; rwa [hη_eq]
  let _ : Finite (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :=
    Fintype.finite (U.G.instFin1 c)
  obtain ⟨i₂, hi₂_nv⟩ := exists_gluedGlobalMinor_nonvanishing_at_point ctx_unr ⟨η_unr, hη_V'⟩
  obtain ⟨g₂, hg₂_alg, hg₂_an⟩ := exists_localPowCoord_unr hg U c V'_unr.ι rfl ctx_unr i₂
  let s₂ : Γ(Y_tame_unr U c, D_Z.W) := (unramifiedToDZEquiv U hg c).symm g₂
  have hy_bo : y_ϖ ∈ (Y_tame_unr U c).basicOpen s₂ := by
    have h1 := hi₂_nv
    let e_V := formalHodgePowTriv_of_unramified_thetaCtx hg U c V'_unr.ι rfl ctx_unr
    rw [← Scheme.Modules.nonvanishingLocus_tensorPowSection (ctx_unr.globalMinor i₂) hN,
      ← Scheme.Modules.nonvanishingLocus_hom_app e_V] at h1
    erw [Scheme.Modules.nonvanishingLocus_unit] at h1
    rw [hg₂_alg] at h1
    have h2 : η_unr ∈ (unramifiedCurve U c).basicOpen g₂ := by
      have hres := V'_unr.toScheme.basicOpen_res (V'_unr.ι.app V'_unr g₂)
        (homOfLE V'_unr.ι_preimage_self.ge).op
      have h1' : (⟨η_unr, hη_V'⟩ : V'_unr.toScheme) ∈
          V'_unr.toScheme.basicOpen
            (V'_unr.toScheme.presheaf.map (homOfLE V'_unr.ι_preimage_self.ge).op
              (V'_unr.ι.app V'_unr g₂)) := h1
      rw [hres, ← V'_unr.ι.preimage_basicOpen g₂] at h1'
      exact h1'.2
    have hg₂_eq : g₂ = ((unramifiedToYTame U c).appLE D_Z.W V'_unr
        (unramifiedToYTame_preimage_W U hg c).ge).hom s₂ :=
      ((unramifiedToDZEquiv U hg c).apply_symm_apply g₂).symm
    rw [hg₂_eq, Scheme.Hom.appLE] at h2
    have h3 := (unramifiedCurve U c).basicOpen_res
      ((unramifiedToYTame U c).app D_Z.W s₂) (homOfLE (unramifiedToYTame_preimage_W U hg c).ge).op
    change η_unr ∈ (unramifiedCurve U c).basicOpen
      ((unramifiedCurve U c).presheaf.map _ ((unramifiedToYTame U c).app D_Z.W s₂)) at h2
    rw [h3, ← (unramifiedToYTame U c).preimage_basicOpen s₂] at h2
    rw [← hη_eq]; exact h2.2
  have hs₂_nmem : D_Z.φ s₂ ∉ q_sp.asIdeal := by
    have hpre : Spec.map (CommRingCat.ofHom D_Z.φ) q_sp ∈
        D_Z.hW.fromSpec ⁻¹ᵁ (Y_tame_unr U c).basicOpen s₂ := hy_bo
    rw [IsAffineOpen.fromSpec_preimage_basicOpen D_Z.hW s₂] at hpre
    exact hpre
  have hq₂_res_ne : TateCuspData.mapFormalQSeries r_k (tameChartQSeries U hg c s₂) ≠ 0 := by
    intro h0; apply hs₂_nmem; rw [specialFiberPointOfDVR_asIdeal]
    refine mem_span_constHom_of_dvd_coeff (stdUniformizer_irreducible U).ne_zero fun ν ↦ ?_
    rw [← Ideal.mem_span_singleton]
    have hc : r_k ((tameChartQSeries U hg c s₂).coeff ν) = 0 :=
      congrArg (fun q : FormalQSeries F M_tor (ResidueField U.S.OUnr) ↦ q.coeff ν) h0
    exact hmax_eq ▸ (hmem_max _).mp hc
  have hθ_res_ne : TateCuspData.mapFormalQSeries r_k (θ₀_tor ^ ((2 + g) * N)) ≠ 0 :=
    ((hθ_unit.pow ((2 + g) * N)).map (TateCuspData.mapFormalQSeries r_k)).ne_zero
  have hu_res_ne : r_k u ≠ 0 := by
    intro hu0
    have hres := congrArg (TateCuspData.mapFormalQSeries r_k) (hraw_all i₂ g₂ hg₂_an)
    rw [map_mul, map_mul, mapFormalQSeries_constHom_eq, hu0, map_zero, zero_mul] at hres
    exact mul_ne_zero hq₂_res_ne hθ_res_ne hres
  have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp (mt (hmem_max _).mpr hu_res_ne)
  -- Step 3: Cancel the unit `θ₀_tor ^ (g * N)` to obtain the `rmThetaRatioJacDet` identity.
  refine ⟨hu_unit.unit, fun m g_m hg_m ↦ ?_⟩
  have hraw := hraw_all m g_m hg_m
  have hjac_eq : jac_tor m = θ₀_tor ^ g * formalQSeriesOfLe hM U.S.OUnr
      (rmThetaRatioJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m (stdZetaO U c)) := by
    dsimp only [jac_tor, θ₀_tor]
    rw [← map_pow, ← map_mul, rmThetaNullZeroUnit_pow_mul_ratio]
  have hpow : θ₀_tor ^ ((2 + g) * N) = θ₀_tor ^ (2 * N) * θ₀_tor ^ (g * N) := by
    rw [add_mul, pow_add]
  rw [hpow, hjac_eq, mul_pow, ← pow_mul] at hraw
  change tameChartQSeries U hg c ((unramifiedToDZEquiv U hg c).symm g_m) * θ₀_tor ^ (2 * N) =
    FormalQSeries.constHom u *
      (formalQSeriesOfLe hM U.S.OUnr
        (rmThetaRatioJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m (stdZetaO U c))) ^ N
  refine (hθ_unit.pow (g * N)).mul_right_cancel ?_
  rw [mul_assoc, hraw, mul_left_comm (FormalQSeries.constHom u), mul_comm (θ₀_tor ^ (g * N))]

end KoecherUnit

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
