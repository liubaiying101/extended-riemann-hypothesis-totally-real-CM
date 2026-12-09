module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorCrossRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorTubeQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.Spec
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherRelHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatMinorRatio
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorDVR
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# General-Cusp `O_unr`-Integral Theta Minor Family and `hunit₃`

Combines `exists_minor_tube_qSeries`, `exists_localPowCoord_unr`, `exists_const_kConstRatioUnr`,
`exists_integral_dvr_of_pow_and_cyclotomic_ratio`, `exists_minor_cross_rel_qSeries`,
`propagate_and_normalize_dvr_family`, and `smulUnit_eq_self_of_eval_inv` to produce
`(C_minor, h_T, i₃)` with `hunit₃` and `h_minor_eval` (for `u_norm = 1`) at any even cusp.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section GeneralMinor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Main general-cusp minor builder: constructs `(C_minor, h_T, i₃)` with `hunit₃` and
`h_minor_eval` (for `u_norm = 1`) from `hq_eval_unr`, `hq_eval_Y`, `hL_eq : L = fullLat M_hi`, and
`hU_minor`. -/
theorem exists_general_cusp_minor_data (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    (cp : OrbitCuspParams U.G 𝔫 c₀ g) (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U (orbitClass 𝔫 c₀ k.2))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    (hL_eq : L = fullLat M_hi)
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ) (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν)
    (φ_unr : O_unr →+* ℂ) (hφ_inj : Function.Injective φ_unr)
    (φ_O : U.S.OUnr →+* ℂ) (hφ_O : φ_O.comp U.S.toUnr = U.G.ιO)
    (B : BirationalFiniteToAbelianData U (orbitClass 𝔫 c₀ k.2))
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X (orbitClass 𝔫 c₀ k.2)).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X (orbitClass 𝔫 c₀ k.2)) ι_f) (hm₀ : ctx.m₀ = 0)
    (ι_unr : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ unramifiedCurve U (orbitClass 𝔫 c₀ k.2))
    (hfac : ι_unr ≫ unramifiedToUab U (orbitClass 𝔫 c₀ k.2) = ι_f)
    (qExp_unr : Γ(unramifiedCurve U (orbitClass 𝔫 c₀ k.2),
        unramifiedToUab U (orbitClass 𝔫 c₀ k.2) ⁻¹ᵁ rmThetaOpen (U.G.X (orbitClass 𝔫 c₀ k.2)) ctx.m₀) →+*
      FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
    (hq_pull_unr : ∀ a, (ι_unr.appLE _ ⊤ (by
        rw [show ι_unr ⁻¹ᵁ _ = ι_f ⁻¹ᵁ _ by rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ _) hfac]
        exact ctx.htop_Dθ)).hom a =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (qExp_unr a))
    (hq_eval_unr : ∀ a, ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      ∀ (hτ_bir : B.H_bir (fun w ↦ (((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ) w : ℂ)) ≠ 0),
        ∃ _hτ : New.LandsIn ((U.G.X (orbitClass 𝔫 c₀ k.2)).ηU
            ((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ))
            (rmThetaOpen (U.G.X (orbitClass 𝔫 c₀ k.2)) ctx.m₀),
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (qExp_unr a).1.1) τ
            (ofSection a (.of ℂ) (liftComplexPtBir U (orbitClass 𝔫 c₀ k.2) B φ_O hφ_O
              ((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ) hτ_bir)))
    {Y : Scheme.{0}} {W_Y U_Y : Y.Opens} (hW_Y : IsAffineOpen W_Y)
    (p_ab : U_Y.toScheme ⟶ (U.G.X (orbitClass 𝔫 c₀ k.2)).U_ab.toScheme)
    (ι_Y : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ U_Y.toScheme)
    (hι_Y : ι_Y ≫ p_ab = ι_f) (hι_WY : New.LandsIn (ι_Y ≫ U_Y.ι) W_Y)
    (qExp_Y : Γ(Y, W_Y) →+* FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
    (hq_pull_Y : ∀ f : Γ(Y, W_Y),
      ((ι_Y ≫ U_Y.ι).appLE W_Y ⊤ ((landsIn_iff_preimage_eq_top_gen _ _).mp hι_WY).ge).hom f =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (qExp_Y f))
    (q_Y : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_Y.toScheme))
    (hq_ab : ∀ τ, q_Y τ ≫ p_ab =
      (U.G.X (orbitClass 𝔫 c₀ k.2)).ηU ((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ))
    (hq_eval_Y : ∀ f : Γ(Y, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn (q_Y τ ≫ U_Y.ι) W_Y ∧
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (qExp_Y f).1.1) τ
          (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)))
    (hlands : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn ((U.G.X (orbitClass 𝔫 c₀ k.2)).ηU
        ((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ))
        (rmThetaOpen (U.G.X (orbitClass 𝔫 c₀ k.2)) 0))
    (hU_minor : MinorUnitInvProp U.G (orbitClass 𝔫 c₀ k.2)
      (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) U_grp hU) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)
    let T := FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
    let I := FormalRingQ0Lat.augIdeal O_unr
    ∃ (C_minor : ℂˣ) (h_T : (Fin (Module.finrank ℚ F) → OrbitT U.G c_k) → T)
      (i₃ : Fin (Module.finrank ℚ F) → OrbitT U.G c_k),
      (⟨specialFiberPointOfDVR L M_hi hL_hi U_grp hU hUL O_unr ϖ hϖ,
          specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos⟩ :
        (formalPunctured T I).toScheme) ∈
        (formalPunctured T I).toScheme.basicOpen (puncturedFun T I (h_T i₃)) ∧
      ∀ m : Fin (Module.finrank ℚ F) → OrbitT U.G c_k,
        ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (h_T m).1.1) τ
            ((C_minor : ℂ)⁻¹ * thetaMinorAnalyticFn U.G c_k γ' m τ) := by
  intro c_k γ' T I
  let X := U.G.X c_k
  let N := unramifiedHodgeThetaExp hg U c_k
  have hN : 0 < N := unramifiedHodgeThetaExp_pos hg U c_k
  let : IsDomain T := isDomain_formalRingQ0Lat
  let : IsDomain (FormalQSeries F M_hi ℂ) := isDomain_formalQSeries
  obtain ⟨c_koe, hc_koe⟩ := exists_const_kConstRatioUnr hg U c_k B φ_O hφ_O
  choose g_m hg_scheme hg_complex using
    fun m : Fin (Module.finrank ℚ F) → OrbitT U.G c_k ↦
      exists_localPowCoord_unr hg U c_k ι_unr hfac ctx m
  have hg_pow_ev (m : Fin (Module.finrank ℚ F) → OrbitT U.G c_k) :
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        B.H_bir (fun w ↦ ((γ' • τ) w : ℂ)) ≠ 0 →
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (qExp_unr (g_m m)).1.1) τ
          ((c_koe : ℂ) * (thetaMinorAnalyticFn U.G c_k γ' m τ) ^ N) := by
    filter_upwards [hq_eval_unr (g_m m)] with τ hτ_ev hbir
    obtain ⟨hτ_L, hq_g⟩ := hτ_ev hbir
    let q_u := liftComplexPtBir U c_k B φ_O hφ_O (γ' • τ) hbir
    have hloc := hg_complex m (γ' • τ) hτ_L q_u
      (liftComplexPtBir_comp_uab U c_k B φ_O hφ_O _ hbir)
    have hkr := kConstRatioUnrAt_eq_of_bir_const hg U c_k B φ_O hφ_O c_koe hc_koe (γ' • τ) hbir
    have hgl := hodgeLinePowComplexEval_gluedLocalMinor X ctx.m₀ m (γ' • τ) hτ_L
    have hθ_ne := thetaCoord_ne_zero_of_landsIn_rmThetaOpen X ctx.m₀ hτ_L
    dsimp only at hloc hgl
    rw [hkr, hgl] at hloc
    simp only [hm₀] at hloc hθ_ne
    have hval : ofSection (g_m m) (.of ℂ) q_u =
        (c_koe : ℂ) * (thetaMinorAnalyticFn U.G c_k γ' m τ) ^ N := by
      dsimp only [thetaMinorAnalyticFn]
      apply mul_right_cancel₀ (pow_ne_zero (2 * N) hθ_ne)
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
  choose f c_b N₀ D₀ hD₀_ne hN₀_mem hD₀_mem hrat hpow hf_ev using fun m ↦
    exists_minor_tube_qSeries hg_gl2 cp k hM B m hN c_koe
      (TateCuspData.mapFormalQSeries φ_unr (qExp_unr (g_m m)).1.1) hlands (hg_pow_ev m)
  have h_mem := specialFiberPointOfDVR_mem_formalPunctured ϖ hϖ hL_pos
    (M_hi := M_hi) (hL_hi := hL_hi) (U := U_grp) (hU := hU) (hUL := hUL)
  let η : (formalPunctured T I).toScheme := ⟨_, h_mem⟩
  obtain ⟨i₂, hgen₂⟩ := exists_gluedGlobalMinor_nonvanishing_at_point ctx η
  have hfi₂_ne : f i₂ ≠ 0 := by
    intro hf0
    have h1 := hpow i₂
    rw [hf0, zero_pow hN.ne'] at h1
    have hc_ne : FormalQSeries.constHom (M := M_hi) ((c_koe : ℂ)⁻¹) ≠ 0 := fun hc ↦
      inv_ne_zero c_koe.ne_zero
        ((ite_eq_left rfl : (FormalQSeries.constHom (M := M_hi) ((c_koe : ℂ)⁻¹)).coeff
            (PosSupport.zero M_hi) = (c_koe : ℂ)⁻¹).symm.trans
          (congrArg (fun q ↦ q.coeff (PosSupport.zero M_hi)) hc))
    have hmap0 : TateCuspData.mapFormalQSeries φ_unr (qExp_unr (g_m i₂)).1.1 = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hc_ne
    have hq0 : qExp_unr (g_m i₂) = 0 :=
      Subtype.ext (Subtype.ext (mapFormalQSeries_injective_optc hφ_inj (hmap0.trans (map_zero _).symm)))
    have h_e2_η : η ∈ (formalPunctured T I).toScheme.basicOpen
        ((ι_unr.appLE _ ⊤ (by
          rw [show ι_unr ⁻¹ᵁ _ = ι_f ⁻¹ᵁ _ by
            rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ _) hfac]
          exact ctx.htop_Dθ)).hom (g_m i₂)) := by
      have hg' := hgen₂
      rw [← Scheme.Modules.nonvanishingLocus_tensorPowSection (ctx.globalMinor i₂) hN,
        ← Scheme.Modules.nonvanishingLocus_hom_app
          (formalHodgePowTriv_of_unramified_thetaCtx hg U c_k ι_unr hfac ctx)] at hg'
      erw [Scheme.Modules.nonvanishingLocus_unit] at hg'
      rwa [← hg_scheme i₂]
    rw [hq_pull_unr (g_m i₂), hq0, puncturedFun, map_zero, map_zero, Scheme.basicOpen_zero] at h_e2_η
    exact h_e2_η
  obtain ⟨C₀, h₀, hh₀_ne, hfi₂_eq⟩ := exists_integral_dvr_of_pow_and_cyclotomic_ratio
    φ_unr hφ_inj cp.hD_pos hfi₂_ne hN (hpow i₂) (hD₀_ne i₂) (hN₀_mem i₂) (hD₀_mem i₂) (hrat i₂)
  have hrel (m) := exists_minor_cross_rel_qSeries U.G c_k φ_unr hφ_inj γ' ctx hm₀ hW_Y p_ab ι_Y
    hι_Y hι_WY qExp_Y hq_pull_Y q_Y hq_ab hq_eval_Y hlands f hf_ev η i₂ hgen₂ m
  obtain ⟨C_minor, h_ser, i₃, μ₃, hμ₃, hf_eq⟩ := propagate_and_normalize_dvr_family
    ϖ hϖ φ_unr hφ_inj f hh₀_ne hfi₂_eq hN (fun m ↦ (qExp_unr (g_m m)).1.1) hpow hrel
  let h_T (m : Fin (Module.finrank ℚ F) → OrbitT U.G c_k) : T :=
    ⟨⟨h_ser m, fun u ↦ smulUnit_eq_self_of_const_mul_map hφ_inj (hf_eq m)
        (smulUnit_eq_self_of_eval_inv u.1 (hU u.2) (hf_ev m) (hU_minor u m))⟩,
     fun ν hν ↦ absurd (show ν.1 ∈ L by rw [hL_eq]; exact ν.2.1) hν⟩
  refine ⟨C_minor, h_T, i₃,
    mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem I ϖ hϖ h_mem (h_T i₃) ⟨μ₃, hμ₃⟩,
    fun m ↦ ?_⟩
  have hmap_eq : TateCuspData.mapFormalQSeries φ_unr (h_T m).1.1 =
      FormalQSeries.constHom ((C_minor : ℂ)⁻¹) * f m := by
    rw [hf_eq m, ← mul_assoc, ← map_mul, inv_mul_cancel₀ C_minor.ne_zero, map_one, one_mul]
  filter_upwards [hf_ev m] with τ hτ
  rw [hmap_eq]; exact qSeriesEvalP3_constHom_mul_p3 ((C_minor : ℂ)⁻¹) hτ

end GeneralMinor

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
