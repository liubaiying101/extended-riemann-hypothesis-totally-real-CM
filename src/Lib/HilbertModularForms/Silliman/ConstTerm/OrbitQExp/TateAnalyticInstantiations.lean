module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lift
import Mathlib.Tactic.LinearCombination

/-!
# General-`γ` and Standard-`∞` Instantiations of `TateAnalyticChartCompat` (`TateAnalyticInstantiations`)

1. `oUnr_hom_injective_of_comp`: any `φO : U.S.OUnr →+* ℂ` extending `U.G.ιO` is injective.
2. `generalCusp_qExp_analytic_compat`: T1 chart ↔ complex comparison at ANY `p`-unramified cusp
   `g ∈ GL2Plus F` (including `g₀ = cuspRepToGL pkg.P' (pkg.rep ⟦c⟧)`).
3. `tateAnalyticChartCompat_canonCuspChart_yOrbUnr`: T1 comparison at standard `∞`-cusps on
   `yOrbUnr U 𝔫 o` (`canonCuspChart_yOrbUnr`).
4. `tateAnalyticChartCompat_canonYTameUnrChart`: T1 comparison at standard `∞`-cusps on
   `Y_tame_unr U c` (`canonYTameUnrChart`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section GeneralAndStdInstantiations

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every ring hom `φO : U.S.OUnr →+* ℂ` is automatically injective (since `U.S.OUnr` is a
characteristic-`0` DVR with `p ∈ maximalIdeal U.S.OUnr` and `(p : ℂ) ≠ 0`). -/
lemma oUnr_hom_injective (U : S7CommonUnramifiedSetup P p m_aux hpm) (φO : U.S.OUnr →+* ℂ) :
    Function.Injective φO := by
  have hp_mem : (p : U.S.OUnr) ∈ maximalIdeal U.S.OUnr := by
    have hp1 : (p : U.S.RLoc) ∈ maximalIdeal U.S.RLoc := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      simpa using Ideal.mem_map_of_mem (algebraMap U.G.OGlob U.S.RLoc) U.S.hp_mem
    rw [AdicCompletion.maximalIdeal_eq_map (R := U.S.RLoc)]
    simpa using Ideal.mem_map_of_mem (algebraMap U.S.RLoc U.S.OUnr) hp1
  rw [RingHom.injective_iff_ker_eq_bot]; by_contra hker
  have hmax : RingHom.ker φO = maximalIdeal U.S.OUnr :=
    IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime φO).isMaximal hker)
  have hp0 : φO (p : U.S.OUnr) = 0 := RingHom.mem_ker.mp (hmax.symm ▸ hp_mem)
  have hnat (n : ℕ) : φO (n : U.S.OUnr) = (n : ℂ) := by
    induction n with
    | zero => rw [Nat.cast_zero, Nat.cast_zero]; exact φO.map_zero
    | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, φO.map_add, ih, φO.map_one]
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ((hnat p).symm.trans hp0)

/-- **General-`γ` `T1` Comparison at ANY `p`-unramified cusp `g ∈ GL2Plus F`** (including
`g₀ = cuspRepToGL pkg.P' (pkg.rep ⟦c⟧)`). -/
theorem generalCusp_qExp_analytic_compat
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM₁ : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {k : ℤ} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g_adel : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    (q : FormalQSeries F M_hi U.S.OUnr)
    (x_tw : OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o))
    (a b : Γ(orbitK1Scheme U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫), td.qd.ch.W_K1))
    (hb : b ≠ 0)
    (hx_tw :
      let c₀ := orbitBaseClass 𝔫 o
      letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫)
      letI := kGlobAlgOrbitEcyc U.G 𝔫
      letI : Nonempty td.qd.ch.W_K1 :=
        ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
          td.qd.ch.hW_K1_pt trivial⟩⟩
      orbitTwistedValHom U.G 𝔫 c₀ x_tw =
        ((((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1).hom a) /
          (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1).hom b)) ⊗ₜ[U.G.KGlob]
          (1 : OrbitEcyc U.G 𝔫))
    (hq :
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
      algebraMap (FormalQSeries F M_hi U.S.OUnr) _ q =
        formalQSeriesFracOfLe hM₁ U.S.OUnr
          (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective (td.qExpO x_tw)))
    {τ₀ : HilbertHalfSpace F}
    (hτ₀ : LandsIn ((orbitK1Closure U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫)).point (g • τ₀)).left td.qd.ch.W_K1)
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      ofSection b (.of ℂ) ((orbitK1Closure U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫)).point (g • τ)).left *
          (twoPiIPow F (-k) * f τ g_adel) =
        ofSection a (.of ℂ) ((orbitK1Closure U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫)).point (g • τ)).left) :
    IsConvergentQSeries (TateCuspData.mapFormalQSeries φO q) (fun τ ↦ twoPiIPow F (-k) * f τ g_adel) ∧
      rawConstTerm 𝔫 f g_adel = twoPiIPow F k * φO (FormalQSeries.constCoeffHom q) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra U.G.KGlob (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra U.G.KGlob (OrbitEcyc U.G 𝔫) := kGlobAlgOrbitEcyc U.G 𝔫
  let _ : Nonempty td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
      td.qd.ch.hW_K1_pt trivial⟩⟩
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi ℂ) := isDomain_formalQSeries
  let ιℂ : CyclotomicField cp.D ℚ →+* ℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  obtain ⟨N_a, D_a, hDa_ne, -, -, hq_a, fNa, fDa, hNa_c, hDa_c, ha_ev⟩ := td.qd.hqExp_eval_W a
  obtain ⟨N_b, D_b, hDb_ne, -, -, hq_b, fNb, fDb, hNb_c, hDb_c, hb_ev⟩ := td.qd.hqExp_eval_W b
  have hNb_ne : N_b ≠ 0 := fun h0 ↦ by
    have hb_g : (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1).hom b) ≠ 0 :=
      (map_ne_zero_iff _ ((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField_injective _)).mpr hb
    have hqb0 : td.qd.qExp (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1).hom b) = 0 := by
      rw [hq_b, h0, map_zero, zero_div]
    exact hb_g (td.qd.qExp.injective (hqb0.trans (map_zero td.qd.qExp).symm))
  have hφ_inj : Function.Injective φO := oUnr_hom_injective U φO
  have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob)
  have hcomp_C : (mapFracFormalQSeriesRing cp.M_big hφ_inj).comp
      (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective) =
      (mapFracFormalQSeriesRing cp.M_big ιℂ.injective).comp (mapFracFormalQSeriesRing cp.M_big hιOD) := by
    rw [mapFracFormalQSeriesRing_comp, mapFracFormalQSeriesRing_comp]; congr 1
    exact hφO.trans (bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).symm
  let lift (s : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) : FormalQSeries F M_hi ℂ :=
    formalQSeriesOfLe hM₁ ℂ (TateCuspData.mapFormalQSeries ιℂ s)
  have hDa_neC : lift D_a ≠ 0 := fun h0 ↦ hDa_ne <|
    mapFormalQSeries_injective ιℂ.injective ((formalQSeriesOfLe_inj hM₁ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hNb_neC : lift N_b ≠ 0 := fun h0 ↦ hNb_ne <|
    mapFormalQSeries_injective ιℂ.injective ((formalQSeriesOfLe_inj hM₁ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hDb_neC : lift D_b ≠ 0 := fun h0 ↦ hDb_ne <|
    mapFormalQSeries_injective ιℂ.injective ((formalQSeriesOfLe_inj hM₁ ℂ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hmul : (lift D_a * lift N_b) * formalQSeriesOfLe le_rfl ℂ (TateCuspData.mapFormalQSeries φO q) =
      lift N_a * lift D_b := by
    have hqC := congrArg (mapFracFormalQSeriesRing M_hi hφ_inj) hq
    rw [mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_comm_mapFrac hM₁ hφ_inj] at hqC
    have h1 := RingHom.congr_fun hcomp_C (td.qExpO x_tw)
    rw [RingHom.comp_apply, RingHom.comp_apply, td.hqExpO_fromK1 x_tw _ hx_tw,
      map_div₀, hq_a, hq_b] at h1
    rw [h1] at hqC
    simp only [map_div₀, mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_algebraMap] at hqC
    have hqC' : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ))
          (TateCuspData.mapFormalQSeries φO q) =
        (algebraMap _ _ (lift N_a) / algebraMap _ _ (lift D_a)) /
          (algebraMap _ _ (lift N_b) / algebraMap _ _ (lift D_b)) := hqC
    apply IsFractionRing.injective (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ))
    have hle_id : formalQSeriesOfLe (le_refl (M_hi : FractionalIdeal (𝓞 F)⁰ F)) ℂ
        (TateCuspData.mapFormalQSeries φO q) = TateCuspData.mapFormalQSeries φO q :=
      FormalQSeries.ext (funext fun ν ↦ dite_eq_left ν.2.1)
    rw [hle_id, map_mul, map_mul, map_mul, hqC']
    have hDaF : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift D_a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDa_neC
    have hNbF : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift N_b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hNb_neC
    have hDbF : algebraMap (FormalQSeries F M_hi ℂ) (FractionRing (FormalQSeries F M_hi ℂ)) (lift D_b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDb_neC
    field_simp [hDaF, hNbF, hDbF]
  have hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries φO q)
      (fun τ ↦ twoPiIPow F (-k) * f τ g_adel) := by
    refine isConvergentQSeries_of_cleared_denom_modularForm le_rfl φO hf q
      (mul_ne_zero hDa_neC hNb_neC)
      (hasSum_formalQSeries_mul (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hDa_c)
        (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hNb_c))
      (hasSum_formalQSeries_mul (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hNa_c)
        (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM₁ hDb_c))
      hmul (τ₀ := τ₀) ?_
    filter_upwards [landsIn_orbitK1_g_nhd td.qd.ch hg τ₀ hτ₀, hev] with z h1 h2
    dsimp only at h2 ⊢
    set τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
    rw [(ha_ev τ h1).2, (hb_ev τ h1).2]
    linear_combination (fDa τ * fDb τ) * h2
  refine ⟨hconv, ?_⟩
  have ht1 := tendsto_atImInfty_of_isConvergentQSeries hconv
  have ht2 : Tendsto (fun τ ↦ f τ g_adel) atImInfty
      (𝓝 (twoPiIPow F k * φO (FormalQSeries.constCoeffHom q))) := by
    have hmul' := ht1.const_mul (twoPiIPow F k)
    have hfn : (fun τ ↦ twoPiIPow F k * (twoPiIPow F (-k) * f τ g_adel)) = fun τ ↦ f τ g_adel :=
      funext fun τ ↦ by rw [← mul_assoc, twoPiIPow_mul_inv, one_mul]
    rw [hfn] at hmul'; exact hmul'
  exact rawConstTerm_eq_of_tendsto hf ht2

/-- Standard-`∞` `TateAnalyticChartCompat` instantiation on `canonCuspChart_yOrbUnr`. -/
theorem tateAnalyticChartCompat_canonCuspChart_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {k : ℤ} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g_adel : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    (s : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Γ(yOrbUnr U 𝔫 o, (canonCuspChart_yOrbUnr U hg 𝔫 o j hpr).W))
    (x_glob : letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o); (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)).functionField)
    (hs_glob :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI := isIntegral_yOrbUnr U 𝔫 o; letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
      letI := isDominant_yOrbUnrToGlobal U 𝔫 o
      let D := canonCuspChart_yOrbUnr U hg 𝔫 o j hpr; letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom s =
        (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom x_glob)
    (a b : Γ(orbitK1Scheme U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫),
      (yOrbUnrStdTwistedQExp U 𝔫 o j hpr).qd.ch.W_K1))
    (hb : b ≠ 0)
    (hx_tw :
      let c₀ := orbitBaseClass 𝔫 o; let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
      letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫); letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc U.G 𝔫
      letI : Nonempty td.qd.ch.W_K1 :=
        ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
          td.qd.ch.hW_K1_pt trivial⟩⟩
      orbitTwistedValHom U.G 𝔫 c₀ (yOrbμFunctionFieldEquiv U.G 𝔫 c₀ x_glob) =
        ((((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1).hom a) /
          (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1).hom b)) ⊗ₜ[U.G.KGlob]
          (1 : OrbitEcyc U.G 𝔫))
    {τ₀ : HilbertHalfSpace F}
    (hτ₀ : LandsIn ((orbitK1Closure U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫)).point
        ((orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)⁻¹ • τ₀)).left
      (yOrbUnrStdTwistedQExp U 𝔫 o j hpr).qd.ch.W_K1)
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      let g := (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)⁻¹
      ofSection b (.of ℂ) ((orbitK1Closure U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫)).point (g • τ)).left *
          (twoPiIPow F (-k) * f τ g_adel) =
        ofSection a (.of ℂ) ((orbitK1Closure U.G 𝔫 (orbitBaseClass 𝔫 o) (muLine P 𝔫)).point (g • τ)).left) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    TateAnalyticChartCompat (canonCuspChart_yOrbUnr U hg 𝔫 o j hpr) φO g_adel k s f := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)) := isIntegral_yOrbμ U.G 𝔫 _
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let D := canonCuspChart_yOrbUnr U hg 𝔫 o j hpr; let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  have hq : algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ (D.φ s).1.1 =
      formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
        (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective
          (td.qExpO (yOrbμFunctionFieldEquiv U.G 𝔫 (orbitBaseClass 𝔫 o) x_glob))) := by
    rw [canonCuspChart_yOrbUnr_φ_spec U hg 𝔫 o j hpr s, hs_glob, yOrbUnrQExpO_toGlobal]
  exact (generalCusp_qExp_analytic_compat U 𝔫 o (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 _ j.1 j.2)) td ref.hM₁_le
    φO hφO hf g_adel (D.φ s).1.1 (yOrbμFunctionFieldEquiv U.G 𝔫 _ x_glob) a b hb hx_tw hq hτ₀ hev).1

/-- Standard-`∞` `TateAnalyticChartCompat` instantiation on `canonYTameUnrChart U hg c`. -/
theorem tateAnalyticChartCompat_canonYTameUnrChart
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g_adel : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))
    (s : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Γ(Y_tame_unr U c, (canonYTameUnrChart U hg c).W))
    (y : letI := isIntegral_Y_glob U.G c; (U.G.Y c).functionField)
    (hs_y :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI := isIntegral_Y_tame_unr U c
    letI := isIntegral_Y_glob U.G c; letI := isDominant_prY_tame_unr U c
    let D := canonYTameUnrChart U hg c; letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    ((Y_tame_unr U c).germToFunctionField D.W).hom s =
      (dominantFunctionFieldMap (prY_tame_unr U c)).hom y)
    (x_C : letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := BaseChange.isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      Γ((tameGlobalSetupOfSetup U c).C_aug.scheme.left,
        (rmAugLevelSegreBundle (tameGlobalSetupOfSetup U c).C_aug).opens (canonYTamePkgCuspData U hg c).dQ.b₀))
    (hy_x : letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := BaseChange.isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      let Gc := tameGlobalSetupOfSetup U c; let cd := canonYTamePkgCuspData U hg c
      letI := isIntegral_Y_glob U.G c; letI := isIntegral_C_aug_glob U.G c
      letI := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug; letI := isDominant_of_iso (canonYTameGlobalIso U c).eCaug
      letI : Nonempty ((rmAugLevelSegreBundle Gc.C_aug).opens cd.dQ.b₀) := cd.dQ.hW_ne
      (dominantFunctionFieldMap (canonYTameGlobalIso U c).eCaug.hom).hom ((ψ_Y_to_C_aug U.G c).hom y) =
        (Gc.C_aug.scheme.left.germToFunctionField _).hom x_C)
    {τ₀ : HilbertHalfSpace F}
    (hτ₀ : letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
      letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := BaseChange.isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
      LandsIn ((tameGlobalSetupOfSetup U c).C_aug.point τ₀).left
        ((rmAugLevelSegreBundle (tameGlobalSetupOfSetup U c).C_aug).opens (canonYTamePkgCuspData U hg c).dQ.b₀))
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)), let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      twoPiIPow F (-k) * f τ g_adel = ofSection x_C (.of ℂ) ((tameGlobalSetupOfSetup U c).C_aug.point τ).left) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    TateAnalyticChartCompat (canonYTameUnrChart U hg c) φO g_adel k s f := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
      (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c; let cd := canonYTamePkgCuspData U hg c
  let D := canonYTameUnrChart U hg c; let M₀ := rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := BaseChange.isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have _ : IsLocallyNoetherian (Y_tame_unr U c) :=
    have := isProper_sY_tame_unr U c; LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  let _ : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  have _ : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  let _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  let _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  have _ : IsDominant (canonYTameGlobalIso U c).eCaug.hom := isDominant_of_iso (canonYTameGlobalIso U c).eCaug
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩; let _ : Nonempty ((rmAugLevelSegreBundle Gc.C_aug).opens cd.dQ.b₀) := cd.dQ.hW_ne
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
      (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M₀ (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₀ ℂ) := isDomain_formalQSeries
  obtain ⟨N_x, D_x, hDx_ne, hq_x, fNx, fDx, hNx_c, hDx_c, hx_ev⟩ := cd.dQ.hqExpK_eval x_C
  have hφ_inj : Function.Injective φO := oUnr_hom_injective U φO
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let ιO_to_U : OGlob (tameMT U c) U.G.M_glob m_aux →+* U.S.OUnr := eUnr.symm.toRingHom.comp (tameLocalSetupOfSetup U c).toUnr
  have hι_inj : Function.Injective ιO_to_U := eUnr.symm.injective.comp (tameLocalSetupOfSetup U c).toUnr_injective
  have hφ_ιO : φO.comp ιO_to_U = Gc.ιO := by
    let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
    ext a; rw [RingHom.comp_apply]
    have h1 := RingHom.congr_fun (oUnrEquivOfDvd_toUnr (tame_not_dvd_D U c)
      (tame_dvd_left U c) (tame_dvd_sq U c) U.S) (eO.symm a)
    rw [RingHom.comp_apply, RingHom.comp_apply] at h1
    have h2 : ιO_to_U a = U.S.toUnr (eO.symm a) := eUnr.injective (by
      change eUnr (eUnr.symm ((tameLocalSetupOfSetup U c).toUnr a)) = eUnr (U.S.toUnr (eO.symm a))
      rw [eUnr.apply_symm_apply]; exact (h1.trans (congrArg (tameLocalSetupOfSetup U c).toUnr (eO.apply_symm_apply a))).symm)
    rw [h2, ← RingHom.comp_apply φO, hφO]
    have h3 := RingHom.congr_fun (U.G.hιO_eq.symm ▸ cycAwayComplexHom_comp_cycAwayIsoOfDvd
      (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)) (eO.symm a)
    change U.G.ιO (eO.symm a) = Gc.ιO a; rw [← h3]; exact congrArg Gc.ιO (eO.apply_symm_apply a)
  have hDx_neC : TateCuspData.mapFormalQSeries Gc.ιO D_x.1 ≠ 0 := fun h0 ↦
    hDx_ne (Subtype.ext (mapFormalQSeries_injective Gc.hιO (h0.trans (map_zero _).symm)))
  have hmul : TateCuspData.mapFormalQSeries Gc.ιO D_x.1 *
        formalQSeriesOfLe (le_refl (M₀ : FractionalIdeal (𝓞 F)⁰ F)) ℂ (TateCuspData.mapFormalQSeries φO (D.φ s).1.1) =
      TateCuspData.mapFormalQSeries Gc.ιO N_x.1 := by
    have h1 := canonYTameUnrChart_qExp_Y_glob U hg c y
    rw [← hs_y, chartFuncFieldQExp_germ D s, hy_x, hq_x] at h1
    have h2 := congrArg (fun z ↦ mapFracFormalQSeriesRing M₀ hφ_inj
      (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr z)) h1
    have hcomp_C : (mapFracFormalQSeriesRing M₀ hφ_inj).comp (mapFracFormalQSeriesRing M₀ hι_inj) =
        mapFracFormalQSeriesRing M₀ Gc.hιO := by rw [mapFracFormalQSeriesRing_comp]; congr 1
    let qC : FormalQSeries F M₀ ℂ := TateCuspData.mapFormalQSeries φO (D.φ s).1.1
    have h2L : mapFracFormalQSeriesRing M₀ hφ_inj (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
          U.S.OUnr (algebraMap D.T (FractionRing D.T) (D.φ s))) =
        algebraMap (FormalQSeries F M₀ ℂ) (FractionRing (FormalQSeries F M₀ ℂ)) qC := by
      let t' : RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr := D.φ s
      change mapFracFormalQSeriesRing M₀ hφ_inj (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr
        (algebraMap (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) _ t')) = _
      dsimp only [rmLevelTorsionLatToSeries]; rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]; rfl
    have h2R : mapFracFormalQSeriesRing M₀ hφ_inj (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr
          (rmLevelTorsionFracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj (algebraMap _ _ N_x / algebraMap _ _ D_x))) =
        algebraMap (FormalQSeries F M₀ ℂ) _ (TateCuspData.mapFormalQSeries Gc.ιO N_x.1) /
          algebraMap (FormalQSeries F M₀ ℂ) _ (TateCuspData.mapFormalQSeries Gc.ιO D_x.1) := by
      rw [rmLevelTorsionLatToSeries_comp_fracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj,
        ← RingHom.comp_apply (mapFracFormalQSeriesRing M₀ hφ_inj), hcomp_C, map_div₀, map_div₀]
      dsimp only [rmLevelTorsionFracToSeries]
      rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
        RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap]; rfl
    have h2' := h2L.symm.trans (h2.trans h2R)
    have hle_id : formalQSeriesOfLe (le_refl (M₀ : FractionalIdeal (𝓞 F)⁰ F)) ℂ (TateCuspData.mapFormalQSeries φO (D.φ s).1.1) = qC :=
      FormalQSeries.ext (funext fun ν ↦ dite_eq_left ν.2.1)
    apply IsFractionRing.injective (FormalQSeries F M₀ ℂ) (FractionRing (FormalQSeries F M₀ ℂ))
    rw [hle_id, map_mul, h2']
    exact mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDx_neC)
  refine tateAnalyticChartCompat_of_mul_eq D φO hf (le_refl (M₀ : FractionalIdeal (𝓞 F)⁰ F))
    hDx_neC hDx_c hNx_c hmul (τ₀ := τ₀) ?_
  filter_upwards [landsIn_segreOpens_nhd Gc.C_aug cd.dQ.b₀ τ₀ hτ₀, hev] with z h1 h2
  dsimp only at h2 ⊢; set τ := fun w ↦ UpperHalfPlane.ofComplex (z w); rw [h2, (hx_ev τ h1).2]

end GeneralAndStdInstantiations

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
