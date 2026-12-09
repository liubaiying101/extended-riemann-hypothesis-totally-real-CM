module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquiv
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInvar
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `q`-Expansion Helpers for Local `cuspConstTermHom` Equivariance (`g = 1`)

Constructs:
1. `laurentQExpansion_T_zpow_of_neg_zero`: preserves vanishing of negative-degree coefficients
   under `T ^ j` and agrees at coefficient `0`.
2. `qExpansion_coeff_zero_slash_T_zpow`: `T ^ j` preserves constant term of `Γ(N)`-forms.
3. `qExpansion_pow12_slash` and `qExpansion_mcast_mul_pow11_slash`: multiplicativity of `q`-expansions
   under `mapGL ℝ A`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Complex Filter
  Matrix.SpecialLinearGroup MulOpposite Subgroup.CompactifiedQuotient TauCeti
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfQExpHelpers

lemma laurentQExpansion_T_zpow_of_neg_zero {N : ℕ} [NeZero N] (j : ℤ)
    (G : MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
    (hneg : ∀ n : ℤ, n < 0 → (laurentQExpansion (cuspDatumInftyGamma N) G).coeff n = 0) :
    (∀ n : ℤ, n < 0 → (laurentQExpansion (cuspDatumInftyGamma N)
      (unop (modularFunctionAction N (ModularGroup.T ^ j)) G)).coeff n = 0) ∧
    (laurentQExpansion (cuspDatumInftyGamma N)
      (unop (modularFunctionAction N (ModularGroup.T ^ j)) G)).coeff 0 =
      (laurentQExpansion (cuspDatumInftyGamma N) G).coeff 0 := by
  refine ⟨fun n hn ↦ ?_, laurentQExpansion_T_zpow_coeff_zero j G⟩
  let f : ℍ → ℂ := fun τ ↦ G.finitePart (ofQuotient (Quotient.mk _ τ))
  have hmer : _root_.MeromorphicAt (cuspFunction (N : ℝ) f) 0 := by
    have h := meromorphicAt_cuspFunction_finitePart (cuspDatumInftyGamma N) G
    simpa [cuspDatumInftyGamma_width, cuspDatumInftyGamma_scaling, f] using h
  have hper : Function.Periodic (f ∘ ofComplex) (N : ℝ) := by
    intro z
    by_cases hz : 0 < z.im
    · have hTN : ModularGroup.T ^ N ∈ _root_.CongruenceSubgroup.Gamma N := by
        rw [_root_.CongruenceSubgroup.Gamma_mem]
        have hcoe : ((ModularGroup.T ^ N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            !![1, (N : ℤ); 0, 1] := by
          rw [← zpow_natCast]; exact _root_.ModularGroup.coe_T_zpow (N : ℤ)
        refine ⟨?_, ?_, ?_, ?_⟩
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 0 0 : ZMod N) = 1; rw [hcoe]; simp
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 0 1 : ZMod N) = 0; rw [hcoe]; simp [ZMod.natCast_self]
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 1 0 : ZMod N) = 0; rw [hcoe]; simp
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 1 1 : ZMod N) = 1; rw [hcoe]; simp
      have hact : (ModularGroup.T ^ N : SL(2, ℤ)) • ofComplex z = ofComplex (z + (N : ℝ)) := by
        apply UpperHalfPlane.ext
        change ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ N : SL(2, ℤ)) •
            ofComplex z : ℍ) : ℂ) = (ofComplex (z + (N : ℝ)) : ℂ)
        rw [coe_smul_of_det_pos (by simp), UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        have hpos : 0 < (z + (N : ℝ)).im := by simpa using hz
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos, ← zpow_natCast]; simp [num, denom]
      have hq : ofQuotient (Quotient.mk (MulAction.orbitRel
          ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R) ℍ) (ofComplex (z + (N : ℝ)))) =
          ofQuotient (Quotient.mk _ (ofComplex z)) := by
        rw [← hact]
        have hmem : sl2zToPSL2R (ModularGroup.T ^ N) ∈
            (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R :=
          ⟨ModularGroup.T ^ N, hTN, rfl⟩
        exact congrArg ofQuotient (Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨⟨sl2zToPSL2R (ModularGroup.T ^ N), hmem⟩, by
            rw [MulAction.subgroup_smul_def]
            change (sl2zToPSL2R (ModularGroup.T ^ N : SL(2, ℤ))) • ofComplex z = _
            rw [sl2zToPSL2R_apply]
            exact (_root_.UpperHalfPlane.pslMk_smul
              (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (ModularGroup.T ^ N : SL(2, ℤ)))
              (ofComplex z))⟩)))
      change G.finitePart (ofQuotient (Quotient.mk _ (ofComplex (z + (N : ℝ))))) = _
      rw [hq]; rfl
    · have hz' : ¬ 0 < (z + (N : ℝ)).im := by simpa using hz
      have h1 : ofComplex (z + (N : ℝ)) = ofComplex z := by
        rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz'),
          ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
      simp only [Function.comp_apply, f, h1]
  have hfun : (fun τ ↦ (unop (modularFunctionAction N (ModularGroup.T ^ j)) G).finitePart
      (ofQuotient (Quotient.mk _ τ))) = fun τ ↦ f ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [finitePart_unop_modularFunctionAction,
      show (ModularGroup.T ^ j : SL(2, ℤ)) • τ = (j : ℝ) +ᵥ τ from by
        rw [← TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul,
          ← TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) j,
          ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]; rfl]
  rw [laurentQExpansion_cuspDatumInftyGamma] at hneg ⊢
  rw [hfun]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨k, hk⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction N f
  let F : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k * f τ
  have hF : AnalyticAt ℂ (cuspFunction (N : ℝ) F) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer hk
  let u : ℂ := Function.Periodic.qParam (N : ℝ) (j : ℝ)
  have hu0 : u ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hqParam_vadd (τ : ℍ) :
      Function.Periodic.qParam (N : ℝ) ↑((j : ℝ) +ᵥ τ) = u * Function.Periodic.qParam (N : ℝ) τ := by
    simp only [u, coe_vadd, Function.Periodic.qParam, mul_add, add_div, Complex.exp_add]
  have hF_ev : cuspFunction (N : ℝ) (fun τ ↦ F ((j : ℝ) +ᵥ τ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
    have hqnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq1
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hNpos hqnorm hq
    have hτ : Function.Periodic.qParam (N : ℝ) (⟨_, him⟩ : ℍ) = q :=
      Function.Periodic.qParam_right_inv hNpos.ne' hq
    have hFper : Function.Periodic (F ∘ ofComplex) (N : ℝ) :=
      TauCeti.UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hper k
    rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    conv_rhs => rw [← hτ]
    rw [← hqParam_vadd, eq_cuspFunction _ hNpos.ne' hFper]
  have hF_nhds : cuspFunction (N : ℝ) (fun τ ↦ F ((j : ℝ) +ᵥ τ)) =ᶠ[nhds 0]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hF_ev
      (hF.continuousAt.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _))
  have hFT : AnalyticAt ℂ (cuspFunction (N : ℝ) fun τ ↦ F ((j : ℝ) +ᵥ τ)) 0 :=
    (hF.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)).congr hF_nhds.symm
  let L : ℂ →L[ℂ] ℂ := u • ContinuousLinearMap.id ℂ ℂ
  have hL : (fun q ↦ cuspFunction (N : ℝ) F (u * q)) = cuspFunction (N : ℝ) F ∘ L := by
    funext q; simp [L]
  rw [hL] at hF_nhds
  have hcomp : HasFPowerSeriesAt (cuspFunction (N : ℝ) F ∘ L)
      ((FormalMultilinearSeries.ofScalars ℂ fun r ↦
        (qExpansion (N : ℝ) F).coeff r).compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0)
      (by simpa [L] using TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hF)
  have huniq := (TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hFT).eq_formalMultilinearSeries
    (hcomp.congr hF_nhds.symm)
  have hFn (r : ℕ) : (qExpansion (N : ℝ) fun τ ↦ F ((j : ℝ) +ᵥ τ)).coeff r =
      u ^ r * (qExpansion (N : ℝ) F).coeff r := by
    have hm := congrArg (FormalMultilinearSeries.coeff · r) huniq
    simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
    rw [hm, FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp [L]
  have htw : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k * f ((j : ℝ) +ᵥ τ)) =
      (u ^ k)⁻¹ • fun τ : ℍ ↦ F ((j : ℝ) +ᵥ τ) := by
    funext τ
    simp only [F, hqParam_vadd, Pi.smul_apply, smul_eq_mul, mul_pow]
    field_simp [pow_ne_zero k hu0]
  have hFT' : AnalyticAt ℂ (cuspFunction (N : ℝ) fun τ : ℍ ↦
      Function.Periodic.qParam (N : ℝ) τ ^ k * f ((j : ℝ) +ᵥ τ)) 0 := by
    rw [htw, _root_.UpperHalfPlane.cuspFunction_smul hFT.continuousAt]
    exact hFT.const_smul
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hNpos hFT',
    htw, _root_.UpperHalfPlane.qExpansion_smul hFT]
  have hG_eq := TauCeti.UpperHalfPlane.laurentQExpansion_eq hNpos hmer hk
  by_cases hnk : n + (k : ℤ) < 0
  · simp only [HahnSeries.coeff_single_mul, one_mul]
    rw [show (n - -(k : ℤ)) = n + (k : ℤ) from by ring]
    exact coeff_ofPowerSeries_of_lt _ hnk
  · have hnn : 0 ≤ n + (k : ℤ) := by omega
    lift (n + (k : ℤ)) to ℕ using hnn with r hr
    have hrG : (laurentQExpansion (N : ℝ) f).coeff n = (qExpansion (N : ℝ) F).coeff r := by
      rw [hG_eq, HahnSeries.coeff_single_mul, one_mul,
        show n - -(k : ℤ) = (r : ℤ) from by linarith, HahnSeries.ofPowerSeries_apply_coeff]
    have hrG0 : (qExpansion (N : ℝ) F).coeff r = 0 := by rw [← hrG]; exact hneg n hn
    simp only [HahnSeries.coeff_single_mul, one_mul]
    rw [show n - -(k : ℤ) = (r : ℤ) from by linarith, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_smul, smul_eq_mul, hFn r, hrG0, mul_zero, mul_zero]

lemma qExpansion_coeff_zero_slash_T_zpow {N w : ℕ} [NeZero N]
    (F : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N) (w : ℤ)) (j : ℤ) :
    (qExpansion (N : ℝ) ((F : ℍ → ℂ) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ)))).coeff 0 =
      (qExpansion (N : ℝ) F).coeff 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa only [map_one, inv_one, one_smul] using
      natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex F hN_per
  have hana := ModularFormClass.analyticAt_cuspFunction_zero F hNpos hN_per
  let u : ℂ := Function.Periodic.qParam (N : ℝ) (j : ℝ)
  have hfun : ((F : ℍ → ℂ) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ))) =
      fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ) :=
    funext fun τ ↦ TauCeti.ModularForm.slash_T_zpow_apply (w : ℤ) j (F : ℍ → ℂ) τ
  have hF_ev : cuspFunction (N : ℝ) (fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
    have hqnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq1
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hNpos hqnorm hq
    have hτ : Function.Periodic.qParam (N : ℝ) (⟨_, him⟩ : ℍ) = q :=
      Function.Periodic.qParam_right_inv hNpos.ne' hq
    have hqParam_vadd (τ : ℍ) :
        Function.Periodic.qParam (N : ℝ) ↑((j : ℝ) +ᵥ τ) = u * Function.Periodic.qParam (N : ℝ) τ := by
      simp only [u, coe_vadd, Function.Periodic.qParam, mul_add, add_div, Complex.exp_add]
    rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    conv_rhs => rw [← hτ]
    rw [← hqParam_vadd, eq_cuspFunction _ hNpos.ne' hper]
  have hF_nhds : cuspFunction (N : ℝ) (fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ)) =ᶠ[nhds 0]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hF_ev
      (hana.continuousAt.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _))
  have hana_T : AnalyticAt ℂ (cuspFunction (N : ℝ) fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ)) 0 :=
    (hana.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)).congr hF_nhds.symm
  have hper_T : Function.Periodic ((fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ)) ∘ ofComplex) (N : ℝ) := by
    intro z
    by_cases hz : 0 < z.im
    · have hz' : 0 < (z + (N : ℝ)).im := by simpa using hz
      have h1 : ofComplex (z + (N : ℝ)) = (N : ℝ) +ᵥ ofComplex z := by
        apply UpperHalfPlane.ext
        rw [ofComplex_apply_of_im_pos hz', coe_vadd, ofComplex_apply_of_im_pos hz]
        push_cast; ring
      have h2 : (j : ℝ) +ᵥ ((N : ℝ) +ᵥ ofComplex z) = (N : ℝ) +ᵥ ((j : ℝ) +ᵥ ofComplex z) := by
        apply UpperHalfPlane.ext; simp [coe_vadd]; ring
      simp only [Function.comp_apply, h1, h2]
      have hL : ofComplex ((((j : ℝ) +ᵥ ofComplex z : ℍ) : ℂ) + (N : ℝ)) =
          (j : ℝ) +ᵥ ((N : ℝ) +ᵥ ofComplex z) := by
        rw [coe_vadd, ofComplex_apply_of_im_pos hz]
        have hpos1 : 0 < (((j : ℝ) : ℂ) + z + (N : ℝ)).im := by simpa using hz
        apply UpperHalfPlane.ext
        rw [show ((((j : ℝ) : ℂ) + z + (N : ℝ))) = ((j : ℝ) : ℂ) + z + (N : ℝ) from rfl,
          ofComplex_apply_of_im_pos hpos1, coe_vadd, coe_vadd]
        change ((j : ℝ) : ℂ) + z + (N : ℝ) = ((j : ℝ) : ℂ) + ((N : ℝ) + z)
        ring
      have hR : ofComplex (((j : ℝ) +ᵥ ofComplex z : ℍ) : ℂ) = (j : ℝ) +ᵥ ofComplex z :=
        ofComplex_apply ((j : ℝ) +ᵥ ofComplex z)
      have hp' := hper (((j : ℝ) +ᵥ ofComplex z : ℍ) : ℂ)
      change (F : ℍ → ℂ) (ofComplex ((((j : ℝ) +ᵥ ofComplex z : ℍ) : ℂ) + (N : ℝ))) =
        (F : ℍ → ℂ) (ofComplex (((j : ℝ) +ᵥ ofComplex z : ℍ) : ℂ)) at hp'
      rw [hL, hR] at hp'
      rw [← h2]; exact hp'
    · have hz' : ¬ 0 < (z + (N : ℝ)).im := by simpa using hz
      have h1 : ofComplex (z + (N : ℝ)) = ofComplex z := by
        rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz'),
          ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
      simp only [Function.comp_apply, h1]
  rw [hfun, _root_.UpperHalfPlane.qExpansion_coeff_zero hNpos hana_T hper_T,
    _root_.UpperHalfPlane.qExpansion_coeff_zero hNpos hana hper,
    ← _root_.UpperHalfPlane.cuspFunction_apply_zero hNpos hana_T hper_T,
    ← _root_.UpperHalfPlane.cuspFunction_apply_zero hNpos hana hper]
  exact hF_nhds.eq_of_nhds.trans (by simp)

lemma analyticAt_cuspFunction_slash_T_zpow {N w : ℕ} [NeZero N]
    (F : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N) (w : ℤ)) (j : ℤ) :
    AnalyticAt ℂ (cuspFunction (N : ℝ)
      ((F : ℍ → ℂ) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ)))) 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa only [map_one, inv_one, one_smul] using
      natCast_mem_strictPeriods_conjAct_of_Gamma_le
        (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex F hN_per
  have hana := ModularFormClass.analyticAt_cuspFunction_zero F hNpos hN_per
  let u : ℂ := Function.Periodic.qParam (N : ℝ) (j : ℝ)
  have hfun : ((F : ℍ → ℂ) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ))) =
      fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ) :=
    funext fun τ ↦ TauCeti.ModularForm.slash_T_zpow_apply (w : ℤ) j (F : ℍ → ℂ) τ
  have hF_ev : cuspFunction (N : ℝ) (fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
    have hqnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq1
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hNpos hqnorm hq
    have hτ : Function.Periodic.qParam (N : ℝ) (⟨_, him⟩ : ℍ) = q :=
      Function.Periodic.qParam_right_inv hNpos.ne' hq
    have hqParam_vadd (τ : ℍ) :
        Function.Periodic.qParam (N : ℝ) ↑((j : ℝ) +ᵥ τ) = u * Function.Periodic.qParam (N : ℝ) τ := by
      simp only [u, coe_vadd, Function.Periodic.qParam, mul_add, add_div, Complex.exp_add]
    rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    conv_rhs => rw [← hτ]
    rw [← hqParam_vadd, eq_cuspFunction _ hNpos.ne' hper]
  have hF_nhds : cuspFunction (N : ℝ) (fun τ : ℍ ↦ (F : ℍ → ℂ) ((j : ℝ) +ᵥ τ)) =ᶠ[nhds 0]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hF_ev
      (hana.continuousAt.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _))
  rw [hfun]
  exact (hana.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)).congr hF_nhds.symm

private lemma mcast_slash_eq {Γ : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (g : _root_.ModularForm Γ k₁) (M : GL (Fin 2) ℝ) :
    (((_root_.ModularForm.mcast h g : _root_.ModularForm Γ k₂) : ℍ → ℂ) ∣[k₂] M) =
      ((g : ℍ → ℂ) ∣[k₁] M) := by
  subst h; rfl

private lemma slash_pow_eq_aux {N w : ℕ} (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (A : SL(2, ℤ)) (k : ℕ) :
    (((f.pow k : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(k : ℤ) * (w : ℤ)] mapGL ℝ A) =
      ((f : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) ^ k := by
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ)| = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A)
    change (Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ) = 1 at h
    rw [h, abs_one]
  induction k with
  | zero =>
    have h0 : ((f.pow 0 : _root_.ModularForm _ _) : ℍ → ℂ) = 1 := funext fun x ↦ pow_zero (f x)
    ext τ
    rw [h0]
    simp [_root_.ModularForm.slash_apply]
  | succ k ih =>
    have hkw : ((k : ℤ) * (w : ℤ)) + (w : ℤ) = (((k + 1 : ℕ) : ℤ) * (w : ℤ)) := by
      push_cast; ring
    have hm := _root_.ModularForm.mul_slash ((k : ℤ) * (w : ℤ)) (w : ℤ) (mapGL ℝ A)
      ((f.pow k : _root_.ModularForm _ _) : ℍ → ℂ) (f : ℍ → ℂ)
    rw [hdet, one_smul, hkw] at hm
    rw [show ((f.pow (k + 1) : _root_.ModularForm _ _) : ℍ → ℂ) =
      ((f.pow k : _root_.ModularForm _ _) : ℍ → ℂ) * (f : ℍ → ℂ) from rfl, hm, ih, pow_succ]

lemma qExpansion_pow12_slash {N w : ℕ} [NeZero N]
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hw : (12 : ℤ) * (w : ℤ) = ((12 * w : ℕ) : ℤ)) (A : SL(2, ℤ)) :
    (UpperHalfPlane.qExpansion (N : ℝ) (_root_.ModularForm.translate
        (_root_.ModularForm.mcast hw (f.pow 12)) (mapGL ℝ A) : ℍ → ℂ) : LaurentSeries ℂ) =
      (UpperHalfPlane.qExpansion (N : ℝ) ((f : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) : LaurentSeries ℂ) ^ 12 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper := natCast_mem_strictPeriods_conjAct_of_Gamma_le (Subgroup.map_mono (Gamma_le_Gamma1 N)) A
  have h12 : ((_root_.ModularForm.translate (_root_.ModularForm.mcast hw (f.pow 12))
      (mapGL ℝ A) : _root_.ModularForm _ _) : ℍ → ℂ) =
      ((_root_.ModularForm.translate f (mapGL ℝ A)).pow 12 : ℍ → ℂ) := by
    change (((_root_.ModularForm.mcast hw (f.pow 12) : _root_.ModularForm _ _) : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)]
      mapGL ℝ A) = _
    rw [mcast_slash_eq hw]
    exact slash_pow_eq_aux f A 12
  rw [h12, _root_.ModularForm.qExpansion_pow hNpos hper (_root_.ModularForm.translate f (mapGL ℝ A)) 12,
    map_pow]; rfl

lemma qExpansion_mcast_mul_pow11_slash {N w : ℕ} [NeZero N]
    (f₁ f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hw : (w : ℤ) + ((11 * w : ℕ) : ℤ) = ((12 * w : ℕ) : ℤ)) (A : SL(2, ℤ)) :
    (UpperHalfPlane.qExpansion (N : ℝ) (_root_.ModularForm.translate
        (_root_.ModularForm.mcast hw (f₁.mul (f₂.pow 11))) (mapGL ℝ A) : ℍ → ℂ) : LaurentSeries ℂ) =
      (UpperHalfPlane.qExpansion (N : ℝ) ((f₁ : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) : LaurentSeries ℂ) *
        (UpperHalfPlane.qExpansion (N : ℝ) ((f₂ : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) : LaurentSeries ℂ) ^ 11 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper1 := natCast_mem_strictPeriods_conjAct_of_Gamma_le (Subgroup.map_mono (Gamma_le_Gamma1 N)) A
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ)| = 1 := by
    have h : (Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ) = 1 := Matrix.SpecialLinearGroup.det_coe _
    rw [h, abs_one]
  have hsl_eq : ((_root_.ModularForm.translate (_root_.ModularForm.mcast hw (f₁.mul (f₂.pow 11)))
      (mapGL ℝ A) : _root_.ModularForm _ _) : ℍ → ℂ) =
      (_root_.ModularForm.translate f₁ (mapGL ℝ A) : ℍ → ℂ) *
        (((_root_.ModularForm.translate f₂ (mapGL ℝ A)).pow 11 : _root_.ModularForm _ _) : ℍ → ℂ) := by
    have hm := _root_.ModularForm.mul_slash (w : ℤ) ((11 * w : ℕ) : ℤ) (mapGL ℝ A)
      (f₁ : ℍ → ℂ) ((f₂.pow 11 : _root_.ModularForm _ _) : ℍ → ℂ)
    rw [hdet, one_smul] at hm
    change (((_root_.ModularForm.mcast hw (f₁.mul (f₂.pow 11)) : _root_.ModularForm _ _) : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)]
      mapGL ℝ A) = _
    rw [mcast_slash_eq hw]
    change (((f₁ : ℍ → ℂ) * ((f₂.pow 11 : _root_.ModularForm _ _) : ℍ → ℂ)) ∣[(w : ℤ) + ((11 * w : ℕ) : ℤ)]
      mapGL ℝ A) = _
    rw [hm, show ((11 * w : ℕ) : ℤ) = ((11 : ℕ) : ℤ) * (w : ℤ) by push_cast; ring,
      slash_pow_eq_aux f₂ A 11]; rfl
  rw [hsl_eq,
    _root_.ModularForm.qExpansion_mul_coe hNpos hper1 (_root_.ModularForm.translate f₁ (mapGL ℝ A))
      ((_root_.ModularForm.translate f₂ (mapGL ℝ A)).pow 11),
    _root_.ModularForm.qExpansion_pow hNpos hper1 (_root_.ModularForm.translate f₂ (mapGL ℝ A)) 11,
    map_mul, map_pow]; rfl

end InfQExpHelpers

end Lib.HilbertModularForms.Silliman.DegreeOne
