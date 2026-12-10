module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinorOverlap
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirationalData
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatMinorRatio
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeFourier
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CyclotomicClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorPowerRoot
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cusp-Tube `q`-Series Recovery & Unit Invariance for General-`γ` Theta Minors

Provides cusp-tube `q`-series convergence/holomorphicity/uniqueness, unit-invariance
(`scaleUnitTau`, `smulUnit_eq_self_of_eval_inv`, `smulUnit_eq_self_of_const_mul_map`),
`thetaMinorAnalyticFn`, `MinorUnitInvProp`, and `exists_minor_tube_qSeries`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing
  MonoidalCategory NumberField NumberField.InfinitePlace TauCeti TauCeti.AlgebraicGeometry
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
  New New.PointFn
open scoped Asymptotics Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section TubeQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma norm_eF_le_of_im_le {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (ν : PosSupport M) {τ₁ τ₂ : HilbertHalfSpace F} (h : ∀ w, (τ₁ w).im ≤ (τ₂ w).im) :
    ‖eF ν.1 τ₂‖ ≤ ‖eF ν.1 τ₁‖ := by
  have hν (w : InfinitePlace F) : 0 ≤ realEmb w ν.1 := ν.2.2.elim
    (fun h0 ↦ by rw [h0, map_zero]) (fun htp ↦ (NumberField.isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w)).le)
  simp only [eF, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hre (τ : HilbertHalfSpace F) :
      (2 * Real.pi * Complex.I * ((realEmb w ν.1 : ℂ) * (τ w : ℂ))).re =
        -(2 * Real.pi * realEmb w ν.1 * (τ w).im) := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hre τ₂, hre τ₁, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (h w) (by have := hν w; positivity)

/-- Absolute convergence of a `FormalQSeries` at a single point `τ₁` gives convergence on the tube
`{Im τ > max_w Im (τ₁ w)}`. -/
lemma qSeriesEvalP3_on_tube_of_pt {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {τ₁ : HilbertHalfSpace F} {v₁ : ℂ} (hq : QSeriesEvalP3 q τ₁ v₁) :
    let Y₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace F ↦ (τ₁ w).im)
    0 ≤ Y₁ ∧ ∀ τ : HilbertHalfSpace F, (∀ w, Y₁ < (τ w).im) →
      QSeriesEvalP3 q τ (∑' ν : PosSupport M, q.coeff ν * eF ν.1 τ) := by
  intro Y₁
  refine ⟨(τ₁ Finset.univ_nonempty.choose).im_pos.le.trans
    (Finset.le_sup' (fun w : InfinitePlace F ↦ (τ₁ w).im) (Finset.mem_univ _)), fun τ hτ ↦ ?_⟩
  have hnorm : Summable (fun ν : PosSupport M ↦ ‖q.coeff ν * eF ν.1 τ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
      rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (norm_eF_le_of_im_le ν fun w ↦
        (Finset.le_sup' (fun u : InfinitePlace F ↦ (τ₁ u).im) (Finset.mem_univ w)).trans (hτ w).le) (norm_nonneg _)) hq.1
  exact ⟨hnorm, hnorm.of_norm.hasSum⟩

/-- A function given by a `QSeriesEvalP3` on `cuspTubeSet F Y₀` is complex-differentiable there. -/
lemma differentiableOn_tube_of_qSeriesEvalP3 {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q : FormalQSeries F M ℂ} {f : HilbertHalfSpace F → ℂ}
    (hq : ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 q τ (f τ)) :
    DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦ f (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (cuspTubeSet F Y₀) := by
  have hconv : IsConvergentQSeries (shiftQSeriesHom Y₀ M q) (fun τ ↦ f (shiftIm Y₀ hY₀ τ)) :=
    fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ q τ _).mp
      (hq _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
  have hdiff := differentiableOn_of_isConvergentQSeries hconv
  let unsh : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) := fun z w ↦ z w - (Y₀ : ℂ) * Complex.I
  have hunsh_diff : Differentiable ℂ unsh :=
    differentiable_pi.mpr fun w ↦ (differentiable_apply w).sub (differentiable_const _)
  have hunsh_maps : Set.MapsTo unsh (cuspTubeSet F Y₀) (halfSpaceSet F) := fun z hz w ↦ by
    change 0 < (z w - (Y₀ : ℂ) * Complex.I).im
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [hz w]
  refine (hdiff.comp hunsh_diff.differentiableOn hunsh_maps).congr fun z hz ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1; funext w; apply UpperHalfPlane.ext
  have him : 0 < (z w - (Y₀ : ℂ) * Complex.I).im := hunsh_maps hz w
  change (UpperHalfPlane.ofComplex (z w) : ℂ) =
    (UpperHalfPlane.ofComplex (z w - (Y₀ : ℂ) * Complex.I) : ℂ) + (Y₀ : ℂ) * Complex.I
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w)),
    UpperHalfPlane.ofComplex_apply_of_im_pos him, sub_add_cancel]

/-- Uniqueness of formal `q`-series evaluating to the same function on a cusp tube. -/
lemma qSeries_eq_of_eval_on_tube {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q₁ q₂ : FormalQSeries F M ℂ} {f : HilbertHalfSpace F → ℂ}
    (h₁ : ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 q₁ τ (f τ))
    (h₂ : ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 q₂ τ (f τ)) :
    q₁ = q₂ := by
  let s := shiftQSeriesHom Y₀ M
  have hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) (s (q₁ - q₂)))
      (fun τ ↦ f (shiftIm Y₀ hY₀ τ) - f (shiftIm Y₀ hY₀ τ)) := by
    rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) (s (q₁ - q₂)) = s q₁ - s q₂ by
      rw [map_sub]; exact FormalQSeries.ext rfl]
    refine IsConvergentQSeries.sub ?_ ?_
    · exact fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ q₁ τ _).mp
        (h₁ _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
    · exact fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ q₂ τ _).mp
        (h₂ _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
  have hs0 : s (q₁ - q₂) = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective hconv
      (τ₀ := fun _ ↦ UpperHalfPlane.I) (Filter.Eventually.of_forall fun _ ↦ sub_self _)
  exact sub_eq_zero.mp (shiftQSeriesHom_injective Y₀ M (hs0.trans (map_zero s).symm))

/-- Scaling `τ ∈ ℍ^g` by a totally positive unit `u ∈ 𝓞_F^{×,+}`. -/
def scaleUnitTau (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (τ : HilbertHalfSpace F) : HilbertHalfSpace F :=
  fun w ↦ ⟨(realEmb w ((u : 𝓞 F) : F) : ℂ) * (τ w : ℂ), by
    rw [Complex.im_ofReal_mul]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp
      (NumberField.mem_totallyPositiveIntegerUnits.mp hu) w (IsTotallyReal.isReal w)) (τ w).im_pos⟩

lemma smulUnit_eq_self_of_eval_inv {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hq : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, QSeriesEvalP3 q τ (Ffn τ))
    (hinv : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, Ffn (scaleUnitTau u hu τ) = Ffn τ) :
    FormalQSeries.smulUnit u hu q = q := by
  obtain ⟨Y₀, hY₀, htube⟩ := exists_tube_of_eventually_atImInfty (hq.and hinv)
  have hu_pos (w : InfinitePlace F) : 0 < realEmb w ((u : 𝓞 F) : F) :=
    NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu) w (IsTotallyReal.isReal w)
  let Y₁ : ℝ := max Y₀ (Finset.univ.sup' Finset.univ_nonempty
    fun w : InfinitePlace F ↦ Y₀ / realEmb w ((u : 𝓞 F) : F))
  have hY₁ : 0 ≤ Y₁ := hY₀.trans (le_max_left _ _)
  let hinv_u : u⁻¹ ∈ NumberField.totallyPositiveIntegerUnits (K := F) := inv_mem hu
  have hinv_smul (a b : (𝓞 F)ˣ) (ha : a ∈ NumberField.totallyPositiveIntegerUnits (K := F))
      (hb : b ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (hab : a * b = 1) (x : PosSupport M) :
      PosSupport.smulUnit a ha (PosSupport.smulUnit b hb x) = x := Subtype.ext <| by
    change ((a : 𝓞 F) : F) * (((b : 𝓞 F) : F) * x.1) = x.1
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, hab, Units.val_one, map_one, one_mul]
  let eqv : PosSupport M ≃ PosSupport M :=
    ⟨PosSupport.smulUnit u hu, PosSupport.smulUnit u⁻¹ hinv_u,
     hinv_smul u⁻¹ u hinv_u hu (inv_mul_cancel u),
     hinv_smul u u⁻¹ hu hinv_u (mul_inv_cancel u)⟩
  have hterm (τ : HilbertHalfSpace F) (μ : PosSupport M) :
      (FormalQSeries.smulUnit u hu q).coeff (eqv μ) * eF (eqv μ).1 τ =
        q.coeff μ * eF μ.1 (scaleUnitTau u hu τ) := by
    have hc : (FormalQSeries.smulUnit u hu q).coeff (eqv μ) = q.coeff μ :=
      congrArg q.coeff (eqv.left_inv μ)
    rw [hc]; congr 1; simp only [eF, scaleUnitTau]; congr 2
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change (realEmb w (((u : 𝓞 F) : F) * μ.1) : ℂ) * (τ w : ℂ) =
      (realEmb w μ.1 : ℂ) * ((realEmb w ((u : 𝓞 F) : F) : ℂ) * (τ w : ℂ))
    rw [map_mul, Complex.ofReal_mul]; ring
  refine qSeries_eq_of_eval_on_tube hY₁ (f := Ffn) (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ (htube τ fun w ↦ (le_max_left _ _).trans_lt (hτ w)).1)
  have hτ_u (w : InfinitePlace F) : Y₀ < (scaleUnitTau u hu τ w).im := by
    change Y₀ < ((realEmb w ((u : 𝓞 F) : F) : ℂ) * (τ w : ℂ)).im
    rw [Complex.im_ofReal_mul, UpperHalfPlane.coe_im]
    have hlt : Y₀ / realEmb w ((u : 𝓞 F) : F) < (τ w).im :=
      ((Finset.le_sup' (fun v ↦ Y₀ / realEmb v ((u : 𝓞 F) : F)) (Finset.mem_univ w)).trans
        (le_max_right _ _)).trans_lt (hτ w)
    have := (div_lt_iff₀ (hu_pos w)).mp hlt; linarith
  have hq_u := (htube (scaleUnitTau u hu τ) hτ_u).1
  have heq := (htube τ fun w ↦ (le_max_left _ _).trans_lt (hτ w)).2
  rw [← heq]
  exact ⟨(eqv.summable_iff).mp (hq_u.1.congr fun μ ↦ by dsimp only [Function.comp_apply]; rw [hterm τ μ]),
    (eqv.hasSum_iff).mp (hq_u.2.congr_fun fun μ ↦ by dsimp only [Function.comp_apply]; rw [hterm τ μ])⟩

lemma smulUnit_eq_self_of_const_mul_map {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] {φ : O →+* ℂ} (hφ : Function.Injective φ)
    {C : ℂˣ} {f : FormalQSeries F M ℂ} {h : FormalQSeries F M O}
    (hf : f = FormalQSeries.constHom (C : ℂ) * TateCuspData.mapFormalQSeries φ h)
    {u : (𝓞 F)ˣ} {hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)}
    (hinv : FormalQSeries.smulUnit u hu f = f) :
    FormalQSeries.smulUnit u hu h = h := by
  ext ν; apply hφ; apply mul_left_cancel₀ C.ne_zero
  have h1 := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff ν) hinv
  change f.coeff (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν) = f.coeff ν at h1
  rw [hf, coeff_constHom_mul_q, coeff_constHom_mul_q] at h1
  exact h1

end TubeQSeries

section MinorAnalytic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Normalized complex analytic minor function `rmCoordSign * θ₀(γ'•τ)⁻² * det(∂_z(θ_{m l}/θ₀)(0))`
matching `θ₀⁻¹ ^ 2 * eval_m` on `{LandsIn (X.ηU (γ'•τ)) (rmThetaOpen X 0)}`. -/
def thetaMinorAnalyticFn (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (γ' : GL (Fin 2) F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    (τ : HilbertHalfSpace F) : ℂ :=
  (RMChartMinorCtx.rmCoordSign F : ℂ) *
    ((rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ' • τ) 0 0)⁻¹ ^ 2 *
      Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
        fderiv ℂ (fun z ↦
          rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ' • τ) (m l) z /
          rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ' • τ) 0 z)
          0 (Pi.single (rmPlaceEquiv F i) 1)))

/-- Unit-invariance condition on the complex analytic theta minor `thetaMinorAnalyticFn` for
`u ∈ U_grp`. Needed because `OrbitCuspParams.hunit_inv` only exposes `X.ηU` invariance and does not
record the `2 ∣ C_unit` theta-null factor-of-automorphy triviality. -/
def MinorUnitInvProp (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (γ' : GL (Fin 2) F) (U_grp : Subgroup (𝓞 F)ˣ)
    (hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)) : Prop :=
  ∀ (u : U_grp) (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)),
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      thetaMinorAnalyticFn M c γ' m (scaleUnitTau u.1 (hU u.2) τ) =
        thetaMinorAnalyticFn M c γ' m τ

private lemma mobius_pullback_bir (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (B : BirationalFiniteToAbelianData U c) (γ' : GL (Fin 2) F) (hγ' : γ' ∈ GL2Plus F) :
    ∃ (H_γ : (InfinitePlace F → ℂ) → ℂ) (z_pre : InfinitePlace F → ℂ),
      DifferentiableOn ℂ H_γ (halfSpaceSet F) ∧
      z_pre ∈ halfSpaceSet F ∧ H_γ z_pre ≠ 0 ∧
      ∀ τ : HilbertHalfSpace F, H_γ (fun w ↦ (τ w : ℂ)) = B.H_bir (fun w ↦ ((γ' • τ) w : ℂ)) := by
  let M_mob (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ :=
    UpperHalfPlane.num (toGLReal w γ') (z w) / UpperHalfPlane.denom (toGLReal w γ') (z w)
  have hM_maps : Set.MapsTo M_mob (halfSpaceSet F) (halfSpaceSet F) := fun z hz w ↦ by
    let τ : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (z v)
    have hτ : (τ w : ℂ) = z w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w))
    change 0 < (M_mob z w).im
    rw [show M_mob z w = ((toGLReal w γ' • τ w : UpperHalfPlane) : ℂ) by
      rw [UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ' w), hτ]]
    exact (toGLReal w γ' • τ w).im_pos
  have hM_an : ∀ z ∈ halfSpaceSet F, AnalyticAt ℂ M_mob z := fun z hz ↦ by
    rw [analyticAt_pi_iff]; intro w
    have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w).analyticAt z
    exact ((analyticAt_const.mul hp).add analyticAt_const).div
      ((analyticAt_const.mul hp).add analyticAt_const)
      (UpperHalfPlane.denom_ne_zero_of_im _ (hz w).ne')
  have hM_smul (τ : HilbertHalfSpace F) :
      M_mob (fun w ↦ (τ w : ℂ)) = fun w ↦ ((γ' • τ) w : ℂ) := funext fun w ↦
    (UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ' w) (τ w)).symm
  let τ_pre : HilbertHalfSpace F := γ'⁻¹ • (U.G.X c).τ₀
  refine ⟨fun z ↦ B.H_bir (M_mob z), fun w ↦ (τ_pre w : ℂ),
    fun z hz ↦ ((B.hH_an (M_mob z) (hM_maps hz)).comp (hM_an z hz)).differentiableAt.differentiableWithinAt,
    fun w ↦ (τ_pre w).im_pos, ?_, fun τ ↦ congrArg B.H_bir (hM_smul τ)⟩
  change B.H_bir (M_mob (fun w ↦ (τ_pre w : ℂ))) ≠ 0
  rw [hM_smul τ_pre, show γ' • τ_pre = (U.G.X c).τ₀ by
    dsimp only [τ_pre]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]]
  exact B.hH_τ₀

omit [NumberField.IsTotallyReal F] in
private lemma isBigO_one_of_pow_tendsto {N : ℕ} (hN : 0 < N) {Ffn Gfn : HilbertHalfSpace F → ℂ}
    {c₀ : ℂˣ} {L : ℂ} (hpow : ∀ᶠ τ in atImInfty, (c₀ : ℂ) * (Ffn τ) ^ N = Gfn τ)
    (ht : Tendsto Gfn atImInfty (𝓝 L)) :
    Ffn =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  have hbd : ∀ᶠ τ in atImInfty, ‖Gfn τ‖ ≤ ‖L‖ + 1 := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds L zero_lt_one)] with τ hτ
    linarith [norm_sub_norm_le (Gfn τ) L, (by simpa [Metric.mem_ball, dist_eq_norm] using hτ : ‖Gfn τ - L‖ < 1)]
  let K : ℝ := ‖(c₀ : ℂ)⁻¹‖ * (‖L‖ + 1)
  refine Asymptotics.IsBigO.of_bound (max 1 K) ?_
  filter_upwards [hpow, hbd] with τ hp hg; rw [norm_one, mul_one]
  by_cases h1 : ‖Ffn τ‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · have hfn : (Ffn τ) ^ N = (c₀ : ℂ)⁻¹ * Gfn τ := by rw [← hp, inv_mul_cancel_left₀ c₀.ne_zero]
    calc ‖Ffn τ‖ ≤ ‖(Ffn τ) ^ N‖ := by rw [norm_pow]; exact le_self_pow₀ (not_le.mp h1).le hN.ne'
      _ = ‖(c₀ : ℂ)⁻¹‖ * ‖Gfn τ‖ := by rw [hfn, norm_mul]
      _ ≤ max 1 K := (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans (le_max_right _ _)

/-- Recovers the complex formal `q`-series `f_m : FormalQSeries F M_hi ℂ` for a single minor `m`,
together with its Koecher `N`-th power relation, cyclotomic cleared-denominator relation, and
`atImInfty` evaluation to `thetaMinorAnalyticFn`. -/
theorem exists_minor_tube_qSeries
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    (cp : OrbitCuspParams U.G 𝔫 c₀ g) (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    (B : BirationalFiniteToAbelianData U (orbitClass 𝔫 c₀ k.2))
    (m : Fin (Module.finrank ℚ F) → OrbitT U.G (orbitClass 𝔫 c₀ k.2))
    {N : ℕ} (hN : 0 < N) (c_koe : ℂˣ) (q_g : FormalQSeries F M_hi ℂ)
    (hlands : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      New.LandsIn ((U.G.X (orbitClass 𝔫 c₀ k.2)).ηU
        ((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ))
        (rmThetaOpen (U.G.X (orbitClass 𝔫 c₀ k.2)) 0))
    (hg_pow : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      B.H_bir (fun w ↦ (((E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) • τ) w : ℂ)) ≠ 0 →
      QSeriesEvalP3 q_g τ
        ((c_koe : ℂ) * (thetaMinorAnalyticFn U.G (orbitClass 𝔫 c₀ k.2)
          (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)) m τ) ^ N)) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g)
    ∃ (f_m : FormalQSeries F M_hi ℂ) (c_b : ℂ) (N₀ D₀ : FormalQSeries F M_hi ℂ),
      D₀ ≠ 0 ∧
      (∀ ν, N₀.coeff ν ∈ Subring.closure ({zetaC cp.D} : Set ℂ)) ∧
      (∀ ν, D₀.coeff ν ∈ Subring.closure ({zetaC cp.D} : Set ℂ)) ∧
      D₀ * f_m = FormalQSeries.constHom c_b * N₀ ∧
      f_m ^ N = FormalQSeries.constHom ((c_koe : ℂ)⁻¹) * q_g ∧
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        QSeriesEvalP3 f_m τ (thetaMinorAnalyticFn U.G c_k γ' m τ) := by
  classical
  intro c_k γ'
  let Ffn := thetaMinorAnalyticFn U.G c_k γ' m
  have hγ'_gl2 : γ' ∈ GL2Plus F :=
    Subgroup.mul_mem _ (E12_mem_GL2Plus _) (Subgroup.mul_mem _ (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k.1 k.2) hg_gl2)
  obtain ⟨cb0, N_m, D_m, n_fn, d_fn, hN_mem, hD_mem, hN_conv, hD_conv, hbru⟩ :=
    bruhat_minor_cyclotomic_ratio hg_gl2 cp k m
  obtain ⟨H_γ, z_pre, hH_diff, hz_pre, hH_ne, hH_eq⟩ := mobius_pullback_bir U c_k B γ' hγ'_gl2
  obtain ⟨Y₀, hY₀, htube₀⟩ := exists_tube_of_eventually_atImInfty (hlands.and hg_pow)
  obtain ⟨τ₁, hτ₁, hH₁⟩ := exists_pt_in_tube_of_differentiableOn_ne_zero hY₀ hH_diff hz_pre hH_ne
  have hq_g1 : QSeriesEvalP3 q_g τ₁ ((c_koe : ℂ) * (Ffn τ₁) ^ N) :=
    (htube₀ τ₁ hτ₁).2 (by rwa [← hH_eq τ₁])
  obtain ⟨hY₁, hqg_tube⟩ := qSeriesEvalP3_on_tube_of_pt hq_g1
  let Y₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace F ↦ (τ₁ w).im)
  let Y₂ : ℝ := max Y₀ Y₁
  have hY₂ : 0 ≤ Y₂ := hY₀.trans (le_max_left _ _)
  let g_fn (τ : HilbertHalfSpace F) : ℂ := ∑' ν : PosSupport M_hi, q_g.coeff ν * eF ν.1 τ
  have hqg₂ (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₂ < (τ w).im) : QSeriesEvalP3 q_g τ (g_fn τ) :=
    hqg_tube τ fun w ↦ (le_max_right _ _).trans_lt (hτ w)
  have hd_ne₂ (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₂ < (τ w).im) : d_fn τ ≠ 0 := by
    have hL := (htube₀ τ fun w ↦ (le_max_left _ _).trans_lt (hτ w)).1
    exact (hbru τ (thetaCoord_ne_zero_of_landsIn_rmThetaOpen (U.G.X c_k) 0 hL)).1
  let c_b : ℂ := (RMChartMinorCtx.rmCoordSign F : ℂ) * (cb0 : ℂ)
  have hmul₂ (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₂ < (τ w).im) :
      d_fn τ * Ffn τ = c_b * n_fn τ := by
    have hL := (htube₀ τ fun w ↦ (le_max_left _ _).trans_lt (hτ w)).1
    have h2 := (hbru τ (thetaCoord_ne_zero_of_landsIn_rmThetaOpen (U.G.X c_k) 0 hL)).2
    dsimp only [Ffn, thetaMinorAnalyticFn, c_b]
    rw [mul_left_comm (d_fn τ), h2, mul_assoc]
  have hof_im {z : InfinitePlace F → ℂ} (hz : z ∈ cuspTubeSet F Y₂) (w : InfinitePlace F) :
      Y₂ < (UpperHalfPlane.ofComplex (z w)).im := by
    change Y₂ < (UpperHalfPlane.ofComplex (z w) : ℂ).im
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hY₂.trans_lt (hz w))]; exact hz w
  have hF_diff : DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦ Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (cuspTubeSet F Y₂) := by
    have hn_d := (differentiableOn_of_isConvergentQSeries hN_conv).mono (cuspTubeSet_subset_halfSpaceSet hY₂)
    have hd_d := (differentiableOn_of_isConvergentQSeries hD_conv).mono (cuspTubeSet_subset_halfSpaceSet hY₂)
    refine ((hn_d.const_mul c_b).mul (hd_d.inv fun z hz ↦ hd_ne₂ _ (hof_im hz))).congr fun z hz ↦ ?_
    rw [← div_eq_mul_inv]
    exact (eq_div_iff (hd_ne₂ _ (hof_im hz))).mpr (by rw [mul_comm]; exact hmul₂ _ (hof_im hz))
  have hg_diff := differentiableOn_tube_of_qSeriesEvalP3 hY₂ hqg₂
  have hpow_z := eqOn_tube_of_ne_zero_differentiableOn hY₂ hH_diff hz_pre hH_ne
    (((hF_diff.pow N).const_mul (c_koe : ℂ)).sub hg_diff) fun z hz hHz ↦ by
      let τz : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hcoe : (fun w ↦ (τz w : ℂ)) = z := funext fun w ↦
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hY₂.trans_lt (hz w)))
      have hτz : ∀ w, Y₂ < (τz w).im := hof_im hz
      have hbir : B.H_bir (fun w ↦ ((γ' • τz) w : ℂ)) ≠ 0 := by rw [← hH_eq τz, hcoe]; exact hHz
      have he1 := (htube₀ τz fun w ↦ (le_max_left _ _).trans_lt (hτz w)).2 hbir
      exact sub_eq_zero.mpr (he1.2.unique (hqg₂ τz hτz).2)
  have hpow₂ (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₂ < (τ w).im) : (c_koe : ℂ) * (Ffn τ) ^ N = g_fn τ := by
    have hv := hpow_z (fun w ↦ (τ w : ℂ)) hτ
    have hof : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ := funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simp only [Pi.sub_apply, Pi.pow_apply, hof] at hv; exact sub_eq_zero.mp hv
  have hF_bdd : Ffn =O[atImInfty] fun _ ↦ (1 : ℂ) :=
    isBigO_one_of_pow_tendsto hN (eventually_atImInfty_of_tube hpow₂)
      (tendsto_atImInfty_of_qSeriesEvalP3_on_tube hY₂ hqg₂)
  let N₀ := formalQSeriesOfLe hM ℂ N_m
  let D₀ := formalQSeriesOfLe hM ℂ D_m
  have hN₀_conv : IsConvergentQSeries N₀ n_fn := fun τ ↦ qSeriesEvalP3_formalQSeriesOfLe hM N_m (hN_conv τ)
  have hD₀_conv : IsConvergentQSeries D₀ d_fn := fun τ ↦ qSeriesEvalP3_formalQSeriesOfLe hM D_m (hD_conv τ)
  have hD₀_ne : D₀ ≠ 0 := fun h0 ↦ by
    let τc : HilbertHalfSpace F := fun _ ↦ ⟨((Y₂ + 1 : ℝ) : ℂ) * Complex.I, by simp; linarith⟩
    exact hd_ne₂ τc (fun _ ↦ by simp [τc]) ((hD₀_conv τc).2.unique (by rw [h0]; simp))
  obtain ⟨f_m, hrat, hf_tube⟩ := exists_qSeries_of_cleared_denom_on_tube hY₂ hD₀_ne hD₀_conv
    (hasSum_formalQSeries_mul (isConvergentQSeries_constHom c_b) hN₀_conv) hF_diff hF_bdd hmul₂
  have hofLe_mem {Q : FormalQSeries F cp.M_big ℂ}
      (hQ : ∀ ν, Q.coeff ν ∈ Subring.closure ({zetaC cp.D} : Set ℂ)) (μ : PosSupport M_hi) :
      (formalQSeriesOfLe hM ℂ Q).coeff μ ∈ Subring.closure ({zetaC cp.D} : Set ℂ) := by
    change (if h : μ.1 ∈ (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) then Q.coeff ⟨μ.1, h, μ.2.2⟩ else 0) ∈ _
    split_ifs with h <;> [exact hQ _; exact (Subring.closure _).zero_mem]
  have hpow_q : f_m ^ N = FormalQSeries.constHom ((c_koe : ℂ)⁻¹) * q_g :=
    qSeries_eq_of_eval_on_tube hY₂ (f := fun τ ↦ (Ffn τ) ^ N)
      (fun τ hτ ↦ qSeriesEvalP3_pow (hf_tube τ hτ) N)
      (fun τ hτ ↦ by
        have h1 := qSeriesEvalP3_constHom_mul_p3 ((c_koe : ℂ)⁻¹) (hqg₂ τ hτ)
        rwa [← hpow₂ τ hτ, inv_mul_cancel_left₀ c_koe.ne_zero] at h1)
  exact ⟨f_m, c_b, N₀, D₀, hD₀_ne, hofLe_mem hN_mem, hofLe_mem hD_mem, hrat, hpow_q,
    eventually_atImInfty_of_tube hf_tube⟩

end MinorAnalytic

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
