module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianQSeries
public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermiteDoublePoisson
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.LeadingTerm
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonOne
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# `z`-Derivative of Level Theta Ratios and `E₂₁(c)` Coordinate `q`-Series (`BruhatThetaZDeriv`)

1. `rmThetaAbDeriv_zero_zero`: `rmThetaAbDeriv e n 0 0 w₀ τ = 0` by `x ↦ -x` oddness.
2. `fderiv_thetaRatio_eq_rmThetaAbDeriv`: computes `fderiv ℂ (θ_s / θ₀) 0 (Pi.single w₀ 1)` in terms
   of `rmThetaAbDeriv` via `rmLevelThetaCoord_periodMap_eq_rmThetaAb` and `ℚ`-density.
3. `intBasisEmbMatrix`, `det_intBasisEmbMatrix_ne_zero`, `e21ThetaDerivCoordQSeries`, and
   `isConvergentQSeries_e21ThetaDerivCoordQSeries`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section ThetaRatioZDeriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `rmThetaAbDeriv e n 0 0 w₀ τ = 0` by `x ↦ -x` symmetry. -/
lemma rmThetaAbDeriv_zero_zero (e : F) (n : ℕ) (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F) :
    rmThetaAbDeriv e n 0 0 w₀ τ = 0 := by
  have hneg : rmThetaAbDeriv e n 0 0 w₀ τ = -rmThetaAbDeriv e n 0 0 w₀ τ := by
    dsimp only [rmThetaAbDeriv]
    conv_lhs => rw [← (Equiv.neg (𝓞 F)).tsum_eq]
    rw [← tsum_neg]
    exact tsum_congr fun x ↦ by
      simp only [Equiv.neg_apply, add_zero, map_neg, Complex.ofReal_neg, neg_mul, rmThetaTerm,
        map_zero, Complex.ofReal_zero, mul_zero, add_zero, neg_sq]
  exact (mul_eq_zero.mp (show (2 : ℂ) * rmThetaAbDeriv e n 0 0 w₀ τ = 0 by linear_combination hneg)).resolve_left two_ne_zero

private lemma rmThetaTerm_real_norm {e : F} (n : ℕ) (τ : HilbertHalfSpace F) (a : F)
    (b₁ b₂ : InfinitePlace F → ℝ) (x : 𝓞 F) :
    ‖rmThetaTerm e n τ a (fun w ↦ (b₁ w : ℂ)) x‖ = ‖rmThetaTerm e n τ a (fun w ↦ (b₂ w : ℂ)) x‖ := by
  simp only [rmThetaTerm, Complex.norm_exp]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hc : ((n : ℝ) * realEmb w e : ℂ) = (((n : ℝ) * realEmb w e : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]; simp [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_im]

/-- Real derivative of `t ↦ rmClassicalTheta e n τ a (b + t • v)` on `(-1, 1)`. -/
lemma hasDerivAt_rmClassicalTheta_real_shift {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : F) (b v : InfinitePlace F → ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ rmClassicalTheta e n τ a (fun w ↦ ((b w + t * v w : ℝ) : ℂ)))
      (∑' x : 𝓞 F, (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) * (v w : ℂ)) *
        rmThetaTerm e n τ a (fun w ↦ ((b w + t₀ * v w : ℝ) : ℂ)) x) t₀ := by
  let bd (x : 𝓞 F) : ℝ := 2 * Real.pi * ∑ w : InfinitePlace F,
    ‖((n : ℝ) * realEmb w e : ℂ)‖ * |v w| *
      ‖(realEmb w ((x : F) + a) : ℂ) * rmThetaTerm e n τ a (fun u ↦ (realEmb u (0 : F) : ℂ)) x‖
  have hbd_summ : Summable bd :=
    (summable_sum fun w _ ↦
      (summable_rmThetaAbDeriv_term_norm he hn a 0 w τ).mul_left _).mul_left (2 * Real.pi)
  refine hasDerivAt_tsum_of_isPreconnected (F := ℂ)
    (g := fun (x : 𝓞 F) (s : ℝ) ↦ rmThetaTerm e n τ a (fun w ↦ ((b w + s * v w : ℝ) : ℂ)) x)
    (g' := fun (x : 𝓞 F) (s : ℝ) ↦ (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) * (v w : ℂ)) *
      rmThetaTerm e n τ a (fun w ↦ ((b w + s * v w : ℝ) : ℂ)) x)
    hbd_summ isOpen_Ioo isPreconnected_Ioo
    (fun x s _ ↦ ?_) (fun x s _ ↦ ?_) ht₀ (summable_rmThetaTerm he hn τ a _) ht₀
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (w : InfinitePlace F) _ ↦
      (((((hasDerivAt_id s).mul_const (v w)).const_add (b w)).ofReal_comp.const_mul
        (2 * (realEmb w ((x : F) + a) : ℂ))).const_add
        ((realEmb w ((x : F) + a) : ℂ) ^ 2 * (τ w : ℂ))).const_mul ((n : ℝ) * realEmb w e : ℂ)
    exact ((hsum.const_mul (Real.pi * Complex.I)).congr_deriv (by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; simp; ring)).cexp.congr_deriv
      (mul_comm _ _)
  · rw [norm_mul, rmThetaTerm_real_norm n τ a _ (fun u ↦ realEmb u (0 : F)) x,
      norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ w, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) * (v w : ℂ)‖ * _
        ≤ (∑ w, ‖((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) * (v w : ℂ)‖) * _ :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring

lemma rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) (τ : HilbertHalfSpace F) :
    rmLevelThetaCoord P e n r τ s 0 =
      rmShiftPhase P e n r 0 s *
        rmThetaAb e n ((r : F) * rmLevelU0 P e (r * r * n) s)
          ((r : F) * rmLevelU1 P e (r * r * n) s) τ := by
  have h := rmLevelThetaCoord_periodMap_eq_rmThetaAb P he hn hr 0 0 s τ
  have hpm : rmPeriodMap τ ![(0 : F), 0] = 0 := by ext w; simp [rmPeriodMap]
  have hsc : rmShiftScaleFactor e (r * r * n) 0 0 τ = 1 := by simp [rmShiftScaleFactor, hpm, rmGaussFactor]
  rw [hpm, hsc, one_mul, zero_add, zero_add] at h; exact h

lemma rmShiftPhase_zero_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) :
    rmShiftPhase P e n r 0 0 = 1 := by
  simp [rmShiftPhase, rmLevelU0, rmLevelU1]

/-- Exact formula for `fderiv ℂ (θ_s / θ₀) 0 (Pi.single w₀ 1)` in terms of `rmThetaAbDeriv`. -/
theorem fderiv_thetaRatio_eq_rmThetaAbDeriv (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) (τ : HilbertHalfSpace F)
    (hθ₀ : rmLevelThetaCoord P e n r τ 0 0 ≠ 0) (w₀ : InfinitePlace F) :
    fderiv ℂ (fun z ↦ rmLevelThetaCoord P e n r τ s z / rmLevelThetaCoord P e n r τ 0 z)
        0 (Pi.single w₀ 1) =
      (rmLevelThetaCoord P e n r τ 0 0)⁻¹ * rmShiftPhase P e n r 0 s *
        (2 * Real.pi * Complex.I * (r : ℂ) * ((n : ℝ) * realEmb w₀ e : ℂ)) *
        rmThetaAbDeriv e n ((r : F) * rmLevelU0 P e (r * r * n) s)
          ((r : F) * rmLevelU1 P e (r * r * n) s) w₀ τ := by
  let θs := rmLevelThetaCoord P e n r τ s; let θ0 := rmLevelThetaCoord P e n r τ 0
  let a := (r : F) * rmLevelU0 P e (r * r * n) s; let b := (r : F) * rmLevelU1 P e (r * r * n) s
  let Ps := rmShiftPhase P e n r 0 s
  have hθs_d := (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s).1; have hθ0_d := (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ 0).1
  have hlin (v : F) : ∑ w : InfinitePlace F, (realEmb w v : ℂ) *
      (fderiv ℂ (fun z ↦ θs z / θ0 z) 0 (Pi.single w 1) -
        (θ0 0)⁻¹ * Ps * (2 * Real.pi * Complex.I * (r : ℂ) * ((n : ℝ) * realEmb w e : ℂ)) *
          rmThetaAbDeriv e n a b w τ) = 0 := by
    let vC : RMComplexSpace F := fun w ↦ (realEmb w v : ℂ)
    let rv (w : InfinitePlace F) : ℝ := (r : ℝ) * realEmb w v
    let gs (t : ℝ) : ℂ := rmClassicalTheta e n τ a (fun w ↦ ((realEmb w b + t * rv w : ℝ) : ℂ))
    let g0 (t : ℝ) : ℂ := rmClassicalTheta e n τ 0 (fun w ↦ ((0 + t * rv w : ℝ) : ℂ))
    let fL (t : ℝ) : ℂ := θs ((t : ℂ) • vC) * g0 t; let fR (t : ℝ) : ℂ := Ps * (gs t * θ0 ((t : ℂ) • vC))
    have hθs_t (t : ℝ) : HasDerivAt (fun x : ℝ ↦ θs ((x : ℂ) • vC))
        (fderiv ℂ θs ((t : ℂ) • vC) vC) t :=
      (((hθs_d ((t : ℂ) • vC)).hasFDerivAt.comp_hasDerivAt (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).smul_const vC)).comp_ofReal).congr_deriv (by rw [one_smul])
    have hθ0_t (t : ℝ) : HasDerivAt (fun x : ℝ ↦ θ0 ((x : ℂ) • vC))
        (fderiv ℂ θ0 ((t : ℂ) • vC) vC) t :=
      (((hθ0_d ((t : ℂ) • vC)).hasFDerivAt.comp_hasDerivAt (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).smul_const vC)).comp_ofReal).congr_deriv (by rw [one_smul])
    have hgs_t {t} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :=
      hasDerivAt_rmClassicalTheta_real_shift he.2.1 hn.pos.ne' τ a (fun w ↦ realEmb w b) rv ht
    have hg0_t {t} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :=
      hasDerivAt_rmClassicalTheta_real_shift he.2.1 hn.pos.ne' τ 0 (fun _ ↦ 0) rv ht
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfL {t} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) := (hθs_t t).mul (hg0_t ht); have hfR {t} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) := ((hgs_t ht).mul (hθ0_t t)).const_mul Ps
    have hrat (q : ℚ) : fL (q : ℝ) = fR (q : ℝ) := by
      have hpm : rmPeriodMap τ ![0, (q : F) * v] = ((q : ℝ) : ℂ) • vC := by
        ext w; simp [rmPeriodMap, vC, map_mul, map_ratCast]
      have hs_eq := rmLevelThetaCoord_periodMap_eq_rmThetaAb P he hn hr 0 ((q : F) * v) s τ
      have h0_eq := rmLevelThetaCoord_periodMap_eq_rmThetaAb P he hn hr 0 ((q : F) * v) 0 τ
      rw [hpm, zero_add] at hs_eq h0_eq
      rw [rmShiftPhase_zero_zero, one_mul, show rmLevelU0 P e (r * r * n) 0 = 0 by simp [rmLevelU0],
        show rmLevelU1 P e (r * r * n) 0 = 0 by simp [rmLevelU1], mul_zero, add_zero] at h0_eq
      have hgs_q : gs (q : ℝ) = rmThetaAb e n a ((r : F) * ((q : F) * v + rmLevelU1 P e (r * r * n) s)) τ := by
        dsimp only [gs, rmThetaAb, b, rv]; congr 1; ext w
        simp [map_mul, map_add, map_natCast, map_ratCast]; ring
      have hg0_q : g0 (q : ℝ) = rmThetaAb e n 0 ((r : F) * ((q : F) * v)) τ := by
        dsimp only [g0, rmThetaAb, rv]; congr 1; ext w
        simp [map_mul, map_natCast, map_ratCast]; ring
      dsimp only [fL, fR, Ps, θs, θ0]; rw [hgs_q, hg0_q]
      refine mul_left_cancel₀ (rmShiftScaleFactor_ne_zero e (r * r * n) 0 ((q : F) * v) τ) ?_
      have hS := rmShiftScaleFactor e (r * r * n) 0 ((q : F) * v) τ
      linear_combination (rmThetaAb e n 0 ((r : F) * ((q : F) * v)) τ) * hs_eq -
        (rmShiftPhase P e n r 0 s * rmThetaAb e n a ((r : F) * ((q : F) * v + rmLevelU1 P e (r * r * n) s)) τ) * h0_eq
    have hd := deriv_zero_eq_of_rat_eq
      (fun t ht ↦ (hfL ht).deriv ▸ hfL ht) (fun t ht ↦ (hfR ht).deriv ▸ hfR ht)
      (hfL h0) (hfR h0) hrat
    have hg0_val : g0 0 = θ0 0 := by
      rw [show θ0 0 = _ from rmLevelThetaCoord_zero_zero_eq_rmThetaAb P he hn hr 0 τ,
        rmShiftPhase_zero_zero, one_mul]
      simp [g0, rmThetaAb, rmLevelU0, rmLevelU1]
    have hgs_val : Ps * gs 0 = θs 0 := by
      rw [show θs 0 = _ from rmLevelThetaCoord_zero_zero_eq_rmThetaAb P he hn hr s τ]
      simp [Ps, gs, a, b, rmThetaAb]
    have hg0_d0 : (∑' x : 𝓞 F, (2 * Real.pi * Complex.I * ∑ w,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + 0) : ℂ) * (rv w : ℂ)) *
        rmThetaTerm e n τ 0 (fun w ↦ ((0 + 0 * rv w : ℝ) : ℂ)) x) = 0 := by
      have hrew (x : 𝓞 F) :
          (2 * Real.pi * Complex.I * ∑ w,
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + 0) : ℂ) * (rv w : ℂ)) *
          rmThetaTerm e n τ 0 (fun w ↦ ((0 + 0 * rv w : ℝ) : ℂ)) x =
          ∑ w, (2 * Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (rv w : ℂ)) *
          ((realEmb w ((x : F) + 0) : ℂ) * rmThetaTerm e n τ 0 (fun u ↦ (realEmb u (0 : F) : ℂ)) x) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [show (fun u ↦ ((0 + 0 * rv u : ℝ) : ℂ)) = (fun u ↦ (realEmb u (0 : F) : ℂ)) by ext u; simp]; ring
      rw [tsum_congr hrew, Summable.tsum_finsetSum fun w _ ↦ (summable_rmThetaAbDeriv_term he.2.1 hn.pos.ne' 0 0 w τ).mul_left _]
      exact Finset.sum_eq_zero fun w _ ↦ by rw [tsum_mul_left]; change _ * rmThetaAbDeriv e n 0 0 w τ = 0; simp [rmThetaAbDeriv_zero_zero]
    have hgs_d0 : (∑' x : 𝓞 F, (2 * Real.pi * Complex.I * ∑ w,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) * (rv w : ℂ)) *
        rmThetaTerm e n τ a (fun w ↦ ((realEmb w b + 0 * rv w : ℝ) : ℂ)) x) =
        ∑ w, (realEmb w v : ℂ) * ((2 * Real.pi * Complex.I * (r : ℂ) * ((n : ℝ) * realEmb w e : ℂ)) *
          rmThetaAbDeriv e n a b w τ) := by
      have hrew (x : 𝓞 F) :
          (2 * Real.pi * Complex.I * ∑ w,
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) * (rv w : ℂ)) *
          rmThetaTerm e n τ a (fun w ↦ ((realEmb w b + 0 * rv w : ℝ) : ℂ)) x =
          ∑ w, ((realEmb w v : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) * ((n : ℝ) * realEmb w e : ℂ))) *
          ((realEmb w ((x : F) + a) : ℂ) * rmThetaTerm e n τ a (fun u ↦ (realEmb u b : ℂ)) x) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [zero_mul, add_zero, rv, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      rw [tsum_congr hrew, Summable.tsum_finsetSum fun w _ ↦ (summable_rmThetaAbDeriv_term he.2.1 hn.pos.ne' a b w τ).mul_left _]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [tsum_mul_left, mul_assoc]; rfl
    simp only [Complex.ofReal_zero, zero_smul] at hd
    dsimp only [g0, gs] at hg0_val hgs_val
    rw [hg0_val, hg0_d0, mul_zero, add_zero, mul_add,
      ← mul_assoc Ps (rmClassicalTheta _ _ _ _ _), hgs_val, hgs_d0] at hd
    have hquot : fderiv ℂ (fun z ↦ θs z / θ0 z) 0 vC =
        (θ0 0 * fderiv ℂ θs 0 vC - θs 0 * fderiv ℂ θ0 0 vC) / (θ0 0) ^ 2 := by
      let qfn : RMComplexSpace F → ℂ := fun z ↦ θs z / θ0 z
      have hq_d : DifferentiableAt ℂ qfn (((0 : ℝ) : ℂ) • vC) := ((hθs_d _).mul ((hθ0_d _).inv (by simpa [θ0] using hθ₀))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
      have hq1 := (hq_d.hasFDerivAt.comp_hasDerivAt ((0 : ℝ) : ℂ) ((hasDerivAt_id ((0 : ℝ) : ℂ)).smul_const vC)).comp_ofReal
      have heq := (hq1.congr_deriv (by rw [one_smul])).unique ((hθs_t 0).div (hθ0_t 0) (by simpa [θ0] using hθ₀))
      simp only [Complex.ofReal_zero, id_eq, zero_smul] at heq; rw [heq, mul_comm (fderiv ℂ θs 0 vC)]
    have hvC_sum : fderiv ℂ (fun z ↦ θs z / θ0 z) 0 vC =
        ∑ w : InfinitePlace F, (realEmb w v : ℂ) * fderiv ℂ (fun z ↦ θs z / θ0 z) 0 (Pi.single w 1) := by
      have hv : vC = ∑ w : InfinitePlace F, (realEmb w v : ℂ) • Pi.single w (1 : ℂ) := by
        ext u; simp [vC, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← hvC_sum, hquot]
    have hnum : θ0 0 * fderiv ℂ θs 0 vC - θs 0 * fderiv ℂ θ0 0 vC =
        Ps * ((∑ w, (realEmb w v : ℂ) * ((2 * Real.pi * Complex.I * (r : ℂ) * ((n : ℝ) * realEmb w e : ℂ)) *
          rmThetaAbDeriv e n a b w τ)) * θ0 0) := by linear_combination hd
    rw [hnum, show ∀ S : ℂ, Ps * (S * θ0 0) / (θ0 0) ^ 2 = ((θ0 0)⁻¹ * Ps) * S by
      intro S; field_simp [hθ₀], Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  exact sub_eq_zero.mp (eq_zero_of_sum_realEmb_eq_zero hlin w₀)

def intBasisFin (F : Type) [Field F] [NumberField F] :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F) :=
  (NumberField.RingOfIntegers.basis F).reindex (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis F),
      NumberField.RingOfIntegers.rank]))

/-- Embedding matrix `B_{i,j} = realEmb (rmPlaceEquiv F i) (intBasisFin F j)`. -/
def intBasisEmbMatrix (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ :=
  Matrix.of fun i j ↦ (realEmb (rmPlaceEquiv F i) ((intBasisFin F j : 𝓞 F) : F) : ℂ)

lemma det_intBasisEmbMatrix_ne_zero (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    (intBasisEmbMatrix F).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let cw (w : InfinitePlace F) : ℂ := c ((rmPlaceEquiv F).symm w)
  have hall_O (y : 𝓞 F) : ∑ w : InfinitePlace F, (realEmb w (y : F) : ℂ) * cw w = 0 := by
    let bO := intBasisFin F
    have hyF (w : InfinitePlace F) : (realEmb w (y : F) : ℂ) =
        ∑ j, (bO.repr y j : ℂ) * (realEmb w ((bO j : 𝓞 F) : F) : ℂ) := by
      conv_lhs => rw [← bO.sum_repr y]; simp [map_sum, zsmul_eq_mul]
    simp_rw [hyF, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hj := congrFun hc0 j
    simp only [Matrix.vecMul, dotProduct, intBasisEmbMatrix, Matrix.of_apply, Pi.zero_apply] at hj
    rw [show (∑ w, (realEmb w ((bO j : 𝓞 F) : F) : ℂ) * cw w) = 0 by
      rw [← (rmPlaceEquiv F).sum_comp]; simpa [cw, mul_comm] using hj, mul_zero]
  have hall_F (v : F) : ∑ w : InfinitePlace F, (realEmb w v : ℂ) * cw w = 0 := by
    let bQ := NumberField.integralBasis F
    have hvF (w : InfinitePlace F) : (realEmb w v : ℂ) =
        ∑ k, ((bQ.repr v k : ℚ) : ℂ) * (realEmb w ((NumberField.RingOfIntegers.basis F k : 𝓞 F) : F) : ℂ) := by
      conv_lhs => rw [← bQ.sum_repr v]
      simp [bQ, map_sum, Algebra.smul_def, NumberField.integralBasis_apply]
    simp_rw [hvF, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hall_O, mul_zero]
  have hcw := eq_zero_of_sum_realEmb_eq_zero hall_F
  exact hc_ne (funext fun i ↦ by simpa [cw] using hcw (rmPlaceEquiv F i))

/-- Integral-basis coordinate `q`-series for the `E₂₁(c)` expansion of `rmThetaAbDeriv` (without
the `(M_W)⁻¹` factors, so every coefficient lies in `ℤ[ζ_D]`). -/
def e21ThetaDerivCoordQSeries (e : F) (he : NumberField.IsTotallyPositive e) (n M_W : ℕ) (hn : n ≠ 0)
    (a b c : F) (M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (j : Fin (Module.finrank ℚ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : FormalQSeries F M_L ℂ where
  coeff ν := ∑ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)},
    ∑ m ∈ (finite_quadE21_fiber he hn x₀ ν.1).toFinset,
      (((intBasisFin F).repr ((M_W : 𝓞 F) * m + Quotient.out x₀) j : ℤ) : ℂ) *
        coeffE21Term e n M_W a b c m x₀

/-- Coordinate-wise `IsConvergentQSeries` for `e21ThetaDerivCoordQSeries` via `(intBasisEmbMatrix F)⁻¹`. -/
theorem isConvergentQSeries_e21ThetaDerivCoordQSeries {e : F} (he : NumberField.IsTotallyPositive e)
    {n M_W : ℕ} (hn : n ≠ 0) (hMW : 0 < M_W) (a b c : F) {M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hm_le : ∀ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}, ∀ m : 𝓞 F,
      quadE21 e n M_W m x₀ ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F))
    (j : Fin (Module.finrank ℚ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    IsConvergentQSeries (e21ThetaDerivCoordQSeries e he n M_W hn a b c M_L j)
      (fun τ ↦ (M_W : ℂ) * ∑ i : Fin (Module.finrank ℚ F),
        (intBasisEmbMatrix F)⁻¹ j i *
          ∑ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)},
            C_e21 e n M_W a b c x₀ *
              rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) (rmPlaceEquiv F i) τ) := by
  classical
  let g := Module.finrank ℚ F; let bO := intBasisFin F; let B := intBasisEmbMatrix F
  have hB_unit : IsUnit B.det := (det_intBasisEmbMatrix_ne_zero F).isUnit
  have hrepr_eq (y : 𝓞 F) :
      ((bO.repr y j : ℤ) : ℂ) = ∑ i : Fin g, B⁻¹ j i * (realEmb (rmPlaceEquiv F i) (y : F) : ℂ) := by
    let v : Fin g → ℂ := fun k ↦ ((bO.repr y k : ℤ) : ℂ)
    have hBv : B *ᵥ v = fun i ↦ (realEmb (rmPlaceEquiv F i) (y : F) : ℂ) := by
      ext i; simp only [Matrix.mulVec, dotProduct, B, intBasisEmbMatrix, Matrix.of_apply, v]
      conv_rhs => rw [← bO.sum_repr y]
      simp [map_sum, zsmul_eq_mul, mul_comm, bO]
    have := congrFun (congrArg (B⁻¹ *ᵥ ·) hBv) j
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec] at this
  have hMWF : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
  have hterm_eq (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) (m : 𝓞 F) (τ : HilbertHalfSpace F) :
      ((bO.repr ((M_W : 𝓞 F) * m + Quotient.out x₀) j : ℤ) : ℂ) *
          coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ =
        ∑ i : Fin g, ((M_W : ℂ) * B⁻¹ j i * C_e21 e n M_W a b c x₀) *
          ((realEmb (rmPlaceEquiv F i) ((m : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ) *
            rmThetaTerm e n τ (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (fun w ↦ (realEmb w (-b) : ℂ)) m) := by
    have hsplit : coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ =
        C_e21 e n M_W a b c x₀ * rmThetaTerm e n τ (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))
          (fun w ↦ (realEmb w (-b) : ℂ)) m := by
      dsimp only [coeffE21Term]; rw [mul_assoc]; congr 1
      simp only [rmThetaTerm, eF, quadE21, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
        map_mul, map_div₀, map_add, map_pow, map_natCast, map_neg, map_ofNat, ← Complex.exp_add]
      congr 1; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [mul_assoc, hsplit, hrepr_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmF : (((M_W : 𝓞 F) * m + Quotient.out x₀ : 𝓞 F) : F) =
        (M_W : F) * ((m : F) + ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) := by
      push_cast; field_simp [hMWF]
    rw [hmF, map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  let q_x₀ (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) : FormalQSeries F M_L ℂ :=
    ⟨fun ν ↦ ∑ m ∈ (finite_quadE21_fiber he hn x₀ ν.1).toFinset,
      ((bO.repr ((M_W : 𝓞 F) * m + Quotient.out x₀) j : ℤ) : ℂ) * coeffE21Term e n M_W a b c m x₀⟩
  have hconv_x₀ (x₀) : IsConvergentQSeries (q_x₀ x₀) (fun τ ↦
      ∑ i : Fin g, ((M_W : ℂ) * B⁻¹ j i * C_e21 e n M_W a b c x₀) *
        rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) (rmPlaceEquiv F i) τ) := by
    intro τ
    let f (m : 𝓞 F) : ℂ := ((bO.repr ((M_W : 𝓞 F) * m + Quotient.out x₀) j : ℤ) : ℂ) *
      coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ
    have hnorm : Summable (fun m ↦ ‖f m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_sum (s := Finset.univ) fun (i : Fin g) _ ↦
          (summable_rmThetaAbDeriv_term_norm he hn (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))
            (-b) (rmPlaceEquiv F i) τ).mul_left ‖(M_W : ℂ) * B⁻¹ j i * C_e21 e n M_W a b c x₀‖)
      dsimp only [f]; rw [hterm_eq x₀ m τ]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
    have hhas : HasSum f (∑ i : Fin g, ((M_W : ℂ) * B⁻¹ j i * C_e21 e n M_W a b c x₀) *
        rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) (rmPlaceEquiv F i) τ) :=
      (hasSum_sum (s := Finset.univ) fun (i : Fin g) _ ↦
        (summable_rmThetaAbDeriv_term he hn (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))
          (-b) (rmPlaceEquiv F i) τ).hasSum.mul_left _).congr_fun fun m ↦ hterm_eq x₀ m τ
    let proj : 𝓞 F → PosSupport M_L := fun m ↦ ⟨quadE21 e n M_W m x₀, hm_le x₀ m, by
      by_cases hz : (m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F) = 0
      · exact Or.inl (by simp [quadE21, hz])
      · refine Or.inr (NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_)
        change 0 < realEmb w ((n : F) / 2 * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) ^ 2)
        simp only [map_mul, map_div₀, map_pow, map_natCast, map_ofNat]
        exact mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) two_pos)
          (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)))
          (sq_pos_iff.mpr (mt (map_eq_zero (realEmb w)).mp hz))⟩
    have hfib_eq (ν : PosSupport M_L) :
        (∑ m ∈ (finite_quadE21_fiber he hn x₀ ν.1).toFinset, f m) = (q_x₀ x₀).coeff ν * eF ν.1 τ := by
      dsimp only [f, q_x₀]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [(Set.Finite.mem_toFinset _).mp hm]
    let ef (ν : PosSupport M_L) : {m // proj m = ν} ≃ (finite_quadE21_fiber he hn x₀ ν.1).toFinset :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hfib_sum (ν : PosSupport M_L) : HasSum (fun m : {m // proj m = ν} ↦ f m.1) ((q_x₀ x₀).coeff ν * eF ν.1 τ) := by
      let : Fintype {m // proj m = ν} := Fintype.ofEquiv _ (ef ν).symm
      rw [← hfib_eq ν, ← Finset.sum_coe_sort, ← Fintype.sum_equiv (ef ν) _ _ fun _ ↦ rfl]
      exact hasSum_fintype _
    refine ⟨?_, ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hhas).sigma hfib_sum⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      ((Equiv.sigmaFiberEquiv proj).summable_iff.mpr hnorm).sigma
    let : Fintype {m // proj m = ν} := Fintype.ofEquiv _ (ef ν).symm
    rw [← (hfib_sum ν).tsum_eq, tsum_fintype, tsum_fintype]; exact norm_sum_le _ _
  have hsum_q : e21ThetaDerivCoordQSeries e he n M_W hn a b c M_L j = ∑ x₀, q_x₀ x₀ := by
    ext ν; rw [FormalQSeries.coeff_sum]; rfl
  intro τ; rw [hsum_q]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      (summable_sum (s := Finset.univ) fun x₀ _ ↦ (hconv_x₀ x₀ τ).1), ?_⟩
  · rw [FormalQSeries.coeff_sum, Finset.sum_mul]; exact norm_sum_le _ _
  · have hval : (M_W : ℂ) * ∑ i, (intBasisEmbMatrix F)⁻¹ j i * ∑ x₀,
          C_e21 e n M_W a b c x₀ * rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) (rmPlaceEquiv F i) τ =
        ∑ x₀, ∑ i, ((M_W : ℂ) * B⁻¹ j i * C_e21 e n M_W a b c x₀) *
          rmThetaAbDeriv e n (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) (-b) (rmPlaceEquiv F i) τ := by
      rw [Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [B]; ring
    dsimp only; rw [hval]
    exact (hasSum_sum (s := Finset.univ) fun x₀ _ ↦ (hconv_x₀ x₀ τ).2).congr_fun fun ν ↦ by
      rw [FormalQSeries.coeff_sum, Finset.sum_mul]

end ThetaRatioZDeriv

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
