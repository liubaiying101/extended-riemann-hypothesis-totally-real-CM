module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.TsumHolomorphic
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.ThetaZDeriv
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.ThetaZDerivPrefactor
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Complex Specialization of RM Theta `z`-Derivative `q`-Series (`P3.ThetaZDerivSpec`)

Proves `hasSum_rmLevelThetaCoord_fderiv_zero_eq_qSeries`: at any `τ : HilbertHalfSpace F` and
`b'' ∈ dualInvMulP P he`, the formal `q`-series `rmLevelThetaZDerivQSeries` evaluates at `q = e(τ)`
to `(2πi)⁻¹ ∂_{e⁻¹ b''} rmLevelThetaCoord P e n r τ s |_{z=0}`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval New
open scoped Real nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section ThetaZDerivSpec

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma rat_num_of_trace_mem_dualInvMulP {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) {b'' : F}
    (hb'' : b'' ∈ FractionalIdeal.dual ℤ ℚ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) +
        (r : F) * rmLevelU0 P e (r * r * n) s) * b'')).num : ℚ) =
      Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) +
        (r : F) * rmLevelU0 P e (r * r * n) s) * b'') := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr hr) hn
  have hu0_mem : rmLevelU0 P e (r * r * n) s ∈ rmDualIdeal0 P e (r * r * n) := by
    by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]
  have hu0P : ((r * r * n : ℕ) : F) * e * rmLevelU0 P e (r * r * n) s ∈
      (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hu0_mem
    obtain ⟨p, hp, hy⟩ := hu0_mem
    rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0), one_mul]
  have hru0 : ((r * n : ℕ) : F) * ((r : F) * rmLevelU0 P e (r * r * n) s) ∈
      (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((r * n : ℕ) : F) * ((r : F) * rmLevelU0 P e (r * r * n) s) =
        e⁻¹ * (((r * r * n : ℕ) : F) * e * rmLevelU0 P e (r * r * n) s) by
      push_cast; field_simp [he0]]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hu0P
  have hx_mem : ((r * n : ℕ) : F) * (x : F) ∈ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) :=
    one_le_invMulP P he ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨((r * n : ℕ) : 𝓞 F) * x, by push_cast; ring⟩)
  have hsum_mem : ((r * n : ℕ) : F) * ((x : F) + (r : F) * rmLevelU0 P e (r * r * n) s) ∈
      (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_add]; exact Submodule.add_mem _ hx_mem hru0
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (invMulP P he).ne_zero).mp
    hb'' _ hsum_mem
  have hk' : (k : ℚ) = Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) +
      (r : F) * rmLevelU0 P e (r * r * n) s) * b'') := by
    simpa [Algebra.traceForm_apply, mul_comm] using hk
  rw [← hk', Rat.num_intCast]

/-- **Complex specialization of `rmLevelThetaZDerivQSeries`:** at any `τ : HilbertHalfSpace F` and
`b'' ∈ dualInvMulP P he`, the `q`-series converges absolutely to
`(2πi)⁻¹ ∂_{e⁻¹ b''} rmLevelThetaCoord P e n r τ s |_{z=0}`. -/
theorem hasSum_rmLevelThetaCoord_fderiv_zero_eq_qSeries
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) {b'' : F}
    (hb'' : b'' ∈ FractionalIdeal.dual ℤ ℚ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F)) :
    HasSum (fun ν ↦
        (rmLevelThetaZDerivQSeries P he hn hr s b'' (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ)
      ((2 * Real.pi * Complex.I)⁻¹ *
        fderiv ℂ (fun z : RMComplexSpace F ↦ rmLevelThetaCoord P e n r τ s z) 0
          (fun w ↦ (realEmb w (e⁻¹ * b'') : ℂ))) := by
  classical
  let N := r * r * n
  let u₀ := rmLevelU0 P e N s
  let C₀ : 𝓞 F → ℂ := fun x ↦
    ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ) *
      eF (rmLevelQuadExp P e n r s x) τ
  let L_x : 𝓞 F → RMComplexSpace F →L[ℂ] ℂ := fun x ↦ ∑ w : InfinitePlace F,
    ((2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
      (realEmb w ((x : F) + (r : F) * u₀) : ℂ) : ℂ)) •
      ContinuousLinearMap.proj (R := ℂ) w
  let F_x : 𝓞 F → RMComplexSpace F → ℂ := fun x z ↦ C₀ x * Complex.exp ((L_x x) z)
  let F'_x : 𝓞 F → RMComplexSpace F → RMComplexSpace F →L[ℂ] ℂ := fun x z ↦ F_x x z • L_x x
  have hF_fd (x : 𝓞 F) (z : RMComplexSpace F) : HasFDerivAt (F_x x) (F'_x x z) z := by
    simpa [F_x, F'_x, smul_smul, mul_comm] using (((L_x x).hasFDerivAt.cexp).const_mul (C₀ x))
  let B_L (x : 𝓞 F) : ℝ := ∑ w : InfinitePlace F,
    2 * Real.pi * ((r * n : ℕ) : ℝ) * realEmb w e * |realEmb w ((x : F) + (r : F) * u₀)|
  have hL_norm (x : 𝓞 F) : ‖L_x x‖ ≤ B_L x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [norm_smul]
    have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v w
    have he_pos := (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le
    have hcoe : ‖(2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
        (realEmb w ((x : F) + (r : F) * u₀) : ℂ) : ℂ)‖ =
        2 * Real.pi * ((r * n : ℕ) : ℝ) * realEmb w e * |realEmb w ((x : F) + (r : F) * u₀)| := by
      have hnonneg : 0 ≤ 2 * Real.pi * ((r * n : ℕ) : ℝ) * realEmb w e :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)) he_pos
      rw [show (2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
          (realEmb w ((x : F) + (r : F) * u₀) : ℂ) : ℂ) =
          (((2 * Real.pi * ((r * n : ℕ) : ℝ) * realEmb w e *
            realEmb w ((x : F) + (r : F) * u₀) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul (2 * Real.pi * ((r * n : ℕ) : ℝ) * realEmb w e), abs_of_nonneg hnonneg]
    calc ‖_‖ * ‖ContinuousLinearMap.proj (R := ℂ) w‖ ≤ ‖_‖ * 1 :=
          mul_le_mul_of_nonneg_left hproj (norm_nonneg _)
      _ = _ := by rw [mul_one, hcoe]
  have hC₀_norm (x : 𝓞 F) : ‖C₀ x‖ = Real.exp (-∑ w : InfinitePlace F,
      Real.pi * (n : ℝ) * realEmb w e * realEmb w ((x : F) + (r : F) * u₀) ^ 2 * (τ w).im) := by
    have hζ : ‖((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)‖ = 1 := by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow]; dsimp [zetaLevelComplex]
      rw [show 2 * Real.pi * Complex.I / (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) =
          ((2 * Real.pi / (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow]
    rw [Complex.norm_mul, hζ, one_mul, eF, Complex.norm_exp]
    congr 1; rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show 2 * Real.pi * Complex.I * (((realEmb w (rmLevelQuadExp P e n r s x) : ℝ) : ℂ) *
        (τ w : ℂ)) = ((2 * Real.pi * realEmb w (rmLevelQuadExp P e n r s x) : ℝ) : ℂ) *
          (Complex.I * (τ w : ℂ)) by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_im, zero_mul, sub_zero, rmLevelQuadExp, map_mul, map_div₀, map_natCast,
      map_pow, map_ofNat]
    ring
  have hB_le (x : 𝓞 F) : B_L x ≤ (∑ w : InfinitePlace F,
      (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2) *
        realEmb w ((x : F) + (r : F) * u₀) ^ 2) +
      ∑ w : InfinitePlace F, 2 * Real.pi * (r : ℝ) ^ 2 * (n : ℝ) * realEmb w e / (τ w).im := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have him := (τ w).im_pos
    have hew := (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le
    have hsq : 0 ≤ Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2 *
        (|realEmb w ((x : F) + (r : F) * u₀)| - 2 * (r : ℝ) / (τ w).im) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
        hew) him.le) zero_le_two) (sq_nonneg _)
    have h1 : |realEmb w ((x : F) + (r : F) * u₀)| ^ 2 = realEmb w ((x : F) + (r : F) * u₀) ^ 2 :=
      sq_abs _
    nlinarith [h1,
      show Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2 *
          (|realEmb w ((x : F) + (r : F) * u₀)| - 2 * (r : ℝ) / (τ w).im) ^ 2 =
        Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2 *
          realEmb w ((x : F) + (r : F) * u₀) ^ 2 -
        2 * Real.pi * ((r * n : ℕ) : ℝ) * realEmb w e *
          |realEmb w ((x : F) + (r : F) * u₀)| +
        2 * Real.pi * (r : ℝ) ^ 2 * (n : ℝ) * realEmb w e / (τ w).im from by
      rw [sub_sq, h1]; push_cast; field_simp [him.ne']]
  let Y_sum (x : 𝓞 F) : ℝ := ∑ w : InfinitePlace F,
    (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4) * realEmb w ((x : F) + (r : F) * u₀) ^ 2
  have hY_nonneg (x : 𝓞 F) : 0 ≤ Y_sum x := Finset.sum_nonneg fun w _ ↦ by
    have hew := (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le
    have him := (τ w).im_pos.le
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le
      (Nat.cast_nonneg n)) hew) him) zero_le_four) (sq_nonneg _)
  have hY_summable : Summable (fun x : 𝓞 F ↦ Real.exp (-Y_sum x)) := by
    let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * ((τ w).im / 4),
      by simpa using div_pos (τ w).im_pos (by norm_num : (0 : ℝ) < 4)⟩
    refine (Complex.reCLM.summable (summable_rmThetaTerm he.2.1 hn.pos.ne' τ_im
      ((r : F) * u₀) 0)).congr fun x ↦ ?_
    have him : rmThetaTerm e n τ_im ((r : F) * u₀) 0 x = (Real.exp (-Y_sum x) : ℂ) := by
      rw [rmThetaTerm, Complex.ofReal_exp]; congr 1
      simp only [Y_sum, Complex.ofReal_neg, Complex.ofReal_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have htw : (τ_im w : ℂ) = Complex.I * ((τ w).im / 4 : ℂ) := by push_cast [τ_im]; rfl
      rw [htw, show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero]
      push_cast; linear_combination
        (Real.pi * (n : ℝ) * realEmb w e * realEmb w ((x : F) + (r : F) * u₀) ^ 2 *
          ((τ w).im : ℂ) / 4) * Complex.I_sq
    rw [him, Complex.reCLM_apply, Complex.ofReal_re]
  let C_const : ℝ := ∑ w : InfinitePlace F,
    2 * Real.pi * (r : ℝ) ^ 2 * (n : ℝ) * realEmb w e / (τ w).im
  let K_bd : ℝ := Real.exp C_const
  have hF_bd (x : 𝓞 F) {z : RMComplexSpace F} (hz : z ∈ Metric.ball (0 : RMComplexSpace F) 1) :
      ‖F_x x z‖ ≤ K_bd * Real.exp (-2 * Y_sum x) := by
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hL_bd : ((L_x x) z).re ≤ B_L x :=
      (Complex.re_le_norm _).trans ((L_x x).le_opNorm z |>.trans
        (mul_le_of_le_one_right (norm_nonneg _) hz1 |>.trans (hL_norm x)))
    rw [show ‖F_x x z‖ = ‖C₀ x‖ * Real.exp ((L_x x z).re) from by rw [Complex.norm_mul, Complex.norm_exp],
      hC₀_norm, ← Real.exp_add, show K_bd * Real.exp (-2 * Y_sum x) = Real.exp (C_const - 2 * Y_sum x) by
      simp [K_bd, C_const, ← Real.exp_add, sub_eq_add_neg]]
    refine Real.exp_le_exp.mpr ?_
    have hsum2 : (∑ w : InfinitePlace F,
        Real.pi * (n : ℝ) * realEmb w e * realEmb w ((x : F) + (r : F) * u₀) ^ 2 * (τ w).im) =
        4 * Y_sum x := by
      simp only [Y_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum1 : (∑ w : InfinitePlace F,
        (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2) *
          realEmb w ((x : F) + (r : F) * u₀) ^ 2) = 2 * Y_sum x := by
      simp only [Y_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hB_le x, hL_bd, hsum2, hsum1]
  have hF_bd₀ (x : 𝓞 F) (z : RMComplexSpace F) (hz : z ∈ Metric.ball (0 : RMComplexSpace F) 1) :
      ‖F_x x z‖ ≤ K_bd * Real.exp (-Y_sum x) :=
    (hF_bd x hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hY_nonneg x]))
      (Real.exp_pos _).le)
  have hF'_bd (x : 𝓞 F) (z : RMComplexSpace F) (hz : z ∈ Metric.ball (0 : RMComplexSpace F) 1) :
      ‖F'_x x z‖ ≤ K_bd * (2 + C_const) * Real.exp (-Y_sum x) := by
    have hB2 : B_L x ≤ 2 * Y_sum x + C_const := by
      calc B_L x ≤ (∑ w : InfinitePlace F, (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2) *
              realEmb w ((x : F) + (r : F) * u₀) ^ 2) + C_const := hB_le x
        _ = 2 * Y_sum x + C_const := by
          congr 1; simp only [Y_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hY_exp : Y_sum x * Real.exp (-2 * Y_sum x) ≤ Real.exp (-Y_sum x) := by
      have h1 := Real.add_one_le_exp (Y_sum x)
      calc Y_sum x * Real.exp (-2 * Y_sum x)
          = (Y_sum x * Real.exp (-Y_sum x)) * Real.exp (-Y_sum x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (Real.exp (Y_sum x) * Real.exp (-Y_sum x)) * Real.exp (-Y_sum x) := by
            gcongr; linarith
        _ = Real.exp (-Y_sum x) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hC_pos : 0 ≤ C_const := Finset.sum_nonneg fun w _ ↦ div_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (Nat.cast_nonneg n))
      (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le) (τ w).im_pos.le
    have h2 : Real.exp (-2 * Y_sum x) ≤ Real.exp (-Y_sum x) := Real.exp_le_exp.mpr (by linarith [hY_nonneg x])
    have hK : 0 ≤ K_bd := (Real.exp_pos _).le
    calc ‖F'_x x z‖ = ‖F_x x z‖ * ‖L_x x‖ := norm_smul _ _
      _ ≤ (K_bd * Real.exp (-2 * Y_sum x)) * (2 * Y_sum x + C_const) :=
          mul_le_mul (hF_bd x hz) ((hL_norm x).trans hB2) (norm_nonneg _) (by positivity)
      _ = 2 * K_bd * (Y_sum x * Real.exp (-2 * Y_sum x)) +
            K_bd * C_const * Real.exp (-2 * Y_sum x) := by ring
      _ ≤ 2 * K_bd * Real.exp (-Y_sum x) + K_bd * C_const * Real.exp (-Y_sum x) :=
          add_le_add (mul_le_mul_of_nonneg_left hY_exp (mul_nonneg zero_le_two hK))
            (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hC_pos))
      _ = K_bd * (2 + C_const) * Real.exp (-Y_sum x) := by ring
  have hdiff := hasFDerivAt_tsum_of_ball_bound (E := RMComplexSpace F) one_pos
    (hY_summable.mul_left K_bd) (hY_summable.mul_left (K_bd * (2 + C_const)))
    (fun x z _ ↦ hF_fd x z) hF_bd₀ hF'_bd
  have heq_coord : rmLevelThetaCoord P e n r τ s =
      fun z ↦ rmGaussFactor e N τ z * ∑' x : 𝓞 F, F_x x z := funext fun z ↦
    rmLevelThetaCoord_eq_gauss_mul_tsum P he hn hr τ s z
  have hfd_tot : HasFDerivAt (rmLevelThetaCoord P e n r τ s) (∑' x : 𝓞 F, F'_x x 0) 0 := by
    rw [heq_coord]
    have hm := (hasFDerivAt_rmGaussFactor_zero e N τ).mul hdiff.1
    refine hm.congr_fderiv ?_
    simp [rmGaussFactor]
  rw [hfd_tot.fderiv]
  let v : RMComplexSpace F := fun w ↦ (realEmb w (e⁻¹ * b'') : ℂ)
  have happ : (∑' x : 𝓞 F, F'_x x 0) v = ∑' x : 𝓞 F, (F'_x x 0) v :=
    ((ContinuousLinearMap.apply ℂ ℂ v).map_tsum hdiff.2).symm ▸ rfl
  rw [happ]
  have hterm_val (x : 𝓞 F) :
      (2 * Real.pi * Complex.I)⁻¹ * (F'_x x 0) v =
        (((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) +
            (r : F) * u₀) * b'')).num : ℂ) *
          ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)) *
          eF (rmLevelQuadExp P e n r s x) τ := by
    have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
    have hL0 : (L_x x) v = 2 * Real.pi * Complex.I *
        ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) * b'')).num : ℂ) := by
      have htr : ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) * b'')).num : ℂ) =
          (Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) * b'') : ℂ) := by
        exact_mod_cast rat_num_of_trace_mem_dualInvMulP he hn.pos.ne' hr.pos.ne' s x hb''
      rw [htr, ← Complex.ofReal_ratCast (Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) +
          (r : F) * u₀) * b'')), ← sum_realEmb_eq_trace, Complex.ofReal_sum]
      simp only [L_x, sum_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have he_rw : (realEmb w e : ℂ) * (realEmb w (e⁻¹ * b'') : ℂ) = (realEmb w b'' : ℂ) := by
        rw [← Complex.ofReal_mul, ← map_mul, mul_inv_cancel_left₀ he0]
      rw [show 2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
            (realEmb w ((x : F) + (r : F) * u₀) : ℂ) * (realEmb w (e⁻¹ * b'') : ℂ) =
          2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w ((x : F) + (r : F) * u₀) : ℂ) *
            ((realEmb w e : ℂ) * (realEmb w (e⁻¹ * b'') : ℂ)) by ring, he_rw]
      simp only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      ring
    have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    dsimp only [F'_x, F_x]
    rw [show (L_x x 0 : ℂ) = 0 from map_zero _, Complex.exp_zero, mul_one,
      _root_.smul_apply, smul_eq_mul, hL0]
    dsimp only [C₀]; field_simp [hpi0]
  have hsum_terms : HasSum (fun x : 𝓞 F ↦ (2 * Real.pi * Complex.I)⁻¹ * (F'_x x 0) v)
      ((2 * Real.pi * Complex.I)⁻¹ * ∑' x : 𝓞 F, (F'_x x 0) v) :=
    (((ContinuousLinearMap.apply ℂ ℂ v).summable hdiff.2).hasSum).mul_left _
  let qExp := rmLevelQuadExp P e n r s
  have hq := rmLevelQuadExp_mem_posSupport P he hn hr s
  let hf := finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s
  let proj : 𝓞 F → PosSupport (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) := fun x ↦ ⟨qExp x, hq x⟩
  refine ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr
    (hsum_terms.congr_fun fun x ↦ (hterm_val x).symm)).sigma fun ν ↦ ?_
  have : Finite {x // proj x = ν} :=
    ((hf ν.1).subset (t := {x | proj x = ν}) fun x hx ↦ congrArg Subtype.val hx).to_subtype
  let : Fintype {x // proj x = ν} := Fintype.ofFinite _
  let e_fib : {x // proj x = ν} ≃ (hf ν.1).toFinset :=
    ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
     fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let coeffC : 𝓞 F → ℂ := fun x ↦
    ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) * b'')).num : ℂ) *
      ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)
  have hfib : ∑ y : {x // proj x = ν}, coeffC y.1 * eF (qExp y.1) τ =
      (rmLevelThetaZDerivQSeries P he hn hr s b'' (zetaLevelComplex P e n r)).coeff ν *
        eF ν.1 τ := by
    rw [Fintype.sum_equiv e_fib (fun y ↦ coeffC y.1 * eF (qExp y.1) τ)
      (fun x ↦ coeffC x.1 * eF (qExp x.1) τ) fun _ ↦ rfl]
    erw [Finset.sum_coe_sort (hf ν.1).toFinset (fun x ↦ coeffC x * eF (qExp x) τ)]
    dsimp only [rmLevelThetaZDerivQSeries, qExp, hf, coeffC, u₀, N]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
  rw [← hfib]; exact hasSum_fintype _

end ThetaZDerivSpec

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
