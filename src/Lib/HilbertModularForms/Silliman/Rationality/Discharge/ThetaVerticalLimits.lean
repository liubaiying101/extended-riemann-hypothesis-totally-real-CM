module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Vertical Asymptotics and Vandermonde Separation (`ThetaVerticalLimits`)

1. `tendsto_rmThetaAb_vertical`: `rmThetaAb e 4 0 u₁ (i y) → 1` as `y → +∞`.
2. `tendsto_rmThetaAb_u0_inv_N`: `rmThetaAb e 4 (N⁻¹) 0 (τ_{t, y}) * exp(π y ∑ t_w / N²) → 1`.
3. `tendsto_dual_sum_atTop_zero`, `exists_finite_ball_dual`, `tendsto_dual_tail_zero`.
4. `exists_vandermonde_weights`: chooses `t ∈ (1/2, 1)^g` separating a finite set of vectors.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section VerticalLimits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma sum_pos_realEmb_sq_pos {e x : F} (he : NumberField.IsTotallyPositive e)
    (hx : x ≠ 0) : 0 < ∑ w : InfinitePlace F, realEmb w e * (realEmb w x) ^ 2 := by
  let w₀ : InfinitePlace F := Classical.arbitrary _
  have hterm (w : InfinitePlace F) : 0 ≤ realEmb w e * (realEmb w x) ^ 2 :=
    mul_nonneg (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le (sq_nonneg _)
  have hpos : 0 < realEmb w₀ e * (realEmb w₀ x) ^ 2 := by
    have he0 := NumberField.isTotallyPositive_iff.mp he w₀ (IsTotallyReal.isReal w₀)
    have hx0 : realEmb w₀ x ≠ 0 := mt (map_eq_zero (realEmb w₀)).mp hx
    exact mul_pos he0 (sq_pos_iff.mpr hx0)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun w _ ↦ hterm w) (Finset.mem_univ w₀))

private lemma exists_place_abs_realEmb_ge_one {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ w : InfinitePlace F, 1 ≤ |realEmb w (x : F)| := by
  by_contra h
  push Not at h
  let w₀ : InfinitePlace F := Classical.arbitrary _
  have hprod : |∏ w : InfinitePlace F, realEmb w (x : F)| < 1 := by
    rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
    have hp : ∏ w ∈ Finset.univ.erase w₀, |realEmb w (x : F)| ≤ 1 := by
      refine (Finset.univ.erase w₀).induction_on (by simp) fun a s ha ih ↦ ?_
      rw [Finset.prod_insert ha]
      exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (h a).le).trans ih
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans_lt (h w₀)
  have hnorm : |(Algebra.norm ℚ (x : F) : ℝ)| < 1 := by
    have hp : ((∏ w : InfinitePlace F, realEmb w (x : F) : ℝ) : ℂ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp only [realEmb, embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (x : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F),
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (x : F))
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ (x : F)) (fun _ ↦ rfl)]
      exact Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
        ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        (fun w ↦ InfinitePlace.embedding w (x : F)) (fun φ ↦ φ (x : F)) fun _ ↦ rfl
    have hpR : ∏ w : InfinitePlace F, realEmb w (x : F) = (Algebra.norm ℚ (x : F) : ℝ) := by exact_mod_cast hp
    rwa [hpR] at hprod
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (x : F) : ℝ)| := by
    have hI : Ideal.span {x} ≠ (⊥ : Ideal (𝓞 F)) := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
    have hpos : 1 ≤ Ideal.absNorm (Ideal.span {x}) :=
      Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
    have hq : (Ideal.absNorm (Ideal.span {x}) : ℚ) = |Algebra.norm ℚ (x : F)| := by
      rw [← FractionalIdeal.coeIdeal_absNorm (K := F), FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.absNorm_span_singleton]
    have h1q : (1 : ℚ) ≤ |Algebra.norm ℚ (x : F)| := (Nat.one_le_cast.mpr hpos).trans_eq hq
    rw [← Rat.cast_abs]; exact_mod_cast h1q
  linarith

/-- Vertical limit `rmThetaAb e 4 0 u₁ (i * y) → 1` as `y → +∞`. -/
theorem tendsto_rmThetaAb_vertical {e : F} (he : NumberField.IsTotallyPositive e) (u₁ : F) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then
        rmThetaAb e 4 0 u₁ (fun _ ↦ ⟨y * Complex.I, by simp [hy]⟩) else 0)
      atTop (𝓝 1) := by
  let τ₁ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  have hbound_sum : Summable (fun x : 𝓞 F ↦ ‖rmThetaTerm e 4 τ₁ 0 (fun w ↦ (realEmb w u₁ : ℂ)) x‖) :=
    (summable_rmThetaTerm he (by norm_num) τ₁ 0 _).norm
  have hconv : Tendsto (fun y : ℝ ↦ ∑' x : 𝓞 F, if hy : 0 < y then
      rmThetaTerm e 4 (fun _ ↦ ⟨y * Complex.I, by simp [hy]⟩) 0 (fun w ↦ (realEmb w u₁ : ℂ)) x else 0)
      atTop (𝓝 (∑' x : 𝓞 F, if x = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun x ↦ ?_) ?_
    · rcases eq_or_ne x 0 with rfl | hx
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
        have hy0 : 0 < y := by linarith
        simp [hy0, rmThetaTerm]
      · simp only [hx, ↓reduceIte]
        let S : ℝ := 4 * Real.pi * ∑ w : InfinitePlace F, realEmb w e * (realEmb w (x : F)) ^ 2
        have hxF : (x : F) ≠ 0 :=
          (map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective _ _)).mpr hx
        have hS : 0 < S := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sum_pos_realEmb_sq_pos he hxF)
        have hnorm : Tendsto (fun y : ℝ ↦ ‖if hy : 0 < y then
            rmThetaTerm e 4 (fun _ ↦ ⟨y * Complex.I, by simp [hy]⟩) 0 (fun w ↦ (realEmb w u₁ : ℂ)) x
            else 0‖) atTop (𝓝 0) := by
          refine ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hS))).congr'
            (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩))
          have hy0 : 0 < y := by linarith
          simp only [hy0, ↓reduceDIte, rmThetaTerm, Complex.norm_exp]
          dsimp only [Function.comp_apply, id_eq]
          congr 1
          have hre : (Real.pi * Complex.I * ∑ w : InfinitePlace F, (((4 : ℕ) : ℝ) * realEmb w e : ℂ) *
              ((realEmb w ((x : F) + 0) : ℂ) ^ 2 * (y * Complex.I) +
                2 * (realEmb w ((x : F) + 0) : ℂ) * (realEmb w u₁ : ℂ))).re = -S * y := by
            simp only [Finset.mul_sum, Complex.re_sum, S, add_zero]
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp [Complex.mul_re, Complex.mul_im, sq]; ring
          exact hre.symm
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    · refine eventually_atTop.mpr ⟨1, fun y hy x ↦ ?_⟩
      have hy0 : 0 < y := by linarith
      simp only [hy0, ↓reduceDIte, rmThetaTerm, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre (z : ℝ) : (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((4 : ℕ) : ℝ) * realEmb w e : ℂ) * ((realEmb w ((x : F) + 0) : ℂ) ^ 2 * (z * Complex.I) +
            2 * (realEmb w ((x : F) + 0) : ℂ) * (realEmb w u₁ : ℂ))).re =
          -4 * Real.pi * z * ∑ w : InfinitePlace F, realEmb w e * (realEmb w (x : F)) ^ 2 := by
        simp only [Finset.mul_sum, Complex.re_sum, add_zero]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [Complex.mul_re, Complex.mul_im, sq]; ring
      have hτ₁ (w : InfinitePlace F) : (τ₁ w : ℂ) = ((1 : ℝ) : ℂ) * Complex.I := by simp [τ₁]
      simp_rw [hτ₁]
      rw [hre y, hre 1, mul_one]
      have hnn : 0 ≤ ∑ w : InfinitePlace F, realEmb w e * (realEmb w (x : F)) ^ 2 :=
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le (sq_nonneg _)
      have hmul : 4 * Real.pi * 1 * ∑ w : InfinitePlace F, realEmb w e * (realEmb w (x : F)) ^ 2 ≤
          4 * Real.pi * y * ∑ w : InfinitePlace F, realEmb w e * (realEmb w (x : F)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) hnn
      linarith
  rw [tsum_ite_eq] at hconv
  refine hconv.congr' (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
  have hy0 : 0 < y := by linarith
  simp [hy0, rmThetaAb, rmClassicalTheta]

/-- Asymptotics of `rmThetaAb e 4 (N⁻¹) 0 (τ_{t, y})` as `y → +∞`. -/
theorem tendsto_rmThetaAb_u0_inv_N {e : F} (he : NumberField.IsTotallyPositive e)
    {N : ℕ} (hN2 : 2 ≤ N)
    (hN_gap : (Fintype.card (InfinitePlace F) : ℝ) / (N : ℝ) ^ 2 < 1 / 2 * (1 - 1 / (N : ℝ)) ^ 2)
    {t : InfinitePlace F → ℝ} (ht : ∀ w, 1 / 2 < t w ∧ t w < 1) :
    let L₀ : ℝ := ∑ w : InfinitePlace F, t w / (N : ℝ) ^ 2
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then
        rmThetaAb e 4 ((N : F)⁻¹) 0 (fun w ↦ ⟨(y * t w / (4 * realEmb w e)) * Complex.I, by
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
          have hew : 0 < realEmb w e := NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)
          have htw : 0 < t w := by linarith [(ht w).1]
          have hpos : (0 : ℝ) < 4 * realEmb w e := by positivity
          rw [show ((y : ℂ) * (t w : ℂ) / (4 * (realEmb w e : ℂ))).re = y * t w / (4 * realEmb w e) from by
            norm_cast]
          exact div_pos (mul_pos hy htw) hpos⟩) *
          Complex.exp (Real.pi * y * L₀)
      else 0) atTop (𝓝 1) := by
  intro L₀
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  let τ : (y : ℝ) → (0 < y) → HilbertHalfSpace F := fun y hy w ↦
    ⟨(y * t w / (4 * realEmb w e)) * Complex.I, by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      have hew : 0 < realEmb w e := NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)
      have htw : 0 < t w := by linarith [(ht w).1]
      have hpos : (0 : ℝ) < 4 * realEmb w e := by positivity
      rw [show ((y : ℂ) * (t w : ℂ) / (4 * (realEmb w e : ℂ))).re = y * t w / (4 * realEmb w e) from by
        norm_cast]
      exact div_pos (mul_pos hy htw) hpos⟩
  have hterm_re (y : ℝ) (hy : 0 < y) (x : 𝓞 F) :
      rmThetaTerm e 4 (τ y hy) ((N : F)⁻¹) 0 x * Complex.exp (Real.pi * y * L₀) =
        Complex.exp ((-Real.pi * y * (∑ w : InfinitePlace F,
          t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 - L₀) : ℝ) : ℂ) := by
    rw [rmThetaTerm, ← Complex.exp_add]
    congr 1
    simp only [τ, Pi.zero_apply, mul_zero, add_zero, Finset.mul_sum]
    have hsub : ∑ w : InfinitePlace F, (Real.pi * Complex.I) * ((((4 : ℕ) : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((x : F) + (N : F)⁻¹) : ℂ) ^ 2 *
          ((↑y * ↑(t w) / (4 * ↑(realEmb w e))) * Complex.I))) =
        ∑ w : InfinitePlace F, ((-Real.pi * y * (t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hew0 : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).ne'
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h4C : (4 : ℂ) ≠ 0 := by norm_num
      have h1 : realEmb w ((x : F) + (N : F)⁻¹) = realEmb w (x : F) + 1 / (N : ℝ) := by
        simp [map_add, map_inv₀, map_natCast, one_div]
      rw [h1]
      have h4 : (((4 : ℕ) : ℝ) : ℂ) = (4 : ℂ) := by norm_num
      rw [h4]
      push_cast
      field_simp [hew0, hNC, h4C]
      rw [Complex.I_sq]; ring
    change (∑ w : InfinitePlace F, (Real.pi * Complex.I) * ((((4 : ℕ) : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((x : F) + (N : F)⁻¹) : ℂ) ^ 2 *
          ((↑y * ↑(t w) / (4 * ↑(realEmb w e))) * Complex.I)))) + (Real.pi : ℂ) * y * L₀ = _
    rw [hsub, ← Complex.ofReal_sum,
      show (Real.pi : ℂ) * ↑y * ↑L₀ = ((Real.pi * y * L₀ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_add]
    congr 1
    rw [show (∑ w : InfinitePlace F, -Real.pi * y * (t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2)) =
        (-Real.pi * y) * ∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 from by
      rw [Finset.mul_sum]]
    ring
  have hdiff_pos (x : 𝓞 F) (hx : x ≠ 0) :
      0 < ∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 - L₀ := by
    obtain ⟨w₀, hw₀⟩ := exists_place_abs_realEmb_ge_one hx
    have hsq0 : (1 - 1 / (N : ℝ)) ^ 2 ≤ (realEmb w₀ (x : F) + 1 / (N : ℝ)) ^ 2 := by
      have htri : 1 - 1 / (N : ℝ) ≤ |realEmb w₀ (x : F) + 1 / (N : ℝ)| := by
        have h1 : |realEmb w₀ (x : F)| - |-(1 / (N : ℝ))| ≤
            |realEmb w₀ (x : F) - (-(1 / (N : ℝ)))| := abs_sub_abs_le_abs_sub _ _
        simp only [sub_neg_eq_add, abs_neg] at h1
        have hNpos : 0 ≤ 1 / (N : ℝ) := by positivity
        rw [abs_of_nonneg hNpos] at h1
        linarith
      have h1N : 0 ≤ 1 - 1 / (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        rw [sub_nonneg, div_le_one (by positivity)]; exact this
      exact (pow_le_pow_left₀ h1N htri 2).trans_eq (sq_abs _)
    have htw0_nn : 0 ≤ t w₀ := by linarith [(ht w₀).1]
    have ht0 : 1 / 2 * (1 - 1 / (N : ℝ)) ^ 2 ≤
        t w₀ * (realEmb w₀ (x : F) + 1 / (N : ℝ)) ^ 2 :=
      mul_le_mul (ht w₀).1.le hsq0 (sq_nonneg _) htw0_nn
    have hsum_le : t w₀ * (realEmb w₀ (x : F) + 1 / (N : ℝ)) ^ 2 ≤
        ∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 :=
      Finset.single_le_sum (f := fun w ↦ t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2)
        (fun w _ ↦ mul_nonneg (by linarith [(ht w).1]) (sq_nonneg _))
        (Finset.mem_univ w₀)
    have hL0 : L₀ ≤ (Fintype.card (InfinitePlace F) : ℝ) / (N : ℝ) ^ 2 := by
      have h1 : L₀ ≤ ∑ _w : InfinitePlace F, 1 / (N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun w _ ↦ div_le_div_of_nonneg_right (ht w).2.le (by positivity)
      simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h1
    linarith
  have hbound_sum : Summable (fun x : 𝓞 F ↦
      ‖rmThetaTerm e 4 (τ 1 one_pos) ((N : F)⁻¹) 0 x * Complex.exp (Real.pi * 1 * L₀)‖) :=
    ((summable_rmThetaTerm he (by norm_num) (τ 1 one_pos) ((N : F)⁻¹) 0).mul_right _).norm
  have hconv : Tendsto (fun y : ℝ ↦ ∑' x : 𝓞 F, if hy : 0 < y then
      rmThetaTerm e 4 (τ y hy) ((N : F)⁻¹) 0 x * Complex.exp (Real.pi * y * L₀) else 0)
      atTop (𝓝 (∑' x : 𝓞 F, if x = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun x ↦ ?_) ?_
    · rcases eq_or_ne x 0 with rfl | hx
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
        have hy0 : 0 < y := by linarith
        simp only [hy0, ↓reduceDIte, hterm_re y hy0 0]
        have h0 : ∑ w : InfinitePlace F, t w * (realEmb w ((0 : 𝓞 F) : F) + 1 / (N : ℝ)) ^ 2 - L₀ = 0 := by
          simp [L₀, div_eq_mul_inv]
        rw [h0]; simp
      · simp only [hx, ↓reduceIte]
        let δ : ℝ := Real.pi * (∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 - L₀)
        have hδ : 0 < δ := mul_pos Real.pi_pos (hdiff_pos x hx)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
          ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))).congr'
            (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩))
        have hy0 : 0 < y := by linarith
        simp only [hy0, ↓reduceDIte, hterm_re y hy0 x, Complex.norm_exp, Complex.ofReal_re]
        dsimp only [Function.comp_apply, id_eq, δ]; congr 1; ring
    · refine eventually_atTop.mpr ⟨1, fun y hy x ↦ ?_⟩
      have hy0 : 0 < y := by linarith
      simp only [hy0, ↓reduceDIte, hterm_re y hy0 x, Complex.norm_exp, Complex.ofReal_re]
      have hre1 : ‖rmThetaTerm e 4 (τ 1 one_pos) ((N : F)⁻¹) 0 x * Complex.exp (Real.pi * 1 * L₀)‖ =
          Real.exp (-Real.pi * 1 * (∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 - L₀)) := by
        rw [show Complex.exp (Real.pi * 1 * L₀) = Complex.exp (Real.pi * (1 : ℝ) * L₀) by simp,
          hterm_re 1 one_pos x, Complex.norm_exp, Complex.ofReal_re]
      rw [hre1]
      refine Real.exp_le_exp.mpr ?_
      rcases eq_or_ne x 0 with rfl | hx
      · have h0 : ∑ w : InfinitePlace F, t w * (realEmb w ((0 : 𝓞 F) : F) + 1 / (N : ℝ)) ^ 2 - L₀ = 0 := by
          simp [L₀, div_eq_mul_inv]
        rw [h0]; simp
      · have hd := hdiff_pos x hx
        have hmul : Real.pi * 1 * (∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 - L₀) ≤
            Real.pi * y * (∑ w : InfinitePlace F, t w * (realEmb w (x : F) + 1 / (N : ℝ)) ^ 2 - L₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy Real.pi_pos.le) hd.le
        linarith
  rw [tsum_ite_eq] at hconv
  refine hconv.congr' (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
  have hy0 : 0 < y := by linarith
  simp only [hy0, ↓reduceDIte, rmThetaAb, rmClassicalTheta, tsum_mul_right]
  refine congrArg (· * Complex.exp (Real.pi * y * L₀)) (tsum_congr fun x ↦ ?_)
  dsimp only [rmThetaTerm, τ]; simp

/-- Vertical decay of a dual-lattice Gaussian sum to its `ξ = 0` term. -/
theorem tendsto_dual_sum_atTop_zero (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (C : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) → ℂ)
    (hC : ∃ B : ℝ, ∀ ξ, ‖C ξ‖ ≤ B) {A φ : InfinitePlace F → ℝ} (hA : ∀ w, 0 < A w) :
    Tendsto (fun y : ℝ ↦ ∑' ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
      C ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w))) atTop (𝓝 (C 0)) := by
  obtain ⟨B, hB⟩ := hC
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hA1 : ∀ w, 0 < (-Complex.I * ((A w : ℂ) * Complex.I + (φ w : ℂ))).re := fun w ↦ by
    simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using hA w
  have hbound : Summable (fun ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦
      B * ‖Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I + (φ w : ℂ)))‖) :=
    ((summable_dual_gaussian I hA1 0).congr fun ξ ↦ by simp).norm.mul_left B
  have hre (y : ℝ) (ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :
      (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w)).re =
        -Real.pi * y * ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 := by
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Complex.mul_re, Complex.mul_im, sq]; ring
  have hconv : Tendsto (fun y : ℝ ↦ ∑' ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
      C ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w)))
      atTop (𝓝 (∑' ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
        if ξ = 0 then C 0 else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun ξ ↦ ?_) ?_
    · rcases eq_or_ne ξ 0 with rfl | hξ
      · simp
      · simp only [hξ, ↓reduceIte]
        have hξF : (ξ : F) ≠ 0 := fun h ↦ hξ (Subtype.ext h)
        let w₀ : InfinitePlace F := Classical.arbitrary _
        have hsum_pos : 0 < ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 := by
          have h0 : 0 < A w₀ * (realEmb w₀ (ξ : F)) ^ 2 :=
            mul_pos (hA w₀) (sq_pos_iff.mpr (mt (map_eq_zero (realEmb w₀)).mp hξF))
          exact lt_of_lt_of_le h0 (Finset.single_le_sum
            (f := fun w ↦ A w * (realEmb w (ξ : F)) ^ 2)
            (fun w _ ↦ mul_nonneg (hA w).le (sq_nonneg _)) (Finset.mem_univ w₀))
        have hexp : Tendsto (fun y : ℝ ↦ B * Real.exp (-Real.pi * y * ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2))
            atTop (𝓝 0) := by
          have h0 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (mul_pos Real.pi_pos hsum_pos)))).const_mul B
          rw [mul_zero] at h0
          refine h0.congr fun y ↦ ?_
          dsimp only [Function.comp_apply, id_eq]; congr 2; ring
        have ht0 : Tendsto (fun y : ℝ ↦ ‖C ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w))‖) atTop (𝓝 0) := by
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun y ↦ ?_) hexp
          rw [norm_mul, Complex.norm_exp, hre y ξ]
          exact mul_le_mul_of_nonneg_right (hB ξ) (Real.exp_pos _).le
        exact tendsto_zero_iff_norm_tendsto_zero.mpr ht0
    · refine eventually_atTop.mpr ⟨1, fun y hy ξ ↦ ?_⟩
      have hre1 := hre 1 ξ
      simp only [Complex.ofReal_one, mul_one] at hre1
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, hre y ξ, hre1]
      refine mul_le_mul (hB ξ) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hB0
      have hnn : 0 ≤ ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 :=
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (hA w).le (sq_nonneg _)
      have hmul : Real.pi * ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 ≤
          Real.pi * y * ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy Real.pi_pos.le) hnn
      linarith
  simpa [tsum_ite_eq] using hconv

end VerticalLimits

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
