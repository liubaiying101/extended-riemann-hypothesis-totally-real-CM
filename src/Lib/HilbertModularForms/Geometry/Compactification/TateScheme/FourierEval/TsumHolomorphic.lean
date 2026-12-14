module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.TypeStar

/-!
# Fréchet differentiability of uniformly dominated infinite series

* `hasFDerivAt_tsum_of_ball_bound`: if `∑' i, f i z` and `∑' i, f' i z` are uniformly dominated by
  summable sequences `u₀, u₁` on `Metric.ball z₀ r` (`0 < r`) and each `f i` has Fréchet derivative
  `f' i z` on the ball, then `∑' i, f i` has Fréchet derivative `∑' i, f' i z₀` at `z₀`.
* `differentiableOn_tsum_of_local_ball_bound`: open-domain corollary giving `DifferentiableOn ℂ`.
-/

@[expose] public section

noncomputable section

open Filter Metric
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval

/-- Term-by-term Fréchet differentiation of `∑' i, f i z` on `Metric.ball z₀ r` (`0 < r`) under
uniform summable bounds on `‖f i z‖` and `‖f' i z‖`. -/
theorem hasFDerivAt_tsum_of_ball_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {f : ι → E → ℂ} {f' : ι → E → E →L[ℂ] ℂ} {u₀ u₁ : ι → ℝ}
    {z₀ : E} {r : ℝ} (hr : 0 < r) (hu₀ : Summable u₀) (hu₁ : Summable u₁)
    (hfd : ∀ i, ∀ z ∈ Metric.ball z₀ r, HasFDerivAt (f i) (f' i z) z)
    (hf_bd : ∀ i, ∀ z ∈ Metric.ball z₀ r, ‖f i z‖ ≤ u₀ i)
    (hf'_bd : ∀ i, ∀ z ∈ Metric.ball z₀ r, ‖f' i z‖ ≤ u₁ i) :
    HasFDerivAt (fun z ↦ ∑' i, f i z) (∑' i, f' i z₀) z₀ ∧ Summable (fun i ↦ f' i z₀) := by
  have hg'sum : Summable (fun i ↦ f' i z₀) :=
    Summable.of_norm_bounded hu₁ fun i ↦ hf'_bd i z₀ (Metric.mem_ball_self hr)
  refine ⟨?_, hg'sum⟩
  let φ (i : ι) (z : E) : ℂ := f i z - f i z₀ - (f' i z₀ z - f' i z₀ z₀)
  have hφ_eq (i : ι) (z : E) : φ i z = f i z - f i z₀ - (f' i z₀) (z - z₀) := by
    simp [φ, map_sub]
  have hφ_bd : ∀ i, ∀ z ∈ Metric.ball z₀ r, ‖φ i z‖ ≤ (2 * u₁ i) * ‖z - z₀‖ := fun i z hz ↦ by
    have hfd' : ∀ ζ ∈ Metric.ball z₀ r,
        HasFDerivWithinAt (φ i) (f' i ζ - f' i z₀) (Metric.ball z₀ r) ζ := fun ζ hζ ↦
      (((hfd i ζ hζ).sub_const _).sub ((f' i z₀).hasFDerivAt.sub_const _)).hasFDerivWithinAt
    have hnbd : ∀ ζ ∈ Metric.ball z₀ r, ‖f' i ζ - f' i z₀‖ ≤ 2 * u₁ i := fun ζ hζ ↦
      (norm_sub_le _ _).trans (by linarith [hf'_bd i ζ hζ, hf'_bd i z₀ (Metric.mem_ball_self hr)])
    simpa [φ] using (convex_ball z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hfd' hnbd (Metric.mem_ball_self hr) hz
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun i ↦ 2 * u₁ i))).2 (ε / 2) (half_pos hε))
  have hfin : HasFDerivAt (fun z ↦ ∑ i ∈ T, f i z) (∑ i ∈ T, f' i z₀) z₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ hfd i z₀ (Metric.mem_ball_self hr)
  have hfin_ev : ∀ᶠ z in 𝓝 z₀, ‖z - z₀‖⁻¹ * ‖∑ i ∈ T, φ i z‖ < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp (hasFDerivAt_iff_tendsto.mp hfin)) (ε / 2) (half_pos hε)]
      with z hz
    simpa [hφ_eq, Finset.sum_sub_distrib, sum_apply, dist_zero_right] using hz
  filter_upwards [Metric.ball_mem_nhds z₀ hr, hfin_ev] with z hz hzf
  have hs1 : Summable (fun i ↦ f i z) := Summable.of_norm_bounded hu₀ fun i ↦ hf_bd i z hz
  have hs0 : Summable (fun i ↦ f i z₀) :=
    Summable.of_norm_bounded hu₀ fun i ↦ hf_bd i z₀ (Metric.mem_ball_self hr)
  have hg'app := hg'sum.hasSum.map (ContinuousLinearMap.apply ℂ ℂ (z - z₀))
    (ContinuousLinearMap.continuous _)
  have hsL : Summable (fun i ↦ (f' i z₀) (z - z₀)) := hg'app.summable
  have hsum_φ : Summable (fun i ↦ φ i z) := by
    simpa only [← hφ_eq] using (hs1.sub hs0).sub hsL
  have heq_φ : (∑' i, f i z) - (∑' i, f i z₀) - (∑' i, f' i z₀) (z - z₀) = ∑' i, φ i z := by
    have hg'eq : (∑' i, f' i z₀) (z - z₀) = ∑' i, (f' i z₀) (z - z₀) := hg'app.tsum_eq.symm
    rw [hg'eq]
    simp_rw [hφ_eq]
    rw [← hs1.tsum_sub hs0, ← (hs1.sub hs0).tsum_sub hsL]
  have htail_div : ‖z - z₀‖⁻¹ * ‖∑' i : (Tᶜ : Set ι), φ i.1 z‖ < ε / 2 := by
    by_cases hzz : z = z₀
    · simp [hzz, half_pos hε]
    · have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
      have htail : ‖∑' i : (Tᶜ : Set ι), φ i.1 z‖ ≤
          (∑' i : (Tᶜ : Set ι), 2 * u₁ i.1) * ‖z - z₀‖ :=
        (tsum_of_norm_bounded (((hu₁.mul_left 2).subtype (· ∈ (Tᶜ : Set ι))).mul_right ‖z - z₀‖).hasSum
          fun i ↦ hφ_bd i.1 z hz).trans_eq tsum_mul_right
      calc ‖z - z₀‖⁻¹ * ‖∑' i : (Tᶜ : Set ι), φ i.1 z‖
          ≤ ‖z - z₀‖⁻¹ * ((∑' i : (Tᶜ : Set ι), 2 * u₁ i.1) * ‖z - z₀‖) :=
            mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hpos.le)
        _ = ∑' i : (Tᶜ : Set ι), 2 * u₁ i.1 := by field_simp [hpos.ne']
        _ < ε / 2 := hT T le_rfl
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
    heq_φ, ← hsum_φ.sum_add_tsum_compl (s := T)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (norm_nonneg _))).trans_lt <|
    (by rw [mul_add]; exact add_lt_add hzf htail_div : _ < ε / 2 + ε / 2).trans_eq (add_halves ε)

/-- Local Weierstrass criterion for `DifferentiableOn ℂ (fun z ↦ ∑' i, f i z) U`. -/
theorem differentiableOn_tsum_of_local_ball_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ι : Type*} {f : ι → E → ℂ} {f' : ι → E → E →L[ℂ] ℂ} {U : Set E}
    (hloc : ∀ z₀ ∈ U, ∃ r > 0, ∃ u₀ u₁ : ι → ℝ, Summable u₀ ∧ Summable u₁ ∧
      (∀ i, ∀ z ∈ Metric.ball z₀ r, HasFDerivAt (f i) (f' i z) z) ∧
      (∀ i, ∀ z ∈ Metric.ball z₀ r, ‖f i z‖ ≤ u₀ i) ∧
      (∀ i, ∀ z ∈ Metric.ball z₀ r, ‖f' i z‖ ≤ u₁ i)) :
    DifferentiableOn ℂ (fun z ↦ ∑' i, f i z) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, u₀, u₁, hu₀, hu₁, hfd, hf_bd, hf'_bd⟩ := hloc z₀ hz₀
  exact (hasFDerivAt_tsum_of_ball_bound hr hu₀ hu₁ hfd hf_bd hf'_bd).1.differentiableAt.differentiableWithinAt

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval
