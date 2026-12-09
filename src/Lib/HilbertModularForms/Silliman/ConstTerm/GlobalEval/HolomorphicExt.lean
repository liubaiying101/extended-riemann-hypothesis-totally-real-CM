module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.HolomorphicDivAux
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

/-!
# Locally Bounded Holomorphic Quotient Extension (`GlobalEval/HolomorphicExt`)

`exists_holomorphic_quot_of_locallyBounded`: on an open domain `Ω ⊆ (InfinitePlace F → ℂ)`,
a locally bounded quotient `G / H` of holomorphic functions with locally dense nonvanishing
denominator `H` extends uniquely to a holomorphic function `f` on `Ω` satisfying `f * H = G`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Topology
open Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Interval Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section LocallyBoundedQuotient

variable {F : Type} [Field F] [NumberField F]

private lemma exists_local_holomorphic_quot_of_locallyBounded
    {Ω : Set (InfinitePlace F → ℂ)} (hΩ : IsOpen Ω)
    {G H : (InfinitePlace F → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G Ω) (hH : DifferentiableOn ℂ H Ω)
    (hH_dense : ∀ z₀ ∈ Ω, ∀ ε > 0, ∃ z ∈ Metric.ball z₀ ε ∩ Ω, H z ≠ 0)
    (hbd : ∀ z₀ ∈ Ω, ∃ ε > 0, ∃ M : ℝ, ∀ z ∈ Metric.ball z₀ ε ∩ Ω, H z ≠ 0 → ‖G z / H z‖ ≤ M)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ δ > 0, Metric.ball z₀ δ ⊆ Ω ∧
      ∃ g : (InfinitePlace F → ℂ) → ℂ, DifferentiableOn ℂ g (Metric.ball z₀ δ) ∧
        ∀ z ∈ Metric.ball z₀ δ, H z ≠ 0 → g z = G z / H z := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz₀)
  obtain ⟨ε_b, hε_b, M, hM⟩ := hbd z₀ hz₀
  let r : ℝ := min r₀ ε_b / 4
  have hr : 0 < r := by positivity
  have hcb3_Ω : Metric.closedBall z₀ (3 * r) ⊆ Ω := fun z hz ↦
    hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (by dsimp only [r]; linarith [min_le_left r₀ ε_b])))
  have hcb3_bd : Metric.closedBall z₀ (3 * r) ⊆ Metric.ball z₀ ε_b := fun z hz ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (by dsimp only [r]; linarith [min_le_right r₀ ε_b]))
  obtain ⟨p, hp, hp_ne⟩ := hH_dense z₀ hz₀ r hr
  let v : InfinitePlace F → ℂ := p - z₀
  have hv_norm : ‖v‖ < r := by simpa [v, Metric.mem_ball, dist_eq_norm] using hp.1
  have hin_disk : ∀ z ∈ Metric.closedBall z₀ r, ∀ t ∈ Metric.ball (0 : ℂ) 2,
      z + t • v ∈ Metric.closedBall z₀ (3 * r) := fun z hz t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have ht' : ‖t‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    calc ‖(z + t • v) - z₀‖ = ‖(z - z₀) + t • v‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖t • v‖ := norm_add_le (z - z₀) (t • v)
      _ = ‖z - z₀‖ + ‖t‖ * ‖v‖ := by rw [norm_smul t v]
      _ ≤ 3 * r := by nlinarith [norm_nonneg t, norm_nonneg v]
  let h₀ : ℂ → ℂ := fun t ↦ H (z₀ + t • v)
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 2) := fun t ht ↦
    ((hH.differentiableAt (hΩ.mem_nhds (hcb3_Ω (hin_disk z₀
      (Metric.mem_closedBall_self hr.le) t ht)))).comp t
      ((differentiableAt_const z₀).add ((differentiableAt_id (𝕜 := ℂ)).smul_const v))).differentiableWithinAt
  have hh₀_an : AnalyticOnNhd ℂ h₀ (Metric.ball 0 2) := hh₀_diff.analyticOnNhd Metric.isOpen_ball
  have hh₀_ne_nhds : ∀ᶠ t in 𝓝[≠] (0 : ℂ), h₀ t ≠ 0 :=
    (hh₀_an (0 : ℂ) (Metric.mem_ball_self (by norm_num))).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun hev ↦ (show h₀ 1 ≠ 0 by simpa [h₀, v] using hp_ne) <|
        hh₀_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 2).isPreconnected
          (Metric.mem_ball_self (by norm_num)) hev
          (Metric.mem_ball.mpr (by rw [dist_zero_right, norm_one]; norm_num))
  obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ := Metric.mem_nhdsWithin_iff.mp hh₀_ne_nhds
  let R : ℝ := min (1 / 2) (R₀ / 2)
  have hR_pos : 0 < R := lt_min (by norm_num) (half_pos hR₀_pos)
  have hR_lt1 : R < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hR_avoid : ∀ t ∈ Metric.sphere (0 : ℂ) R, H (z₀ + t • v) ≠ 0 := fun t ht ↦
    hR₀_lt ⟨Metric.mem_ball.mpr (by rw [Metric.mem_sphere.mp ht]; linarith [min_le_right (1 / 2) (R₀ / 2)]),
      fun h0 ↦ hR_pos.ne' (by rw [← Metric.mem_sphere.mp ht, h0, dist_self])⟩
  have hex_cov : ∃ δ ∈ Set.Ioo 0 r, ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ Metric.sphere (0 : ℂ) R,
      H (z + t • v) ≠ 0 := by
    have hcont : ContinuousOn (fun q : (InfinitePlace F → ℂ) × ℂ ↦ H (q.1 + q.2 • v))
        (Metric.ball z₀ r ×ˢ Metric.ball (0 : ℂ) 2) :=
      hH.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun q hq ↦
        hcb3_Ω (hin_disk q.1 (Metric.ball_subset_closedBall hq.1) q.2 hq.2)
    have hpt : ∀ t ∈ Metric.sphere (0 : ℂ) R, ∃ δt > 0, ∃ εt > 0,
        ∀ z ∈ Metric.ball z₀ δt, ∀ s ∈ Metric.ball t εt, H (z + s • v) ≠ 0 := fun t ht ↦ by
      have ht2 : t ∈ Metric.ball (0 : ℂ) 2 :=
        Metric.mem_ball.mpr (by rw [Metric.mem_sphere, dist_zero_right] at ht; rw [dist_zero_right]; linarith)
      have hc := (hcont.continuousAt (x := (z₀, t))
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hr, ht2⟩)).eventually_ne
        (hR_avoid t ht)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hc
      obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := hc
      obtain ⟨δt, hδt, hδt_sub⟩ := Metric.mem_nhds_iff.mp hP₁
      obtain ⟨εt, hεt, hεt_sub⟩ := Metric.mem_nhds_iff.mp hP₂
      exact ⟨δt, hδt, εt, hεt, fun z hz s hs ↦ hP (hδt_sub hz) (hεt_sub hs)⟩
    choose δt hδt εt hεt hpt_spec using hpt
    let U : ℂ → Set ℂ := fun t ↦ if ht : t ∈ Metric.sphere (0 : ℂ) R then Metric.ball t (εt t ht) else ∅
    have hU_open : ∀ t, IsOpen (U t) := fun t ↦ by dsimp only [U]; split_ifs; exacts [Metric.isOpen_ball, isOpen_empty]
    have hU_mem : ∀ t (ht : t ∈ Metric.sphere (0 : ℂ) R), t ∈ U t := fun t ht ↦ by
      dsimp only [U]; split_ifs; exact Metric.mem_ball_self (hεt t ht)
    obtain ⟨T₀, hT_sub, hT_fin, hT_cov⟩ := (isCompact_sphere (0 : ℂ) R).elim_finite_subcover_image
      (fun t _ ↦ hU_open t) (fun t ht ↦ Set.mem_biUnion ht (hU_mem t ht))
    let T : Finset ℂ := hT_fin.toFinset
    have hT_ne : T.Nonempty := by
      rcases T.eq_empty_or_nonempty with hTe | hne
      · exfalso
        obtain ⟨t₀, ht₀, _⟩ := Set.mem_iUnion₂.mp
          (hT_cov (by simp [abs_of_pos hR_pos] : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R))
        have hmem : t₀ ∈ T := hT_fin.mem_toFinset.mpr ht₀
        rw [hTe] at hmem; exact Finset.notMem_empty t₀ hmem
      · exact hne
    let δ : ℝ := min (r / 2) (T.inf' hT_ne fun t ↦ if ht : t ∈ Metric.sphere (0 : ℂ) R then δt t ht else r)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) ((Finset.lt_inf'_iff _).mpr fun t htT ↦ by
      have ht := hT_sub (hT_fin.mem_toFinset.mp htT); split_ifs; exact hδt t ht)
    refine ⟨δ, ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hr)⟩, fun z hz t ht ↦ ?_⟩
    obtain ⟨t₀, ht₀T, ht_in⟩ := Set.mem_iUnion₂.mp (hT_cov ht)
    have ht₀ := hT_sub ht₀T
    dsimp only [U] at ht_in; split_ifs at ht_in
    have hδ_le : δ ≤ δt t₀ ht₀ := (min_le_right _ _).trans
      ((Finset.inf'_le (fun t ↦ if ht : t ∈ Metric.sphere (0 : ℂ) R then δt t ht else r)
        (hT_fin.mem_toFinset.mpr ht₀T)).trans_eq (by split_ifs; rfl))
    exact hpt_spec t₀ ht₀ z (Metric.ball_subset_ball hδ_le hz) t ht_in
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_avoid⟩ := hex_cov
  have hball_sub : Metric.ball z₀ δ ⊆ Ω := fun z hz ↦
    hcb3_Ω (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F_cut (y : InfinitePlace F → ℂ) (θ : ℝ) : ℂ :=
    if y ∈ Metric.ball z₀ δ then G (y + circleMap 0 R θ • v) / H (y + circleMap 0 R θ • v) else 0
  let g : (InfinitePlace F → ℂ) → ℂ := fun z ↦ (2 * Real.pi)⁻¹ • ∫ θ : ℝ, F_cut z θ ∂μ
  have hQ_in : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ,
      z + circleMap 0 R θ • v ∈ Metric.closedBall z₀ (3 * r) := fun z hz θ ↦
    hin_disk z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz))
      (circleMap 0 R θ)
      (Metric.mem_ball.mpr (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hR_pos]; linarith))
  have hQ_ne : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ, H (z + circleMap 0 R θ • v) ≠ 0 :=
    fun z hz θ ↦ hδ_avoid z hz (circleMap 0 R θ) (circleMap_mem_sphere (0 : ℂ) hR_pos.le θ)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ δ) := fun z hz ↦ by
    have hmeas : ∀ w : InfinitePlace F → ℂ, AEStronglyMeasurable (F_cut w) μ := fun w ↦ by
      by_cases hw : w ∈ Metric.ball z₀ δ
      · have hcont : Continuous fun θ : ℝ ↦ G (w + circleMap 0 R θ • v) / H (w + circleMap 0 R θ • v) := by
          have hmap : Continuous fun θ : ℝ ↦ w + circleMap 0 R θ • v :=
            continuous_const.add ((continuous_circleMap 0 R).smul continuous_const)
          exact (hG.continuousOn.comp_continuous hmap fun θ ↦ hcb3_Ω (hQ_in w hw θ)).div
            (hH.continuousOn.comp_continuous hmap fun θ ↦ hcb3_Ω (hQ_in w hw θ))
            (fun θ ↦ hQ_ne w hw θ)
        exact (hcont.congr fun θ ↦ by simp only [F_cut, hw, ↓reduceIte]).aestronglyMeasurable
      · exact (aestronglyMeasurable_const (b := (0 : ℂ))).congr
          (ae_of_all μ fun θ ↦ by simp only [F_cut, hw, ↓reduceIte])
    have han_int : AnalyticAt ℂ (fun u ↦ ∫ θ : ℝ, F_cut u θ ∂μ) z :=
      New.analyticAt_integral (g := fun _ ↦ max M 0) (integrable_const _) hmeas <|
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw θ ↦ by
          refine ⟨?_, ?_⟩
          · have htr : DifferentiableAt ℂ (fun x : InfinitePlace F → ℂ ↦ x + circleMap 0 R θ • v) w :=
              ((hasFDerivAt_id w).add_const _).differentiableAt
            have hdG := (hG.differentiableAt (hΩ.mem_nhds (hcb3_Ω (hQ_in w hw θ)))).comp w htr
            have hdH := (hH.differentiableAt (hΩ.mem_nhds (hcb3_Ω (hQ_in w hw θ)))).comp w htr
            have hdiv : DifferentiableAt ℂ (fun x ↦
                G (x + circleMap 0 R θ • v) / H (x + circleMap 0 R θ • v)) w :=
              (hdG.hasFDerivAt.mul ((hasFDerivAt_inv (hQ_ne w hw θ)).comp w hdH.hasFDerivAt)).differentiableAt.congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)
            exact hdiv.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun y hy ↦ by
                simp only [F_cut, hy, ↓reduceIte])
          · simp only [F_cut, hw, ↓reduceIte]
            exact (hM _ ⟨hcb3_bd (hQ_in w hw θ), hcb3_Ω (hQ_in w hw θ)⟩ (hQ_ne w hw θ)).trans
              (le_max_left _ _)
    exact (han_int.differentiableAt.const_smul (2 * Real.pi)⁻¹).differentiableWithinAt
  refine ⟨δ, hδ_pos, hball_sub, g, hg_diff, fun z hz hz_ne ↦ ?_⟩
  let R₁ : ℝ := (R + 3 / 2) / 2
  have hR_lt_R₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt_2 : R₁ < 2 := by dsimp only [R₁]; linarith
  let h_z : ℂ → ℂ := fun t ↦ H (z + t • v)
  have hhz_diff : DifferentiableOn ℂ h_z (Metric.ball 0 2) := fun t ht ↦
    ((hH.differentiableAt (hΩ.mem_nhds (hcb3_Ω (hin_disk z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz)) t ht)))).comp t
      ((differentiableAt_const z).add ((differentiableAt_id (𝕜 := ℂ)).smul_const v))).differentiableWithinAt
  have hhz_an : AnalyticOnNhd ℂ h_z (Metric.ball 0 2) := hhz_diff.analyticOnNhd Metric.isOpen_ball
  have hhz_R : h_z (R : ℂ) ≠ 0 := hδ_avoid z hz (R : ℂ) (by simp [abs_of_pos hR_pos])
  have hZ_fin := finite_zeros_on_closedBall hhz_an (t₁ := (R : ℂ))
    (Metric.mem_ball.mpr (by rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; linarith))
    hhz_R hR₁_lt_2
  let Z : Finset ℂ := hZ_fin.toFinset
  let q_z : ℂ → ℂ := fun t ↦ G (z + t • v) / h_z t
  have hqz_diff : DifferentiableOn ℂ q_z (Metric.ball 0 R₁ \ (↑Z : Set ℂ)) := fun t ⟨htR₁, htZ⟩ ↦ by
    have ht2 : t ∈ Metric.ball (0 : ℂ) 2 :=
      Metric.mem_ball.mpr (by rw [Metric.mem_ball, dist_zero_right] at htR₁; rw [dist_zero_right]; linarith)
    have htz : h_z t ≠ 0 := fun h0 ↦ htZ (hZ_fin.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall htR₁, h0⟩)
    have htr : DifferentiableAt ℂ (fun s : ℂ ↦ z + s • v) t :=
      (differentiableAt_const z).add ((differentiableAt_id (𝕜 := ℂ)).smul_const v)
    have hin : z + t • v ∈ Ω := hcb3_Ω (hin_disk z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz)) t ht2)
    exact (((hG.differentiableAt (hΩ.mem_nhds hin)).comp t htr).div
      ((hH.differentiableAt (hΩ.mem_nhds hin)).comp t htr) htz).differentiableWithinAt
  have hqz_bd : ∀ c ∈ Metric.ball (0 : ℂ) R₁,
      BddAbove (norm ∘ q_z '' ((Metric.ball c 1 ∩ Metric.ball 0 R₁) \ (↑Z : Set ℂ))) := fun c _ ↦
    ⟨max M 0, by
      rintro _ ⟨t, ⟨⟨_, htR₁⟩, htZ⟩, rfl⟩
      have ht2 : t ∈ Metric.ball (0 : ℂ) 2 :=
        Metric.mem_ball.mpr (by rw [Metric.mem_ball, dist_zero_right] at htR₁; rw [dist_zero_right]; linarith)
      have hin := hin_disk z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz)) t ht2
      have htz : h_z t ≠ 0 := fun h0 ↦ htZ (hZ_fin.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall htR₁, h0⟩)
      exact (hM _ ⟨hcb3_bd hin, hcb3_Ω hin⟩ htz).trans (le_max_left _ _)⟩
  obtain ⟨Q_z, hQz_diff, hQz_eq⟩ :=
    remove_finite_singularities_on_ball (Metric.ball 0 R₁) Metric.isOpen_ball Z hqz_diff hqz_bd
  have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) (c := 0) (w := 0) (R := R) (s := ∅) Set.countable_empty (Metric.mem_ball_self hR_pos)
    (hQz_diff.continuousOn.mono fun t ht ↦ Metric.mem_ball.mpr
      (by rw [Metric.mem_closedBall, dist_zero_right] at ht; rw [dist_zero_right]; linarith))
    (fun t ht ↦ hQz_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hR_lt_R₁.le ht.1)))
  have hint_eq : (2 * Real.pi * Complex.I)⁻¹ • ∮ t in C(0, R), (t - 0)⁻¹ • Q_z t = g z := by
    have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        deriv (circleMap 0 R) θ • ((circleMap 0 R θ - 0)⁻¹ • Q_z (circleMap 0 R θ)) =
          Complex.I * F_cut z θ := fun θ _ ↦ by
      have hcR : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) R₁ \ (↑Z : Set ℂ) :=
        ⟨Metric.mem_ball.mpr (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hR_pos]; linarith),
          fun hzZ ↦ hδ_avoid z hz (circleMap 0 R θ) (circleMap_mem_sphere (0 : ℂ) hR_pos.le θ)
            (hZ_fin.mem_toFinset.mp hzZ).2⟩
      rw [hQz_eq _ hcR, deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
      have hne0 : circleMap 0 R θ ≠ 0 := fun h0 ↦
        hR_pos.ne' (by simpa [norm_circleMap_zero, abs_of_pos hR_pos] using congrArg norm h0)
      simp only [F_cut, hz, ↓reduceIte, q_z, h_z]
      calc (circleMap 0 R θ * Complex.I) * ((circleMap 0 R θ)⁻¹ * (G _ / H _))
          = Complex.I * ((circleMap 0 R θ * (circleMap 0 R θ)⁻¹) * (G _ / H _)) := by ring
        _ = Complex.I * (G _ / H _) := by rw [mul_inv_cancel₀ hne0, one_mul]
    change (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), _ =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ : ℝ, F_cut z θ ∂μ
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      smul_eq_mul, Complex.real_smul, ← mul_assoc]
    congr 1; push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← hint_eq, hcif, hQz_eq 0 ⟨Metric.mem_ball_self (hR_pos.trans hR_lt_R₁),
    fun h0 ↦ hz_ne (by simpa [h_z] using (hZ_fin.mem_toFinset.mp h0).2)⟩]
  simp [q_z, h_z]

/-- **Locally bounded holomorphic quotient extension:** on an open set `Ω ⊆ (InfinitePlace F → ℂ)`,
if `G, H` are holomorphic on `Ω`, `H` is nonvanishing on every ball in `Ω`, and `G / H` is locally
bounded near every point of `Ω`, then `G / H` extends uniquely to a holomorphic function `f` on `Ω`
satisfying `f * H = G` everywhere on `Ω`. -/
theorem exists_holomorphic_quot_of_locallyBounded
    {Ω : Set (InfinitePlace F → ℂ)} (hΩ : IsOpen Ω)
    {G H : (InfinitePlace F → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G Ω) (hH : DifferentiableOn ℂ H Ω)
    (hH_dense : ∀ z₀ ∈ Ω, ∀ ε > 0, ∃ z ∈ Metric.ball z₀ ε ∩ Ω, H z ≠ 0)
    (hbd : ∀ z₀ ∈ Ω, ∃ ε > 0, ∃ M : ℝ, ∀ z ∈ Metric.ball z₀ ε ∩ Ω, H z ≠ 0 → ‖G z / H z‖ ≤ M) :
    ∃ f : (InfinitePlace F → ℂ) → ℂ,
      DifferentiableOn ℂ f Ω ∧
      (∀ z ∈ Ω, H z ≠ 0 → f z = G z / H z) ∧
      (∀ z ∈ Ω, f z * H z = G z) := by
  have hloc := fun z₀ (hz₀ : z₀ ∈ Ω) ↦
    exists_local_holomorphic_quot_of_locallyBounded hΩ hG hH hH_dense hbd hz₀
  let f : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    if hz : z ∈ Ω then (hloc z hz).choose_spec.2.2.choose z else 0
  have hf_agree : ∀ z₀ (hz₀ : z₀ ∈ Ω),
      Set.EqOn f (hloc z₀ hz₀).choose_spec.2.2.choose (Metric.ball z₀ (hloc z₀ hz₀).choose) := by
    intro z₀ hz₀ w hw
    have hw_Ω : w ∈ Ω := (hloc z₀ hz₀).choose_spec.2.1 hw
    dsimp only [f]; split_ifs
    let g₀ := (hloc z₀ hz₀).choose_spec.2.2.choose
    let g₁ := (hloc w hw_Ω).choose_spec.2.2.choose
    have hg₀_cont : ContinuousAt g₀ w :=
      ((hloc z₀ hz₀).choose_spec.2.2.choose_spec.1.differentiableAt
        (Metric.isOpen_ball.mem_nhds hw)).continuousAt
    have hg₁_cont : ContinuousAt g₁ w :=
      ((hloc w hw_Ω).choose_spec.2.2.choose_spec.1.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hloc w hw_Ω).choose_spec.1))).continuousAt
    refine tendsto_nhds_unique_of_frequently_eq hg₁_cont hg₀_cont ?_
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU
      ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
        ⟨hw, Metric.mem_ball_self (hloc w hw_Ω).choose_spec.1⟩))
    obtain ⟨u, hu_mem, hu_ne⟩ := hH_dense w hw_Ω ε hε
    have huU := hε_sub hu_mem.1
    refine ⟨u, huU.1, ?_⟩
    dsimp only [g₁, g₀]
    rw [(hloc w hw_Ω).choose_spec.2.2.choose_spec.2 u huU.2.2 hu_ne,
      (hloc z₀ hz₀).choose_spec.2.2.choose_spec.2 u huU.2.1 hu_ne]
  have hf_diff : DifferentiableOn ℂ f Ω := fun z₀ hz₀ ↦ by
    have hg : DifferentiableWithinAt ℂ (hloc z₀ hz₀).choose_spec.2.2.choose Ω z₀ :=
      ((hloc z₀ hz₀).choose_spec.2.2.choose_spec.1.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hloc z₀ hz₀).choose_spec.1))).differentiableWithinAt
    exact hg.congr_of_eventuallyEq
      (nhdsWithin_le_nhds (Filter.eventually_of_mem
        (Metric.ball_mem_nhds z₀ (hloc z₀ hz₀).choose_spec.1) fun z hz ↦ hf_agree z₀ hz₀ hz))
      (hf_agree z₀ hz₀ (Metric.mem_ball_self (hloc z₀ hz₀).choose_spec.1))
  have hf_ne : ∀ z ∈ Ω, H z ≠ 0 → f z = G z / H z := fun z hz hz_ne ↦ by
    rw [hf_agree z hz (Metric.mem_ball_self (hloc z hz).choose_spec.1)]
    exact (hloc z hz).choose_spec.2.2.choose_spec.2 z
      (Metric.mem_ball_self (hloc z hz).choose_spec.1) hz_ne
  refine ⟨f, hf_diff, hf_ne, fun z hz ↦ ?_⟩
  have hc1 : ContinuousAt (fun w ↦ f w * H w) z :=
    ((hf_diff.differentiableAt (hΩ.mem_nhds hz)).continuousAt).mul
      ((hH.differentiableAt (hΩ.mem_nhds hz)).continuousAt)
  have hc2 : ContinuousAt G z := (hG.differentiableAt (hΩ.mem_nhds hz)).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq hc1 hc2 ?_
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨u, hu_mem, hu_ne⟩ := hH_dense z hz ε hε
  exact ⟨u, hε_sub hu_mem.1, by rw [hf_ne u hu_mem.2 hu_ne, div_mul_cancel₀ _ hu_ne]⟩

end LocallyBoundedQuotient

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
