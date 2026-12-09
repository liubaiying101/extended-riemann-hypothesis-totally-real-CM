module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherBound
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.HolomorphicDivAux
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Global Holomorphic Extension of `kConstRatioUnr` (`UnramifiedKoecherHol`)

Uses `exists_local_unramified_rel_and_bound` (`UnramifiedKoecherBound`), 1D removable-singularity
extension (`remove_finite_singularities_on_ball`), and parametric Cauchy integral differentiation
to extend `kConstRatioUnr` across `{B.H_bir = 0}` to a global holomorphic function
`φ : HilbertHalfSpace F → ℂ` satisfying `φ τ = kConstRatioUnr ... τ` whenever `B.H_bir ≠ 0`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Silliman.Rationality.Discharge Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped Classical Topology Interval

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section HolomorphicExtension

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma exists_local_holomorphic_kConstRatioUnr (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let Φ₀ : (InfinitePlace F → ℂ) → ℂ := fun z ↦
      if h : B.H_bir z ≠ 0 ∧ z ∈ halfSpaceSet F then
        kConstRatioUnr hg U c B φO hφO (hτ z)
          (by simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (h.2 _)] using h.1)
      else 0
    ∃ δ > 0, Metric.ball z₀ δ ⊆ halfSpaceSet F ∧
      ∃ g : (InfinitePlace F → ℂ) → ℂ, DifferentiableOn ℂ g (Metric.ball z₀ δ) ∧
        ∀ z ∈ Metric.ball z₀ δ, B.H_bir z ≠ 0 → g z = Φ₀ z := by
  let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let H : HilbertHalfSpace F → ℂ := fun τ ↦ B.H_bir (fun w ↦ (τ w : ℂ))
  have hH : IsHolomorphic H := fun z hz ↦ by
    have hev : (fun x ↦ B.H_bir x) =ᶠ[𝓝 z] HalfPlaneFn H :=
      Filter.eventually_of_mem (isOpen_halfSpaceSet.mem_nhds hz) fun x hx ↦ by
        change B.H_bir x = B.H_bir (fun w ↦ ((UpperHalfPlane.ofComplex (x w) : UpperHalfPlane) : ℂ))
        congr 1; funext w
        exact congrArg (fun u : UpperHalfPlane ↦ (u : ℂ))
          (UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)).symm
    exact ((B.hH_an z hz).congr hev).differentiableAt.differentiableWithinAt
  have hH_ne : ∃ τ₀, H τ₀ ≠ 0 := ⟨(U.G.X c).τ₀, B.hH_τ₀⟩
  let Φ₀ : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    if h : B.H_bir z ≠ 0 ∧ z ∈ halfSpaceSet F then
      kConstRatioUnr hg U c B φO hφO (hτ z)
        (by simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (h.2 _)] using h.1)
    else 0
  obtain ⟨r_bdd, M_bdd, hr_bdd_pos, hr_bdd_sub, h_an_pt, h_bd_pt⟩ :=
    exists_local_unramified_rel_and_bound hg U c B φO hφO hz₀
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_halfSpaceSet.mem_nhds hz₀)
  let r : ℝ := min (r₀ / 4) (r_bdd / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hcb3 : Metric.closedBall z₀ (3 * r) ⊆ Metric.ball z₀ r_bdd := fun z hz ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by
      have : r ≤ r_bdd / 4 := min_le_right _ _
      linarith))
  have hcb3_hs : Metric.closedBall z₀ (3 * r) ⊆ halfSpaceSet F := fun z hz ↦
    hr_bdd_sub (hcb3 hz)
  obtain ⟨p, hp, hp_ne⟩ := holomorphic_dense_ne_zero hH hH_ne hz₀ hr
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
  let h₀ : ℂ → ℂ := fun t ↦ HalfPlaneFn H (z₀ + t • v)
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 2) := fun t ht ↦ by
    have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ z₀ + s • v) t :=
      (differentiableAt_const z₀).add ((differentiableAt_id (𝕜 := ℂ)).smul_const v)
    exact ((hH.differentiableAt (isOpen_halfSpaceSet.mem_nhds (hcb3_hs (hin_disk z₀
      (Metric.mem_closedBall_self hr.le) t ht)))).comp t hlin).differentiableWithinAt
  have hh₀_an : AnalyticOnNhd ℂ h₀ (Metric.ball 0 2) := hh₀_diff.analyticOnNhd Metric.isOpen_ball
  have hh₀_ne_nhds : ∀ᶠ t in 𝓝[≠] (0 : ℂ), h₀ t ≠ 0 :=
    (hh₀_an (0 : ℂ) (Metric.mem_ball_self (by norm_num))).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun hev ↦ (show h₀ 1 ≠ 0 by simpa [h₀, v] using hp_ne) <|
        hh₀_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 2).isPreconnected
          (Metric.mem_ball_self (by norm_num)) hev (Metric.mem_ball.mpr (by rw [dist_zero_right, norm_one]; norm_num))
  obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ := Metric.mem_nhdsWithin_iff.mp hh₀_ne_nhds
  let R : ℝ := min (1 / 2) (R₀ / 2)
  have hR_pos : 0 < R := lt_min (by norm_num) (half_pos hR₀_pos)
  have hR_lt1 : R < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hR_avoid : ∀ t ∈ Metric.sphere (0 : ℂ) R, HalfPlaneFn H (z₀ + t • v) ≠ 0 := fun t ht ↦
    hR₀_lt ⟨Metric.mem_ball.mpr (by rw [Metric.mem_sphere.mp ht]; linarith [min_le_right (1 / 2) (R₀ / 2)]),
      fun h0 ↦ hR_pos.ne' (by rw [← Metric.mem_sphere.mp ht, h0, dist_self])⟩
  have hex_cov : ∃ δ ∈ Set.Ioo 0 r, ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ Metric.sphere (0 : ℂ) R,
      HalfPlaneFn H (z + t • v) ≠ 0 := by
    have hcont : ContinuousOn (fun q : (InfinitePlace F → ℂ) × ℂ ↦ HalfPlaneFn H (q.1 + q.2 • v))
        (Metric.ball z₀ r ×ˢ Metric.ball (0 : ℂ) 2) :=
      hH.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun q hq ↦
        hcb3_hs (hin_disk q.1 (Metric.ball_subset_closedBall hq.1) q.2 hq.2)
    have hpt : ∀ t ∈ Metric.sphere (0 : ℂ) R, ∃ δt > 0, ∃ εt > 0,
        ∀ z ∈ Metric.ball z₀ δt, ∀ s ∈ Metric.ball t εt, HalfPlaneFn H (z + s • v) ≠ 0 := fun t ht ↦ by
      have ht2 : t ∈ Metric.ball (0 : ℂ) 2 :=
        Metric.mem_ball.mpr (by rw [Metric.mem_sphere, dist_zero_right] at ht; rw [dist_zero_right]; linarith)
      have hc := (hcont.continuousAt (x := (z₀, t)) ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hr, ht2⟩)).eventually_ne (hR_avoid t ht)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hc
      obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := hc
      obtain ⟨δt, hδt, hδt_sub⟩ := Metric.mem_nhds_iff.mp hP₁
      obtain ⟨εt, hεt, hεt_sub⟩ := Metric.mem_nhds_iff.mp hP₂
      exact ⟨δt, hδt, εt, hεt, fun z hz s hs ↦ hP (hδt_sub hz) (hεt_sub hs)⟩
    choose δt hδt εt hεt hpt_spec using hpt
    let U : ℂ → Set ℂ := fun t ↦ if ht : t ∈ Metric.sphere (0 : ℂ) R then Metric.ball t (εt t ht) else ∅
    have hU_open : ∀ t, IsOpen (U t) := fun t ↦ by dsimp only [U]; split_ifs; exact Metric.isOpen_ball; exact isOpen_empty
    have hU_mem : ∀ t (ht : t ∈ Metric.sphere (0 : ℂ) R), t ∈ U t := fun t ht ↦ by
      dsimp only [U]; split_ifs; exact Metric.mem_ball_self (hεt t ht)
    obtain ⟨T₀, hT_sub, hT_fin, hT_cov⟩ := (isCompact_sphere (0 : ℂ) R).elim_finite_subcover_image
      (fun t _ ↦ hU_open t) (fun t ht ↦ Set.mem_biUnion ht (hU_mem t ht))
    let T : Finset ℂ := hT_fin.toFinset
    let δ : ℝ := min (r / 2) (T.inf' (by
      rcases T.eq_empty_or_nonempty with hTe | hne
      · exfalso
        have hmem := hT_cov (by simp [abs_of_pos hR_pos] : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R)
        obtain ⟨t₀, ht₀, _⟩ := Set.mem_iUnion₂.mp hmem
        have : t₀ ∈ T := hT_fin.mem_toFinset.mpr ht₀
        rw [hTe] at this; exact Finset.notMem_empty t₀ this
      · exact hne) fun t ↦ if ht : t ∈ Metric.sphere (0 : ℂ) R then δt t ht else r)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) ((Finset.lt_inf'_iff _).mpr fun t htT ↦ by
      have ht := hT_sub (hT_fin.mem_toFinset.mp htT); split_ifs; exact hδt t ht)
    refine ⟨δ, ⟨hδ_pos, (min_le_left _ _).trans_lt (half_lt_self hr)⟩, fun z hz t ht ↦ ?_⟩
    obtain ⟨t₀, ht₀T, ht_in⟩ := Set.mem_iUnion₂.mp (hT_cov ht)
    have ht₀ := hT_sub ht₀T; dsimp only [U] at ht_in; split_ifs at ht_in
    have ht₀' : t₀ ∈ T := hT_fin.mem_toFinset.mpr ht₀T
    have hδ_le : δ ≤ δt t₀ ht₀ := (min_le_right _ _).trans
      ((Finset.inf'_le (fun t ↦ if ht : t ∈ Metric.sphere (0 : ℂ) R then δt t ht else r) ht₀').trans_eq
        (by split_ifs; rfl))
    exact hpt_spec t₀ ht₀ z (Metric.ball_subset_ball hδ_le hz) t ht_in
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_avoid⟩ := hex_cov
  have hball_sub : Metric.ball z₀ δ ⊆ halfSpaceSet F := fun z hz ↦
    hcb3_hs (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
  let g : (InfinitePlace F → ℂ) → ℂ := fun z ↦ (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Φ₀ (z + circleMap 0 R θ • v)
  have hQ_maps : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ, z + circleMap 0 R θ • v ∈ halfSpaceSet F :=
    fun z hz θ ↦ hcb3_hs (hin_disk z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz))
      (circleMap 0 R θ) (Metric.mem_ball.mpr (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hR_pos]; linarith)))
  have hQ_ne : ∀ z ∈ Metric.ball z₀ δ, ∀ θ : ℝ, B.H_bir (z + circleMap 0 R θ • v) ≠ 0 :=
    fun z hz θ ↦ by
      have hne := hδ_avoid z hz (circleMap 0 R θ) (circleMap_mem_sphere (0 : ℂ) hR_pos.le θ)
      simpa only [HalfPlaneFn, H, UpperHalfPlane.ofComplex_apply_of_im_pos (hQ_maps z hz θ _)] using hne
  have hΦ_an : ∀ z ∈ halfSpaceSet F, B.H_bir z ≠ 0 → AnalyticAt ℂ Φ₀ z := fun z hz hne ↦
    (exists_local_unramified_rel_and_bound hg U c B φO hφO hz).choose_spec.choose_spec.2.2.1 hne
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ δ) := fun z hz ↦ by
    let F_fn (y : InfinitePlace F → ℂ) (θ : ℝ) : ℂ := Φ₀ (y + circleMap 0 R θ • v)
    have hmap : Continuous (fun q : (InfinitePlace F → ℂ) × ℝ ↦ q.1 + circleMap 0 R q.2 • v) :=
      continuous_fst.add ((continuous_circleMap 0 R).comp continuous_snd |>.smul continuous_const)
    have hF_an_on : ∀ q ∈ Metric.ball z₀ δ ×ˢ Set.uIcc 0 (2 * Real.pi),
        AnalyticAt ℂ Φ₀ (q.1 + circleMap 0 R q.2 • v) := fun q hq ↦
      hΦ_an _ (hQ_maps q.1 hq.1 q.2) (hQ_ne q.1 hq.1 q.2)
    have hF₁ : ContinuousOn F_fn.uncurry (Metric.ball z₀ δ ×ˢ Set.uIcc 0 (2 * Real.pi)) := fun q hq ↦
      ((hF_an_on q hq).continuousAt.comp (g := Φ₀)
        (f := fun p : (InfinitePlace F → ℂ) × ℝ ↦ p.1 + circleMap 0 R p.2 • v)
        hmap.continuousAt).continuousWithinAt
    have hF₂ : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        DifferentiableOn ℂ (fun y ↦ F_fn y θ) (Metric.ball z₀ δ) := fun θ hθ y hy ↦ by
      have htr : DifferentiableAt ℂ (fun x : InfinitePlace F → ℂ ↦ x + circleMap 0 R θ • v) y :=
        ((hasFDerivAt_id y).add_const (circleMap 0 R θ • v)).differentiableAt
      exact ((hF_an_on (y, θ) ⟨hy, hθ⟩).differentiableAt.comp y htr).differentiableWithinAt
    have hfderiv_eq : ∀ q ∈ Metric.ball z₀ δ ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi),
        fderiv ℂ (fun y ↦ F_fn y q.2) q.1 = fderiv ℂ Φ₀ (q.1 + circleMap 0 R q.2 • v) := fun q hq ↦ by
      have htr : HasFDerivAt (fun x : InfinitePlace F → ℂ ↦ x + circleMap 0 R q.2 • v)
          (ContinuousLinearMap.id ℂ _) q.1 := (hasFDerivAt_id q.1).add_const _
      exact (HasFDerivAt.comp q.1 ((hF_an_on q hq).differentiableAt.hasFDerivAt) htr).fderiv.trans
        (ContinuousLinearMap.comp_id _)
    have hF₃ : ContinuousOn (fun q : (InfinitePlace F → ℂ) × ℝ ↦ fderiv ℂ (fun y ↦ F_fn y q.2) q.1)
        (Metric.ball z₀ δ ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      ContinuousOn.congr (f := fun q : (InfinitePlace F → ℂ) × ℝ ↦
          fderiv ℂ Φ₀ (q.1 + circleMap 0 R q.2 • v))
        (fun q hq ↦ ((hF_an_on q hq).fderiv.continuousAt.comp (g := fderiv ℂ Φ₀)
          (f := fun p : (InfinitePlace F → ℂ) × ℝ ↦ p.1 + circleMap 0 R p.2 • v)
          hmap.continuousAt).continuousWithinAt)
        hfderiv_eq
    have hderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := MeasureTheory.volume) (f := F_fn) (Metric.isOpen_ball.mem_nhds hz) hF₁ hF₂ hF₃
    exact (hderiv.const_smul (2 * Real.pi)⁻¹).differentiableAt.differentiableWithinAt
  refine ⟨δ, hδ_pos, hball_sub, g, hg_diff, fun z hz hz_ne ↦ ?_⟩
  let R₁ : ℝ := (R + 3 / 2) / 2
  have hR_lt_R₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt_2 : R₁ < 2 := by dsimp only [R₁]; linarith
  let h_z : ℂ → ℂ := fun t ↦ HalfPlaneFn H (z + t • v)
  have hhz_diff : DifferentiableOn ℂ h_z (Metric.ball 0 2) := fun t ht ↦ by
    have htr : DifferentiableAt ℂ (fun s : ℂ ↦ z + s • v) t :=
      (differentiableAt_const z).add ((differentiableAt_id (𝕜 := ℂ)).smul_const v)
    exact ((hH.differentiableAt (isOpen_halfSpaceSet.mem_nhds (hcb3_hs (hin_disk z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz)) t ht)))).comp t
      htr).differentiableWithinAt
  have hhz_an : AnalyticOnNhd ℂ h_z (Metric.ball 0 2) := hhz_diff.analyticOnNhd Metric.isOpen_ball
  have hhz_R : h_z (R : ℂ) ≠ 0 := hδ_avoid z hz (R : ℂ) (by simp [abs_of_pos hR_pos])
  have hZ_fin := finite_zeros_on_closedBall hhz_an (t₁ := (R : ℂ))
    (Metric.mem_ball.mpr (by rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; linarith))
    hhz_R hR₁_lt_2
  let Z : Finset ℂ := hZ_fin.toFinset
  let q_z : ℂ → ℂ := fun t ↦ Φ₀ (z + t • v)
  have hqz_diff : DifferentiableOn ℂ q_z (Metric.ball 0 R₁ \ (↑Z : Set ℂ)) := fun t ⟨htR₁, htZ⟩ ↦ by
    have ht2 : t ∈ Metric.ball (0 : ℂ) 2 :=
      Metric.mem_ball.mpr (by rw [Metric.mem_ball, dist_zero_right] at htR₁; rw [dist_zero_right]; linarith)
    have htz : h_z t ≠ 0 := fun h0 ↦ htZ (hZ_fin.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall htR₁, h0⟩)
    have htr : DifferentiableAt ℂ (fun s : ℂ ↦ z + s • v) t :=
      (differentiableAt_const z).add ((differentiableAt_id (𝕜 := ℂ)).smul_const v)
    have hin : z + t • v ∈ halfSpaceSet F :=
      hcb3_hs (hin_disk z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz)) t ht2)
    have hBne : B.H_bir (z + t • v) ≠ 0 := by
      simpa only [h_z, HalfPlaneFn, H, UpperHalfPlane.ofComplex_apply_of_im_pos (hin _)] using htz
    exact ((hΦ_an _ hin hBne).differentiableAt.comp t htr).differentiableWithinAt
  have hqz_bd : ∀ c ∈ Metric.ball (0 : ℂ) R₁,
      BddAbove (norm ∘ q_z '' ((Metric.ball c 1 ∩ Metric.ball 0 R₁) \ (↑Z : Set ℂ))) :=
    fun c _ ↦ ⟨max M_bdd 0, by
      rintro _ ⟨t, ⟨⟨_, htR₁⟩, htZ⟩, rfl⟩
      have ht2 : t ∈ Metric.ball (0 : ℂ) 2 :=
        Metric.mem_ball.mpr (by rw [Metric.mem_ball, dist_zero_right] at htR₁; rw [dist_zero_right]; linarith)
      have hin := hcb3 (hin_disk z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_lt.le hz)) t ht2)
      have hin_hs := hr_bdd_sub hin
      have htz : h_z t ≠ 0 := fun h0 ↦ htZ (hZ_fin.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall htR₁, h0⟩)
      have hBne : B.H_bir (z + t • v) ≠ 0 := by
        simpa only [h_z, HalfPlaneFn, H, UpperHalfPlane.ofComplex_apply_of_im_pos (hin_hs _)] using htz
      dsimp only [q_z, Φ₀, Function.comp_apply]
      split_ifs with h_cond
      · exact (h_bd_pt _ hin _).trans (le_max_left _ _)
      · exact absurd ⟨hBne, hin_hs⟩ h_cond⟩
  obtain ⟨Q_z, hQz_diff, hQz_eq⟩ := remove_finite_singularities_on_ball (Metric.ball 0 R₁) Metric.isOpen_ball Z hqz_diff hqz_bd
  have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) (c := 0) (w := 0) (R := R) (s := ∅) Set.countable_empty (Metric.mem_ball_self hR_pos)
    (hQz_diff.continuousOn.mono (fun t ht ↦ Metric.mem_ball.mpr
      (by rw [Metric.mem_closedBall, dist_zero_right] at ht; rw [dist_zero_right]; linarith)))
    (fun t ht ↦ hQz_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hR_lt_R₁.le ht.1)))
  have hint_eq : (2 * Real.pi * Complex.I)⁻¹ • ∮ t in C(0, R), (t - 0)⁻¹ • Q_z t = g z := by
    have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        deriv (circleMap 0 R) θ • ((circleMap 0 R θ - 0)⁻¹ • Q_z (circleMap 0 R θ)) =
          Complex.I * Φ₀ (z + circleMap 0 R θ • v) := by
      intro θ _
      have hcR : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) R₁ \ (↑Z : Set ℂ) := by
        refine ⟨Metric.mem_ball.mpr (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hR_pos]; linarith), fun hzZ ↦ ?_⟩
        exact hδ_avoid z hz (circleMap 0 R θ) (circleMap_mem_sphere (0 : ℂ) hR_pos.le θ)
          (hZ_fin.mem_toFinset.mp hzZ).2
      rw [hQz_eq _ hcR, deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
      have hne0 : circleMap 0 R θ ≠ 0 := fun h0 ↦
        hR_pos.ne' (by simpa [norm_circleMap_zero, abs_of_pos hR_pos] using congrArg norm h0)
      calc (circleMap 0 R θ * Complex.I) * ((circleMap 0 R θ)⁻¹ * q_z (circleMap 0 R θ))
            = Complex.I * ((circleMap 0 R θ * (circleMap 0 R θ)⁻¹) * q_z (circleMap 0 R θ)) := by ring
        _ = Complex.I * q_z (circleMap 0 R θ) := by rw [mul_inv_cancel₀ hne0, one_mul]
    change (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), _ =
      ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), _
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, smul_eq_mul,
      Complex.real_smul, ← mul_assoc]
    congr 1; push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hz_nZ : (0 : ℂ) ∉ (↑Z : Set ℂ) := fun h0 ↦ hz_ne <| by
    have h0' := (hZ_fin.mem_toFinset.mp h0).2
    simpa [h_z, HalfPlaneFn, H, UpperHalfPlane.ofComplex_apply_of_im_pos ((hball_sub hz) _)] using h0'
  rw [← hint_eq, hcif, hQz_eq 0 ⟨Metric.mem_ball_self (hR_pos.trans hR_lt_R₁), hz_nZ⟩]
  dsimp only [q_z, Φ₀]
  rw [zero_smul, add_zero]

theorem exists_holomorphic_kConstRatioUnr (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    ∃ φ : HilbertHalfSpace F → ℂ, IsHolomorphic φ ∧
      ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
        φ τ = kConstRatioUnr hg U c B φO hφO τ hτ := by
  let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let H : HilbertHalfSpace F → ℂ := fun τ ↦ B.H_bir (fun w ↦ (τ w : ℂ))
  have hH : IsHolomorphic H := fun z hz ↦ by
    have hev : (fun x ↦ B.H_bir x) =ᶠ[𝓝 z] HalfPlaneFn H :=
      Filter.eventually_of_mem (isOpen_halfSpaceSet.mem_nhds hz) fun x hx ↦ by
        change B.H_bir x = B.H_bir (fun w ↦ ((UpperHalfPlane.ofComplex (x w) : UpperHalfPlane) : ℂ))
        congr 1; funext w
        exact congrArg (fun u : UpperHalfPlane ↦ (u : ℂ))
          (UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)).symm
    exact ((B.hH_an z hz).congr hev).differentiableAt.differentiableWithinAt
  have hH_ne : ∃ τ₀, H τ₀ ≠ 0 := ⟨(U.G.X c).τ₀, B.hH_τ₀⟩
  have hloc := fun z₀ (hz₀ : z₀ ∈ halfSpaceSet F) ↦
    exists_local_holomorphic_kConstRatioUnr hg U c B φO hφO hz₀
  let f₀ : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    if hz : z ∈ halfSpaceSet F then (hloc z hz).choose_spec.2.2.choose z else 0
  have hf₀_agree : ∀ z₀ (hz₀ : z₀ ∈ halfSpaceSet F),
      Set.EqOn f₀ (hloc z₀ hz₀).choose_spec.2.2.choose (Metric.ball z₀ (hloc z₀ hz₀).choose) := by
    intro z₀ hz₀ w hw
    have hw_hs : w ∈ halfSpaceSet F := (hloc z₀ hz₀).choose_spec.2.1 hw
    dsimp only [f₀]
    rw [dite_eq_left hw_hs]
    let g₀ := (hloc z₀ hz₀).choose_spec.2.2.choose
    let g₁ := (hloc w hw_hs).choose_spec.2.2.choose
    have hg₀_cont : ContinuousAt g₀ w :=
      ((hloc z₀ hz₀).choose_spec.2.2.choose_spec.1.differentiableAt
        (Metric.isOpen_ball.mem_nhds hw)).continuousAt
    have hg₁_cont : ContinuousAt g₁ w :=
      ((hloc w hw_hs).choose_spec.2.2.choose_spec.1.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hloc w hw_hs).choose_spec.1))).continuousAt
    refine tendsto_nhds_unique_of_frequently_eq hg₁_cont hg₀_cont ?_
    rw [Filter.frequently_iff]; intro U_nh hU_nh
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_nh
      ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
        ⟨hw, Metric.mem_ball_self (hloc w hw_hs).choose_spec.1⟩))
    obtain ⟨u, hu_mem, hu_ne⟩ := holomorphic_dense_ne_zero hH hH_ne hw_hs hε
    have huU := hε_sub hu_mem.1
    have huB_ne : B.H_bir u ≠ 0 := by
      simpa only [HalfPlaneFn, H, UpperHalfPlane.ofComplex_apply_of_im_pos (hu_mem.2 _)] using hu_ne
    refine ⟨u, huU.1, ?_⟩
    dsimp only [g₁, g₀]
    rw [(hloc w hw_hs).choose_spec.2.2.choose_spec.2 u huU.2.2 huB_ne,
      (hloc z₀ hz₀).choose_spec.2.2.choose_spec.2 u huU.2.1 huB_ne]
  let φ : HilbertHalfSpace F → ℂ := fun τ ↦ f₀ (fun w ↦ (τ w : ℂ))
  have hφ_hol : IsHolomorphic φ := fun z hz ↦ by
    have hev : (fun x ↦ f₀ x) =ᶠ[𝓝 z] (hloc z hz).choose_spec.2.2.choose :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z (hloc z hz).choose_spec.1)
        fun w hw ↦ hf₀_agree z hz hw
    have hdiff_f₀ : DifferentiableAt ℂ f₀ z :=
      ((hloc z hz).choose_spec.2.2.choose_spec.1.differentiableAt
        (Metric.ball_mem_nhds z (hloc z hz).choose_spec.1)).congr_of_eventuallyEq hev
    exact (hdiff_f₀.congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_halfSpaceSet.mem_nhds hz) fun x hx ↦ by
        dsimp only [φ]
        congr 1; funext w
        exact congrArg (fun u : UpperHalfPlane ↦ (u : ℂ))
          (UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)))).differentiableWithinAt
  refine ⟨φ, hφ_hol, fun τ hτ ↦ ?_⟩
  let z : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz : z ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
  change f₀ z = _
  rw [hf₀_agree z hz (Metric.mem_ball_self (hloc z hz).choose_spec.1),
    (hloc z hz).choose_spec.2.2.choose_spec.2 z (Metric.mem_ball_self (hloc z hz).choose_spec.1) hτ]
  dsimp only
  rw [dite_eq_left ⟨hτ, hz⟩]
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (z w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  simp only [hτ_eq]

end HolomorphicExtension

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
