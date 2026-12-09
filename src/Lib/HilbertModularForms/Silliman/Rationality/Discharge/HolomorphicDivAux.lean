module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Lemma

/-!
# Analytic Helpers for Holomorphic Quotient Extraction (`HolomorphicDivAux`)

1. `holomorphic_eq_of_eqOn_ne_zero` and `holomorphic_dense_ne_zero`: nonvanishing on a dense subset.
2. `continuousOn_fderiv_halfSpace`: continuity of `fderiv ℂ` on `halfSpaceSet F`.
3. `remove_finite_singularities_on_ball` and `finite_zeros_on_closedBall`: 1D isolated-zero
   and removable-singularity helpers.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Topology Interval

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section HolomorphicDivHelpers

variable {F : Type} [Field F] [NumberField F]

abbrev HalfPlaneFn (φ : HilbertHalfSpace F → ℂ) : (InfinitePlace F → ℂ) → ℂ :=
  fun z ↦ φ fun w ↦ UpperHalfPlane.ofComplex (z w)

lemma halfPlaneFn_ofComplex {φ : HilbertHalfSpace F → ℂ} (τ : HilbertHalfSpace F) :
    HalfPlaneFn φ (fun w ↦ (τ w : ℂ)) = φ τ := by
  dsimp only [HalfPlaneFn]; congr 1; funext w
  exact UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos

theorem holomorphic_eq_of_eqOn_ne_zero {H f g : HilbertHalfSpace F → ℂ}
    (hH : IsHolomorphic H) (hH_ne : ∃ τ₀, H τ₀ ≠ 0) (hf : IsHolomorphic f) (hg : IsHolomorphic g)
    (heq : ∀ τ, H τ ≠ 0 → f τ = g τ) : f = g := by
  let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  obtain ⟨τ₀, hτ₀⟩ := hH_ne
  have hHR : (⟨H, hH⟩ : HolomorphicHalfSpaceRing F) ≠ 0 :=
    fun h0 ↦ hτ₀ (congrArg (fun x : HolomorphicHalfSpaceRing F ↦ x.1 τ₀) h0)
  have hmul : ((⟨f, hf⟩ : HolomorphicHalfSpaceRing F) - ⟨g, hg⟩) * ⟨H, hH⟩ = 0 := by
    ext τ; change (f τ - g τ) * H τ = 0
    by_cases h0 : H τ = 0 <;> simp [h0, heq]
  exact congrArg Subtype.val (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hHR))

theorem holomorphic_dense_ne_zero {H : HilbertHalfSpace F → ℂ} (hH : IsHolomorphic H)
    (hH_ne : ∃ τ₀, H τ₀ ≠ 0) {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ Metric.ball z₀ δ ∩ halfSpaceSet F, HalfPlaneFn H z ≠ 0 := by
  obtain ⟨τ₀, hτ₀⟩ := hH_ne
  let p : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  have hp : p ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hp_ne : HalfPlaneFn H p ≠ 0 := by rwa [halfPlaneFn_ofComplex]
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ min (z₀ w).im (p w).im
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ lt_min (hz₀ w) (hp w)
  let M : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦
    (z₀ w).im + (p w).im + |(p w).re - (z₀ w).re|
  have hM : 0 < M := by
    have := Finset.le_sup' (fun w : InfinitePlace F ↦ (z₀ w).im + (p w).im + |(p w).re - (z₀ w).re|)
      (Finset.mem_univ (Classical.arbitrary _))
    linarith [hz₀ (Classical.arbitrary _), hp (Classical.arbitrary _),
      abs_nonneg ((p (Classical.arbitrary _)).re - (z₀ (Classical.arbitrary _)).re)]
  let ε : ℝ := m / (2 * M)
  have hε : 0 < ε := by positivity
  let R : Set ℂ := {t : ℂ | -ε < t.re ∧ t.re < 1 + ε ∧ -ε < t.im ∧ t.im < ε}
  have hR_open : IsOpen R := by
    have h1 : R = (Complex.re ⁻¹' Set.Ioi (-ε)) ∩ (Complex.re ⁻¹' Set.Iio (1 + ε)) ∩
        ((Complex.im ⁻¹' Set.Ioi (-ε)) ∩ (Complex.im ⁻¹' Set.Iio ε)) := by ext t; simp [R, and_assoc]
    rw [h1]; exact ((isOpen_Ioi.preimage Complex.continuous_re).inter
      (isOpen_Iio.preimage Complex.continuous_re)).inter
      ((isOpen_Ioi.preimage Complex.continuous_im).inter (isOpen_Iio.preimage Complex.continuous_im))
  have hR_conv : Convex ℝ R := fun a ha b hb u v hu hv huv ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero]
    · have := ha.1; have := hb.1
      cases eq_or_lt_of_le hu <;> cases eq_or_lt_of_le hv <;> nlinarith
    · have := ha.2.1; have := hb.2.1
      cases eq_or_lt_of_le hu <;> cases eq_or_lt_of_le hv <;> nlinarith
    · have := ha.2.2.1; have := hb.2.2.1
      cases eq_or_lt_of_le hu <;> cases eq_or_lt_of_le hv <;> nlinarith
    · have := ha.2.2.2; have := hb.2.2.2
      cases eq_or_lt_of_le hu <;> cases eq_or_lt_of_le hv <;> nlinarith
  let γ : ℂ → (InfinitePlace F → ℂ) := fun t ↦ (1 - t) • z₀ + t • p
  have hγ_maps : Set.MapsTo γ R (halfSpaceSet F) := fun t ht w ↦ by
    have hmw : m ≤ min (z₀ w).im (p w).im :=
      Finset.inf'_le (fun w ↦ min (z₀ w).im (p w).im) (Finset.mem_univ w)
    have hMw : (z₀ w).im + (p w).im + |(p w).re - (z₀ w).re| ≤ M :=
      (Finset.le_sup' (fun w ↦ (z₀ w).im + (p w).im + |(p w).re - (z₀ w).re|)
        (Finset.mem_univ w)).trans (by linarith)
    have him : ((γ t) w).im = (1 - t.re) * (z₀ w).im + t.re * (p w).im +
        t.im * ((p w).re - (z₀ w).re) := by simp [γ, Complex.add_im, Complex.mul_im]; ring
    have hlin : m - ε * ((z₀ w).im + (p w).im) ≤ (1 - t.re) * (z₀ w).im + t.re * (p w).im := by
      have hz_le : m ≤ (z₀ w).im := hmw.trans (min_le_left _ _)
      have hp_le : m ≤ (p w).im := hmw.trans (min_le_right _ _)
      by_cases ht0 : t.re < 0
      · nlinarith [hz₀ w, hp w, ht.1]
      · by_cases ht1 : 1 < t.re <;> nlinarith [hz₀ w, hp w, ht.2.1]
    have habs : -ε * |(p w).re - (z₀ w).re| ≤ t.im * ((p w).re - (z₀ w).re) := by
      have h1 := mul_le_mul_of_nonneg_right (abs_lt.mpr ⟨ht.2.2.1, ht.2.2.2⟩).le (abs_nonneg ((p w).re - (z₀ w).re))
      rw [← abs_mul] at h1; linarith [neg_abs_le (t.im * ((p w).re - (z₀ w).re))]
    have hεM : ε * M = m / 2 := by dsimp only [ε]; field_simp [hM.ne']
    have hε_bnd : ε * ((z₀ w).im + (p w).im + |(p w).re - (z₀ w).re|) ≤ m / 2 :=
      (mul_le_mul_of_nonneg_left hMw hε.le).trans_eq hεM
    change 0 < ((γ t) w).im; rw [him]; linarith
  have hcomp_an : AnalyticOnNhd ℂ (HalfPlaneFn H ∘ γ) R := by
    have hγ_diff : Differentiable ℂ γ := fun t ↦
      (((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const z₀).add
        (differentiable_id.smul_const p) t
    exact (hH.comp hγ_diff.differentiableOn hγ_maps).analyticOnNhd hR_open
  have hnot_ev : ¬(HalfPlaneFn H ∘ γ) =ᶠ[𝓝 (0 : ℂ)] 0 := fun hev ↦ hp_ne <| by
    have h0R : (0 : ℂ) ∈ R := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
    have h1R : (1 : ℂ) ∈ R := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.one_re, Complex.one_im] <;> linarith
    simpa [γ] using hcomp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hR_conv.isPreconnected h0R hev h1R
  let r₀ : ℝ := min (ε / 2) (δ / (2 * (‖p - z₀‖ + 1)))
  have hr₀ : 0 < r₀ := lt_min (half_pos hε) (by positivity)
  have hex_t : ∃ t ∈ Metric.ball (0 : ℂ) r₀, (HalfPlaneFn H ∘ γ) t ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hnot_ev (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) hnone)
  obtain ⟨t, ht_ball, ht_ne⟩ := hex_t
  have ht_R : t ∈ R := by
    have ht_n : ‖t‖ < ε / 2 := (by simpa [Metric.mem_ball, dist_zero_right] using ht_ball : ‖t‖ < r₀).trans_le (min_le_left _ _)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [abs_lt.mp ((Complex.abs_re_le_norm t).trans_lt ht_n),
      abs_lt.mp ((Complex.abs_im_le_norm t).trans_lt ht_n)]
  refine ⟨γ t, ⟨?_, hγ_maps ht_R⟩, ht_ne⟩
  rw [Metric.mem_ball, dist_eq_norm,
    show γ t - z₀ = t • (p - z₀) from funext fun w ↦ by simp only [γ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
    norm_smul]
  have ht_d : ‖t‖ < δ / (2 * (‖p - z₀‖ + 1)) :=
    (by simpa [Metric.mem_ball, dist_zero_right] using ht_ball : ‖t‖ < r₀).trans_le (min_le_right _ _)
  calc ‖t‖ * ‖p - z₀‖ ≤ ‖t‖ * (‖p - z₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (δ / (2 * (‖p - z₀‖ + 1))) * (‖p - z₀‖ + 1) := mul_lt_mul_of_pos_right ht_d (by positivity)
    _ = δ / 2 := by field_simp
    _ < δ := half_lt_self hδ

theorem continuousOn_fderiv_halfSpace {G : (InfinitePlace F → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G (halfSpaceSet F)) : ContinuousOn (fderiv ℂ G) (halfSpaceSet F) := by
  intro x₀ hx₀
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_halfSpaceSet.mem_nhds hx₀)
  let r : ℝ := R / 4; have hr : 0 < r := by positivity
  have hcb_sub : Metric.closedBall x₀ (3 * r) ⊆ halfSpaceSet F := fun z hz ↦
    hR_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp only [r]; linarith)))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ (3 * r)).image_of_continuousOn
    ((hG.mono hcb_sub).continuousOn.norm)).bddAbove
  let part (w : InfinitePlace F) (x : InfinitePlace F → ℂ) : ℂ :=
    (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 r) θ • (((circleMap 0 r θ) ^ 2)⁻¹ • G (x + circleMap 0 r θ • Pi.single w 1))
  have hin_disk : ∀ x ∈ Metric.ball x₀ r, ∀ s ∈ Metric.closedBall (0 : ℂ) (3 * r / 2),
      ∀ w : InfinitePlace F, x + s • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ) ∈ Metric.closedBall x₀ (3 * r) := by
    intro x hx s hs w
    rw [Metric.mem_closedBall, dist_eq_norm] at hs ⊢
    have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hs' : ‖s‖ ≤ 3 * r / 2 := by simpa using hs
    have hsing : ‖(Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)‖ ≤ 1 := by rw [Pi.norm_single, norm_one]
    have hm : ‖s‖ * ‖(Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)‖ ≤ 3 * r / 2 := by
      calc ‖s‖ * ‖(Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)‖ ≤ (3 * r / 2) * 1 :=
            mul_le_mul hs' hsing (norm_nonneg _) (by positivity)
        _ = 3 * r / 2 := mul_one _
    calc ‖(x + s • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)) - x₀‖ =
          ‖(x - x₀) + s • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖s • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + ‖s‖ * ‖(Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)‖ := by rw [norm_smul]
      _ ≤ 3 * r := by linarith
  have hpart_eq : ∀ x ∈ Metric.ball x₀ r, ∀ w : InfinitePlace F,
      part w x = (fderiv ℂ G x) (Pi.single w (1 : ℂ)) := fun x hx w ↦ by
    let ψ : ℂ → ℂ := fun s ↦ G (x + s • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ))
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 (3 * r / 2)) := fun s hs ↦
      ((hG.differentiableAt (isOpen_halfSpaceSet.mem_nhds (hcb_sub (hin_disk x hx s
        (Metric.ball_subset_closedBall hs) w)))).comp s
        ((differentiableAt_const x).add (differentiableAt_id.smul_const _))).differentiableWithinAt
    have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball (c := 0) (w₀ := 0) (R := r) (f := ψ)
      (fun s hs ↦ Metric.mem_ball.mpr (by rw [Metric.mem_closedBall, dist_zero_right] at hs; rw [dist_zero_right]; linarith))
      hψ_diff (Metric.mem_ball_self hr)
    simp only [sub_zero] at hcif
    change (2 * Real.pi * Complex.I)⁻¹ • ∮ s in C(0, r), ((s ^ 2)⁻¹ • ψ s) = _
    rw [hcif]
    have hx_in : x ∈ halfSpaceSet F :=
      hcb_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx))
    have hlin : HasDerivAt (fun t : ℂ ↦ x + t • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ))
        (Pi.single w (1 : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)).const_add x
    have hx0 : x + (0 : ℂ) • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ) = x := by simp
    have hG_at : HasFDerivAt G (fderiv ℂ G x) (x + (0 : ℂ) • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)) := by
      rw [hx0]; exact (hG.differentiableAt (isOpen_halfSpaceSet.mem_nhds hx_in)).hasFDerivAt
    exact ((hG_at.comp_hasDerivAt 0 hlin).congr_deriv (by simp)).deriv
  have hpart_cont : ∀ w : InfinitePlace F, ContinuousAt (part w) x₀ := fun w ↦ by
    let F_int (x : InfinitePlace F → ℂ) (θ : ℝ) : ℂ :=
      (circleMap 0 r θ * Complex.I) • (((circleMap 0 r θ) ^ 2)⁻¹ • G (x + circleMap 0 r θ • Pi.single w 1))
    have hpart_rew : ∀ x, part w x = (2 * Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int x θ := by
      intro x; dsimp only [part, F_int]; congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [deriv_circleMap]
    have hin_c : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + circleMap 0 r θ • Pi.single w 1 ∈ Metric.closedBall x₀ (3 * r) := fun x hx θ ↦
      hin_disk x hx _ (Metric.mem_closedBall.mpr (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr]; linarith)) w
    have hc_ne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ h0 ↦
      hr.ne' (by simpa [norm_circleMap_zero, abs_of_pos hr] using congrArg norm h0)
    have hdom := intervalIntegral.continuousAt_of_dominated_interval
      (μ := MeasureTheory.volume) (F := F_int)
      (x₀ := x₀) (bound := fun _ ↦ r⁻¹ * max M 0) (a := 0) (b := 2 * Real.pi)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx ↦ ContinuousOn.aestronglyMeasurable
        ((((continuous_circleMap 0 r).mul continuous_const).continuousOn).smul
          ((ContinuousOn.inv₀ (((continuous_circleMap 0 r).pow 2).continuousOn) fun θ _ h0 ↦
            hc_ne θ (sq_eq_zero_iff.mp h0)).smul
            ((hG.continuousOn.mono hcb_sub).comp
              ((continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)).continuousOn)
              fun θ _ ↦ hin_c x hx θ))) measurableSet_uIoc)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx ↦ Filter.Eventually.of_forall fun θ _ ↦ by
        have hc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
        dsimp only [F_int]
        rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_inv,
          norm_pow, Complex.norm_I, mul_one, hc, ← mul_assoc]
        have hGbd : ‖G (x + circleMap 0 r θ • Pi.single w 1)‖ ≤ max M 0 :=
          (hM ⟨_, hin_c x hx θ, rfl⟩).trans (le_max_left _ _)
        calc r * (r ^ 2)⁻¹ * ‖G (x + circleMap 0 r θ • Pi.single w 1)‖
              ≤ r * (r ^ 2)⁻¹ * max M 0 := by gcongr
          _ = r⁻¹ * max M 0 := by field_simp)
      intervalIntegrable_const (Filter.Eventually.of_forall fun θ _ ↦ by
        have hsum : ContinuousAt (fun x ↦ G (x + circleMap 0 r θ • Pi.single w 1)) x₀ :=
          ((hG.continuousOn.mono hcb_sub).comp (continuous_id.add continuous_const).continuousOn
            fun x hx ↦ hin_c x hx θ).continuousAt (Metric.ball_mem_nhds x₀ hr)
        exact (ContinuousAt.mul (f := fun _ ↦ circleMap 0 r θ * Complex.I) continuousAt_const
          (ContinuousAt.mul (f := fun _ ↦ (circleMap 0 r θ ^ 2)⁻¹) continuousAt_const hsum) :
          ContinuousAt (fun x ↦ F_int x θ) x₀))
    exact (hdom.const_smul (2 * Real.pi * Complex.I)⁻¹).congr
      (Filter.Eventually.of_forall fun x ↦ (hpart_rew x).symm)
  let L : (InfinitePlace F → ℂ) → ((InfinitePlace F → ℂ) →L[ℂ] ℂ) := fun x ↦
    ∑ w : InfinitePlace F, (part w x) • (ContinuousLinearMap.proj (R := ℂ) w : (InfinitePlace F → ℂ) →L[ℂ] ℂ)
  have hL_cont : ContinuousAt L x₀ := by
    have hsum : ∀ s : Finset (InfinitePlace F), ContinuousAt (fun x ↦
        ∑ w ∈ s, (part w x) • (ContinuousLinearMap.proj (R := ℂ) w : (InfinitePlace F → ℂ) →L[ℂ] ℂ)) x₀ := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert w s hws ih =>
        simp_rw [Finset.sum_insert hws]
        exact ContinuousAt.add
          (f := fun x ↦ part w x • (ContinuousLinearMap.proj (R := ℂ) w : (InfinitePlace F → ℂ) →L[ℂ] ℂ))
          (g := fun x ↦ ∑ w' ∈ s, part w' x • (ContinuousLinearMap.proj (R := ℂ) w' : (InfinitePlace F → ℂ) →L[ℂ] ℂ))
          (ContinuousAt.smul (f := part w) (g := fun _ ↦ _) (hpart_cont w) continuousAt_const) ih
    exact hsum Finset.univ
  have hL_eq : ∀ x ∈ Metric.ball x₀ r, fderiv ℂ G x = L x := fun x hx ↦ by
    ext v
    have hv : v = ∑ w : InfinitePlace F, (v w) • Pi.single w (1 : ℂ) := by
      ext w'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, L, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, hpart_eq x hx]
    refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
  exact (hL_cont.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ hr)
    fun x hx ↦ hL_eq x hx)).continuousWithinAt

theorem remove_finite_singularities_on_ball (U : Set ℂ) (hU : IsOpen U) (S : Finset ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U \ (↑S : Set ℂ)))
    (hbd : ∀ c ∈ U, BddAbove (norm ∘ f '' ((Metric.ball c 1 ∩ U) \ (↑S : Set ℂ)))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ ∀ t ∈ U \ (↑S : Set ℂ), F t = f t := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, by simpa using hf, fun _ _ ↦ rfl⟩
  | @insert c S hc ih =>
    by_cases hcU : c ∉ U
    · have hsub : U \ (↑S : Set ℂ) ⊆ U \ (↑(insert c S) : Set ℂ) := by
        intro z ⟨hzU, hzS⟩
        refine ⟨hzU, fun hz ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzS'
        · exact hcU hzU
        · exact hzS hzS'
      obtain ⟨F, hF, hFeq⟩ := ih (hf.mono hsub) fun z hz ↦ (hbd z hz).mono (Set.image_mono (by
        intro w hw; refine ⟨hw.1, fun h ↦ ?_⟩
        rcases Finset.mem_insert.mp h with rfl | hwS'
        · exact hcU hw.1.2
        · exact hw.2 hwS'))
      exact ⟨F, hF, fun t ⟨htU, ht⟩ ↦ hFeq t ⟨htU, fun h ↦ ht (Finset.mem_insert_of_mem h)⟩⟩
    · push Not at hcU
      let f' : ℂ → ℂ := Function.update f c ((nhdsWithin c {c}ᶜ).limUnder f)
      let s : Set ℂ := Metric.ball c 1 ∩ U ∩ (↑S : Set ℂ)ᶜ
      have hs_open : IsOpen s := (Metric.isOpen_ball.inter hU).inter S.finite_toSet.isClosed.isOpen_compl
      have hs_mem : c ∈ s := ⟨⟨Metric.mem_ball_self zero_lt_one, hcU⟩, hc⟩
      have hs_sub : s \ {c} ⊆ U \ (↑(insert c S) : Set ℂ) := fun z ⟨⟨⟨_, hzU⟩, hzS⟩, hzc⟩ ↦
        ⟨hzU, fun hz ↦ (Finset.mem_insert.mp hz).elim hzc hzS⟩
      have hs_sub2 : s \ {c} ⊆ (Metric.ball c 1 ∩ U) \ (↑(insert c S) : Set ℂ) :=
        fun z ⟨⟨hz1, hzS⟩, hzc⟩ ↦ ⟨hz1, fun hz ↦ (Finset.mem_insert.mp hz).elim hzc hzS⟩
      have hds : DifferentiableOn ℂ f' s := Complex.differentiableOn_update_limUnder_of_bddAbove
        (hs_open.mem_nhds hs_mem) (hf.mono hs_sub)
        ((hbd c hcU).mono (Set.image_mono hs_sub2))
      have hdf' : DifferentiableOn ℂ f' (U \ (↑S : Set ℂ)) := fun z ⟨hzU, hzS⟩ ↦ by
        by_cases hzc : z = c
        · exact hzc ▸ (hds.differentiableAt (hs_open.mem_nhds hs_mem)).differentiableWithinAt
        · have hmem : z ∈ U \ (↑(insert c S) : Set ℂ) := ⟨hzU, fun h ↦ (Finset.mem_insert.mp h).elim hzc hzS⟩
          exact ((hf.differentiableAt ((hU.sdiff (insert c S).finite_toSet.isClosed).mem_nhds hmem)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hzc)
              fun w hw ↦ Function.update_of_ne hw _ _)).differentiableWithinAt
      have hbd' : ∀ z ∈ U, BddAbove (norm ∘ f' '' ((Metric.ball z 1 ∩ U) \ (↑S : Set ℂ))) := fun z hzU ↦
        ((hbd z hzU).insert ‖f' c‖).mono (by
          rintro y ⟨w, hw, rfl⟩; by_cases hwc : w = c
          · exact hwc ▸ Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨w, ⟨hw.1,
              fun h ↦ (Finset.mem_insert.mp h).elim hwc hw.2⟩, by simp [f', Function.update_of_ne hwc]⟩)
      obtain ⟨F, hF, hFeq⟩ := ih hdf' hbd'
      exact ⟨F, hF, fun t ⟨htU, ht⟩ ↦ by
        rw [hFeq t ⟨htU, fun h ↦ ht (Finset.mem_insert_of_mem h)⟩]
        exact Function.update_of_ne (fun h ↦ ht (by rw [h]; exact Finset.mem_insert_self c S)) _ _⟩

theorem finite_zeros_on_closedBall {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 2))
    {t₁ : ℂ} (ht₁ : t₁ ∈ Metric.ball (0 : ℂ) 2) (ht₁_ne : h t₁ ≠ 0) {R₁ : ℝ} (hR₁ : R₁ < 2) :
    {t ∈ Metric.closedBall (0 : ℂ) R₁ | h t = 0}.Finite := by
  have hsub : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.ball (0 : ℂ) 2 := fun t ht ↦
    Metric.mem_ball.mpr (by rw [Metric.mem_closedBall, dist_zero_right] at ht; rw [dist_zero_right]; linarith)
  have hpt : ∀ t ∈ Metric.closedBall (0 : ℂ) R₁, ∃ ρ > 0, ∀ u ∈ Metric.ball t ρ, u ≠ t → h u ≠ 0 := by
    intro t ht
    have hne : ∀ᶠ u in 𝓝[≠] t, h u ≠ 0 :=
      (hh t (hsub ht)).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hev ↦ ht₁_ne <|
        hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 2).isPreconnected
          (hsub ht) hev ht₁
    exact Metric.mem_nhdsWithin_iff.mp hne |>.imp fun ρ ⟨hρ, hρ'⟩ ↦ ⟨hρ, fun u hu hne ↦ hρ' ⟨hu, hne⟩⟩
  choose ρ hρ hρ_spec using hpt
  let V : ℂ → Set ℂ := fun t ↦ if ht : t ∈ Metric.closedBall (0 : ℂ) R₁ then Metric.ball t (ρ t ht) else ∅
  have hV_open : ∀ t, IsOpen (V t) := fun t ↦ by
    dsimp only [V]; split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hV_mem : ∀ t (ht : t ∈ Metric.closedBall (0 : ℂ) R₁), t ∈ V t := fun t ht ↦ by
    dsimp only [V]; split_ifs
    exact Metric.mem_ball_self (hρ t ht)
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ := (isCompact_closedBall (0 : ℂ) R₁).elim_finite_subcover_image
    (fun t _ ↦ hV_open t) (fun t ht ↦ Set.mem_biUnion ht (hV_mem t ht))
  refine hT_fin.subset (fun t ⟨ht_cb, ht_z⟩ ↦ ?_)
  obtain ⟨t₀, ht₀T, ht_in⟩ := Set.mem_iUnion₂.mp (hT_cov ht_cb)
  have ht₀ := hT_sub ht₀T
  dsimp only [V] at ht_in
  split_ifs at ht_in
  · by_cases hteq : t = t₀
    · rwa [hteq]
    · exact absurd ht_z (hρ_spec t₀ ht₀ t ht_in hteq)
  · contradiction

end HolomorphicDivHelpers

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
