module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.CuspAnalyticQExp
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Lemma

/-!
# Laurent `q`-Expansion Identification via `AnalyticOnNhd`

Provides:
- `analyticOnNhd_tsum_of_bound`: uniform M-test holomorphy on `Metric.ball 0 1`.
- `laurentQExpansion_eq_expand_of_analyticOnNhd`: identifies `UpperHalfPlane.laurentQExpansion`
  with `PowerSeries.expand m hm (taylorSeriesAtZero F)` when `f z = F (qParam h z)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric PowerSeries TauCeti UpperHalfPlane
open scoped Manifold Topology

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma analyticOnNhd_tsum_of_bound {F_n : ℕ → ℂ → ℂ}
    (hdiff : ∀ n : ℕ, DifferentiableOn ℂ (F_n n) (Metric.ball 0 1))
    (hbound : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ) (w : ℂ), ‖w‖ < ρ → ‖F_n n w‖ ≤ u n) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' n : ℕ, F_n n w) (Metric.ball 0 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  let ρ := (‖w‖ + 1) / 2
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hwρ : w ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [ρ]; linarith
  obtain ⟨u, hu_sum, hu_le⟩ := hbound ρ hρ0 hρ1
  have hdiff_ρ : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, F_n n z) (Metric.ball 0 ρ) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun n ↦ (hdiff n).mono (Metric.ball_subset_ball hρ1.le)) Metric.isOpen_ball
      (fun n z hz ↦ hu_le n z (by rwa [Metric.mem_ball, dist_zero_right] at hz))
  exact (hdiff_ρ.analyticOnNhd Metric.isOpen_ball) w hwρ

lemma laurentQExpansion_eq_expand_of_analyticOnNhd {h m : ℕ} (hh : 0 < h) (hm : m ≠ 0)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) {f : ℍ → ℂ}
    (hf_eq : ∀ z : ℍ, f z = F (Function.Periodic.qParam (h : ℝ) z)) :
    UpperHalfPlane.laurentQExpansion ((m * h : ℕ) : ℝ) f =
      ((PowerSeries.expand m hm (taylorSeriesAtZero F) : PowerSeries ℂ) : LaurentSeries ℂ) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hmh_pos : (0 : ℝ) < ((m * h : ℕ) : ℝ) := by positivity
  have hF0 : AnalyticAt ℂ F 0 := hF 0 (Metric.mem_ball_self one_pos)
  let G : ℂ → ℂ := fun q ↦ F (q ^ m)
  have hpow0 : AnalyticAt ℂ (fun q : ℂ ↦ q ^ m) 0 := analyticAt_id.pow m
  have hF0' : AnalyticAt ℂ F ((fun q : ℂ ↦ q ^ m) 0) := by
    simpa [zero_pow hm] using hF0
  have hG_an : AnalyticAt ℂ G 0 := AnalyticAt.comp hF0' hpow0
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) ((m * h : ℕ) : ℝ) := by
    intro z
    by_cases hz : 0 < z.im
    · have hz' : 0 < (z + ((m * h : ℕ) : ℝ)).im := by simp [hz]
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz', hf_eq]
      congr 1
      have harg : (2 * ↑Real.pi * Complex.I * (z + ((m * h : ℕ) : ℝ)) / (h : ℝ)) =
          (2 * ↑Real.pi * Complex.I * z / (h : ℝ)) + (m : ℕ) * (2 * ↑Real.pi * Complex.I) := by
        have hh_ne : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
        push_cast; field_simp
      simp only [Function.Periodic.qParam, harg, Complex.exp_add,
        Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    · have hz_le : z.im ≤ 0 := not_lt.mp hz
      have hz'_le : (z + ((m * h : ℕ) : ℝ)).im ≤ 0 := by simp [hz_le]
      rw [Function.comp_apply, Function.comp_apply,
        UpperHalfPlane.ofComplex_apply_of_im_nonpos hz_le,
        UpperHalfPlane.ofComplex_apply_of_im_nonpos hz'_le]
  have hf_mdiff : MDiff f := by
    intro z
    have hq_norm : Function.Periodic.qParam (h : ℝ) z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr hh) z.im_pos
    have hq_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Function.Periodic.qParam (h : ℝ) w) (z : ℂ) := by
      change DifferentiableAt ℂ (fun w : ℂ ↦ cexp (2 * ↑Real.pi * Complex.I * w / (h : ℝ))) (z : ℂ)
      exact (((differentiableAt_const _).mul differentiableAt_id).div_const _).cexp
    have hF_diff : DifferentiableAt ℂ F (Function.Periodic.qParam (h : ℝ) z) :=
      (hF _ hq_norm).differentiableAt
    have hcomp : f = (F ∘ fun w : ℂ ↦ Function.Periodic.qParam (h : ℝ) w) ∘
        (UpperHalfPlane.coe : ℍ → ℂ) := by
      ext τ; exact hf_eq τ
    rw [hcomp]
    exact (hF_diff.comp (z : ℂ) hq_diff).mdifferentiableAt.comp z
      UpperHalfPlane.mdifferentiable_coe.mdifferentiableAt
  have hf_lim : Tendsto f atImInfty (𝓝 (F 0)) := by
    have ht : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam (h : ℝ) z) atImInfty (𝓝 0) :=
      UpperHalfPlane.qParam_tendsto_atImInfty (by exact_mod_cast hh)
    exact (hF0.continuousAt.tendsto.comp ht).congr fun z ↦ (hf_eq z).symm
  have hf_bdd : UpperHalfPlane.IsBoundedAtImInfty f := by
    obtain ⟨C, hC⟩ := hf_lim.norm.isBoundedUnder_le
    exact Asymptotics.isBigO_iff.mpr ⟨max C 0, by
      filter_upwards [hC] with z hz
      simpa using le_trans hz (le_max_left C 0)⟩
  have han_cusp : AnalyticAt ℂ (UpperHalfPlane.cuspFunction ((m * h : ℕ) : ℝ) f) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hmh_pos hper hf_mdiff hf_bdd
  have hcusp_ev : UpperHalfPlane.cuspFunction ((m * h : ℕ) : ℝ) f =ᶠ[𝓝 0] G := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
    have hpunc : ∀ q ∈ Metric.ball (0 : ℂ) 1, q ≠ 0 →
        UpperHalfPlane.cuspFunction ((m * h : ℕ) : ℝ) f q = G q := by
      intro q hq hq0
      have him : 0 < (Function.Periodic.invQParam ((m * h : ℕ) : ℝ) q).im :=
        Function.Periodic.im_invQParam_pos_of_norm_lt_one hmh_pos (by simpa using hq) hq0
      let z : ℍ := ⟨Function.Periodic.invQParam ((m * h : ℕ) : ℝ) q, him⟩
      have hqz : Function.Periodic.qParam ((m * h : ℕ) : ℝ) z = q :=
        Function.Periodic.qParam_right_inv hmh_pos.ne' hq0
      have hqm : Function.Periodic.qParam (h : ℝ) z = q ^ m := by
        rw [← hqz]
        simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
        congr 1
        have hh_ne : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        push_cast; field_simp
      dsimp only [G]
      rw [← hqm, ← hf_eq z, ← UpperHalfPlane.eq_cuspFunction z hmh_pos.ne' hper, hqz]
    have h0_eq : UpperHalfPlane.cuspFunction ((m * h : ℕ) : ℝ) f 0 = G 0 := by
      rw [UpperHalfPlane.cuspFunction_apply_zero hmh_pos han_cusp hper, UpperHalfPlane.valueAtInfty]
      simpa [G, zero_pow hm] using hf_lim.limUnder_eq
    filter_upwards [hball] with q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact h0_eq
    · exact hpunc q hq hq0
  have hG_taylor : taylorSeriesAtZero G = PowerSeries.expand m hm (taylorSeriesAtZero F) := by
    obtain ⟨r, hr0, hdiffF⟩ := differentiableOn_ball_of_analyticAt hF0
    let r₁ := (min r 1) / 2
    have hr₁ : 0 < r₁ := half_pos (lt_min hr0 one_pos)
    have hr₁_lt_r : r₁ < r := lt_of_lt_of_le (half_lt_self (lt_min hr0 one_pos)) (min_le_left _ _)
    have hr₁_lt_one : r₁ < 1 := lt_of_lt_of_le (half_lt_self (lt_min hr0 one_pos)) (min_le_right _ _)
    let cF : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0
    have hcF : ∀ n, (taylorSeriesAtZero F).coeff n = cF n := fun n ↦ by
      simp [taylorSeriesAtZero, cF]
    have hsum_F : ∀ w ∈ Metric.ball (0 : ℂ) r, HasSum (fun n ↦ cF n * w ^ n) (F w) := fun w hw ↦ by
      convert Complex.hasSum_taylorSeries_on_ball hdiffF hw using 2 with n
      simp only [cF, sub_zero, smul_eq_mul]; ring
    have hsum_r₁ : Summable (fun n ↦ ‖cF n‖ * r₁ ^ n) := by
      have hr₁_ball : (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg hr₁.le] using hr₁_lt_r
      refine (hsum_F (r₁ : ℂ) hr₁_ball).summable.norm.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    let g_n : ℕ → PowerSeries ℂ := fun n ↦ PowerSeries.monomial (m * n) (cF n)
    let F_n : ℕ → ℂ → ℂ := fun n q ↦ cF n * q ^ (m * n)
    have hFn_an : ∀ n, AnalyticAt ℂ (F_n n) 0 ∧ taylorSeriesAtZero (F_n n) = g_n n := fun n ↦ by
      refine ⟨analyticAt_const.mul (analyticAt_id.pow (m * n)), ?_⟩
      let fpow : ℂ → ℂ := fun q ↦ q ^ (m * n)
      have hfpow : AnalyticAt ℂ fpow 0 := analyticAt_id.pow (m * n)
      change taylorSeriesAtZero ((fun _ ↦ cF n) * fpow) = _
      rw [taylorSeriesAtZero_mul analyticAt_const hfpow,
        taylorSeriesAtZero_const, taylorSeriesAtZero_pow (f := fun w : ℂ ↦ w) analyticAt_id (m * n),
        taylorSeriesAtZero_id]
      ext k
      simp [g_n, PowerSeries.coeff_monomial]
    have hG_tsum := taylorSeriesAtZero_tsum_eq_mkOneSidedSum hr₁ hFn_an hG_an (fun M ↦ ?_)
    · rw [hG_tsum]
      ext k
      rw [coeff_mk, PowerSeries.coeff_expand]
      split_ifs with hd
      · obtain ⟨n, hn⟩ := hd
        have hn_le : n ≤ k := by nlinarith
        rw [Finset.sum_eq_single n]
        · simp [g_n, hn, hcF, Nat.mul_div_cancel_left _ hm_pos]
        · intro i _ hne
          simp only [g_n, hn, PowerSeries.coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Nat.mul_left_cancel hm_pos h.symm) hne
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le)) hnot
      · refine Finset.sum_eq_zero fun n _ ↦ ?_
        simp only [g_n, PowerSeries.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨n, h⟩ hd
    · have hshift : Summable (fun j : ℕ ↦ ‖cF (M + j)‖ * r₁ ^ j) := by
        have h1 : Summable (fun j : ℕ ↦ ‖cF (M + j)‖ * r₁ ^ (M + j)) :=
          (summable_nat_add_iff M).mpr hsum_r₁ |>.congr fun j ↦ by ring_nf
        have h2 := h1.mul_right ((r₁ ^ M)⁻¹)
        refine h2.congr fun j ↦ ?_
        rw [pow_add]; field_simp
      refine ⟨∑' j : ℕ, ‖cF (M + j)‖ * r₁ ^ j, fun q hq ↦ ?_⟩
      have hqm_norm : ‖q ^ m‖ ≤ ‖q‖ := by
        rw [norm_pow]
        exact pow_le_of_le_one (norm_nonneg _) (lt_trans hq hr₁_lt_one).le hm_pos.ne'
      have hqm_r : q ^ m ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hqm_norm (lt_trans hq hr₁_lt_r)
      have hhas := hsum_F (q ^ m) hqm_r
      have hsplit : G q - ∑ n ∈ Finset.range M, F_n n q =
          ∑' j : ℕ, cF (M + j) * (q ^ m) ^ (M + j) := by
        have hsum_split : (∑ n ∈ Finset.range M, cF n * (q ^ m) ^ n) +
            (∑' j : ℕ, cF (M + j) * (q ^ m) ^ (M + j)) = F (q ^ m) := by
          have h1 := (Summable.sum_add_tsum_nat_add M hhas.summable).trans hhas.tsum_eq
          refine Eq.trans (congrArg _ (tsum_congr fun j ↦ by rw [add_comm M j])) h1
        change G q - _ = _
        dsimp only [G]
        rw [sub_eq_iff_eq_add', ← hsum_split]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [F_n, pow_mul]
      rw [hsplit]
      have hqm_r1 : ‖q ^ m‖ ≤ r₁ := le_trans hqm_norm hq.le
      have hqm_pow : ‖(q ^ m) ^ M‖ ≤ ‖q‖ ^ M := by
        calc ‖(q ^ m) ^ M‖ = (‖q‖ ^ m) ^ M := by simp [norm_pow]
          _ = ‖q‖ ^ (m * M) := by rw [← pow_mul]
          _ ≤ ‖q‖ ^ M := pow_le_pow_of_le_one (norm_nonneg _) (lt_trans hq hr₁_lt_one).le
              (Nat.le_mul_of_pos_left M hm_pos)
      have hfact : (fun j : ℕ ↦ cF (M + j) * (q ^ m) ^ (M + j)) =
          fun j : ℕ ↦ (q ^ m) ^ M * (cF (M + j) * (q ^ m) ^ j) := by
        ext j; rw [pow_add]; ring
      rw [hfact, tsum_mul_left, norm_mul, mul_comm (∑' j, ‖cF (M + j)‖ * r₁ ^ j) (‖q‖ ^ M)]
      refine mul_le_mul hqm_pow ?_ (norm_nonneg _) (pow_nonneg (norm_nonneg _) M)
      have hs_tail : Summable (fun j : ℕ ↦ ‖cF (M + j) * (q ^ m) ^ j‖) := by
        refine hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqm_r1 j) (norm_nonneg _)
      refine (norm_tsum_le_tsum_norm hs_tail).trans (hs_tail.tsum_le_tsum (fun j ↦ ?_) hshift)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqm_r1 j) (norm_nonneg _)
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_cusp]
  congr 1
  have hcusp_q : UpperHalfPlane.qExpansion ((m * h : ℕ) : ℝ) f = taylorSeriesAtZero G := by
    ext k
    rw [UpperHalfPlane.qExpansion_coeff, taylorSeriesAtZero, coeff_mk, hcusp_ev.iteratedDeriv_eq]
  rw [hcusp_q, hG_taylor]

end Lib.HilbertModularForms.Geometry.Classical.X1
