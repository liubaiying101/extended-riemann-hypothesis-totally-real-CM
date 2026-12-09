module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Lemma

/-!
# Complex Analytic Taylor Expansions for Tate Series

Establishes `taylorSeriesAtZero` on `ℂ` (`taylorSeriesAtZero_mul`, `taylorSeriesAtZero_invOneSub`,
`iteratedDeriv_eq_zero_of_analyticAt_of_isBigO_pow`, `taylorSeriesAtZero_tsum_eq_mkOneSidedSum`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric PowerSeries
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Formal Taylor series at `0` of a function `ℂ → ℂ`. -/
def taylorSeriesAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

lemma iteratedDeriv_succ_const (c : ℂ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun _ : ℂ ↦ c) = 0 := by
  induction n with
  | zero => ext x; simp
  | succ n ih => ext x; rw [iteratedDeriv_succ, ih]; simp

lemma taylorSeriesAtZero_const (c : ℂ) : taylorSeriesAtZero (fun _ ↦ c) = PowerSeries.C c := by
  ext k
  rw [taylorSeriesAtZero, coeff_mk, PowerSeries.coeff_C]
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), iteratedDeriv_succ_const]
    simp

lemma taylorSeriesAtZero_id : taylorSeriesAtZero (fun w : ℂ ↦ w) = PowerSeries.X := by
  ext k
  rw [taylorSeriesAtZero, coeff_mk, PowerSeries.coeff_X]
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, iteratedDeriv_succ',
      show deriv (fun w : ℂ ↦ w) = fun _ ↦ (1 : ℂ) by ext w; simp,
      iteratedDeriv_succ_const]
    simp

lemma taylorSeriesAtZero_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeriesAtZero f = taylorSeriesAtZero g := by
  ext k
  simp only [taylorSeriesAtZero, coeff_mk, h.iteratedDeriv_eq]

lemma taylorSeriesAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f + g) = taylorSeriesAtZero f + taylorSeriesAtZero g := by
  ext k
  simp only [taylorSeriesAtZero, coeff_mk, map_add]
  have h1 := hf.contDiffAt (n := k)
  have h2 := hg.contDiffAt (n := k)
  change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (f + g) 0 = _
  rw [iteratedDeriv_add (ContDiffAt.of_le h1 le_rfl) (ContDiffAt.of_le h2 le_rfl)]
  ring

lemma taylorSeriesAtZero_neg (f : ℂ → ℂ) :
    taylorSeriesAtZero (-f) = -taylorSeriesAtZero f := by
  ext k
  simp only [taylorSeriesAtZero, coeff_mk, map_neg]
  rw [iteratedDeriv_neg]
  ring

lemma taylorSeriesAtZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f - g) = taylorSeriesAtZero f - taylorSeriesAtZero g := by
  rw [sub_eq_add_neg, taylorSeriesAtZero_add hf hg.neg, taylorSeriesAtZero_neg, ← sub_eq_add_neg]

lemma taylorSeriesAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f * g) = taylorSeriesAtZero f * taylorSeriesAtZero g := by
  ext k
  simp only [taylorSeriesAtZero, coeff_mk, PowerSeries.coeff_mul]
  have h1 := hf.contDiffAt (n := k)
  have h2 := hg.contDiffAt (n := k)
  change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (f * g) 0 = _
  rw [iteratedDeriv_mul (ContDiffAt.of_le h1 le_rfl) (ContDiffAt.of_le h2 le_rfl),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hi_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki_ne : ((k - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  dsimp only
  field_simp
  rw [← hch]; ring

lemma taylorSeriesAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSeriesAtZero (fun w ↦ f w ^ n) = taylorSeriesAtZero f ^ n := by
  induction n with
  | zero => simpa using taylorSeriesAtZero_const 1
  | succ n ih =>
    have hpow : AnalyticAt ℂ (fun w ↦ f w ^ n) 0 := hf.pow n
    have hmul : (fun w ↦ f w ^ (n + 1)) = f * (fun w ↦ f w ^ n) := by
      ext w; simp [pow_succ']
    rw [hmul, taylorSeriesAtZero_mul hf hpow, ih, pow_succ']

lemma taylorSeriesAtZero_invOneSub (c : ℂ) (d : ℕ)
    (h0 : (1 - (PowerSeries.X : PowerSeries ℂ) ^ d * PowerSeries.C c).constantCoeff ≠ 0) :
    let hu : IsUnit (1 - (PowerSeries.X : PowerSeries ℂ) ^ d * PowerSeries.C c) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr h0.isUnit
    taylorSeriesAtZero (fun w : ℂ ↦ (1 - w ^ d * c)⁻¹) = (↑hu.unit⁻¹ : PowerSeries ℂ) := by
  intro hu
  have h0' : (1 - (0 : ℂ) ^ d * c) ≠ 0 := by
    rcases d with _ | d
    · simpa [PowerSeries.constantCoeff_X] using h0
    · simp
  let f : ℂ → ℂ := fun w ↦ 1 - w ^ d * c
  have hf_an : AnalyticAt ℂ f 0 :=
    analyticAt_const.sub ((analyticAt_id.pow d).mul analyticAt_const)
  have hg_an : AnalyticAt ℂ (fun w ↦ (f w)⁻¹) 0 := hf_an.inv h0'
  have hmul_ev : f * (fun w ↦ (f w)⁻¹) =ᶠ[𝓝 0] fun _ ↦ 1 := by
    filter_upwards [hf_an.continuousAt.eventually_ne h0'] with w hw
    exact mul_inv_cancel₀ hw
  have hprod : taylorSeriesAtZero f * taylorSeriesAtZero (fun w ↦ (f w)⁻¹) = 1 := by
    rw [← taylorSeriesAtZero_mul hf_an hg_an, taylorSeriesAtZero_congr hmul_ev,
      taylorSeriesAtZero_const]
    rfl
  have hf_eq : taylorSeriesAtZero f = 1 - PowerSeries.X ^ d * PowerSeries.C c := by
    let g₁ : ℂ → ℂ := fun _ ↦ 1
    let g₂ : ℂ → ℂ := fun w ↦ w ^ d * c
    have hg₁ : AnalyticAt ℂ g₁ 0 := analyticAt_const
    have hg₂ : AnalyticAt ℂ g₂ 0 := (analyticAt_id.pow d).mul analyticAt_const
    change taylorSeriesAtZero (g₁ - g₂) = _
    rw [taylorSeriesAtZero_sub hg₁ hg₂]
    have ht1 : taylorSeriesAtZero g₁ = 1 := by simpa [g₁] using taylorSeriesAtZero_const 1
    have ht2 : taylorSeriesAtZero g₂ = PowerSeries.X ^ d * PowerSeries.C c := by
      let fpow : ℂ → ℂ := fun w ↦ w ^ d
      have hfpow : AnalyticAt ℂ fpow 0 := analyticAt_id.pow d
      change taylorSeriesAtZero (fpow * (fun _ ↦ c)) = _
      rw [taylorSeriesAtZero_mul hfpow analyticAt_const,
        taylorSeriesAtZero_pow (f := fun w : ℂ ↦ w) analyticAt_id d,
        taylorSeriesAtZero_id, taylorSeriesAtZero_const]
    rw [ht1, ht2]
  rw [hf_eq] at hprod
  exact (hu.unit.inv_eq_of_mul_eq_one_right hprod).symm

lemma differentiableOn_ball_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ R : ℝ, 0 < R ∧ DifferentiableOn ℂ f (Metric.ball 0 R) := by
  obtain ⟨p, r, hp⟩ := hf
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · refine ⟨1, one_pos, hp.differentiableOn.mono (fun w _ ↦ by simp)⟩
  · refine ⟨r.toReal / 2, half_pos (ENNReal.toReal_pos hp.r_pos.ne' hr_top),
      hp.differentiableOn.mono (fun w hw ↦ ?_)⟩
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_toReal hr_top,
      ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hp.r_pos.ne' hr_top)]
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact lt_trans hw (half_lt_self (ENNReal.toReal_pos hp.r_pos.ne' hr_top))

lemma iteratedDeriv_eq_zero_of_analyticAt_of_isBigO_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {M : ℕ} {C r : ℝ} (hr : 0 < r) (hb : ∀ w : ℂ, ‖w‖ < r → ‖f w‖ ≤ C * ‖w‖ ^ M) :
    ∀ k < M, iteratedDeriv k f 0 = 0 := by
  obtain ⟨R, hR0, hdiff⟩ := differentiableOn_ball_of_analyticAt hf
  intro k hkM
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    have hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ c n * w ^ n) (f w) := fun w hw ↦ by
      convert Complex.hasSum_taylorSeries_on_ball hdiff hw using 2 with n
      simp only [c, sub_zero, smul_eq_mul]; ring
    have hsum_half : Summable (fun n ↦ ‖c n‖ * (R / 2) ^ n) := by
      have hhalf : ((R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hR0).le]
        linarith
      refine (hsum ((R / 2 : ℝ) : ℂ) hhalf).summable.norm.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (half_pos hR0).le]
    have hshift : Summable (fun m : ℕ ↦ ‖c (k + 1 + m)‖ * (R / 2) ^ m) := by
      have h1 : Summable (fun m : ℕ ↦ ‖c (k + 1 + m)‖ * (R / 2) ^ (k + 1 + m)) :=
        (summable_nat_add_iff (k + 1)).mpr hsum_half |>.congr fun m ↦ by ring_nf
      have hpow : ((R / 2) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (half_pos hR0).ne'
      have h2 := h1.mul_right (((R / 2) ^ (k + 1))⁻¹)
      refine h2.congr fun m ↦ ?_
      rw [pow_add]; field_simp
    let B : ℝ := ∑' m : ℕ, ‖c (k + 1 + m)‖ * (R / 2) ^ m
    have hlim_zero : Tendsto (fun t : ℝ ↦ (f t) / (t : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(f t) / (t : ℂ) ^ k‖ ≤ max C 0 * t ^ (M - k) := by
        filter_upwards [Ioo_mem_nhdsGT hr] with t ⟨ht0, htr⟩
        have ht_norm : ‖(t : ℂ)‖ < r := by simpa [Real.norm_of_nonneg ht0.le] using htr
        have hfb := hb t ht_norm
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        rw [div_le_iff₀ (pow_pos ht0 k)]
        calc ‖f t‖ ≤ C * t ^ M := by simpa [Real.norm_of_nonneg ht0.le] using hfb
          _ ≤ max C 0 * t ^ M := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _)
          _ = max C 0 * t ^ (M - k) * t ^ k := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkM.le]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_
      have hMk : M - k ≠ 0 := by omega
      have hpow : Tendsto (fun t : ℝ ↦ max C 0 * t ^ (M - k)) (𝓝[>] 0)
          (𝓝 (max C 0 * 0 ^ (M - k))) :=
        ((continuous_const.mul (continuous_pow (M - k))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa [zero_pow hMk] using hpow
    have hlim_tail : Tendsto (fun t : ℝ ↦ (f t) / (t : ℂ) ^ k) (𝓝[>] 0) (𝓝 (c k)) := by
      have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(f t) / (t : ℂ) ^ k - c k‖ ≤ B * t := by
        filter_upwards [Ioo_mem_nhdsGT (half_pos hR0)] with t ⟨ht0, htR⟩
        have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          linarith
        have ht_tsum := (hsum t htb).tsum_eq
        have hsplit : (∑' n, c n * (t : ℂ) ^ n) =
            (∑ n ∈ Finset.range (k + 1), c n * (t : ℂ) ^ n) +
              ∑' m, c (k + 1 + m) * (t : ℂ) ^ (k + 1 + m) := by
          rw [← Summable.sum_add_tsum_nat_add (k + 1) (hsum t htb).summable]
          exact congrArg (_ + ·) (tsum_congr fun m ↦ by rw [add_comm m (k + 1)])
        have hpref : ∑ n ∈ Finset.range (k + 1), c n * (t : ℂ) ^ n = c k * (t : ℂ) ^ k := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn ↦ by
            simp [c, ih n (Finset.mem_range.mp hn) (lt_trans (Finset.mem_range.mp hn) hkM)]),
            zero_add]
        have htf : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht0.ne')
        have hsub_eq : f t / (t : ℂ) ^ k - c k =
            (t : ℂ) * ∑' m, c (k + 1 + m) * (t : ℂ) ^ m := by
          rw [← ht_tsum, hsplit, hpref, add_div, mul_div_cancel_right₀ _ htf, add_sub_cancel_left]
          have hfact : ∀ m : ℕ, c (k + 1 + m) * (t : ℂ) ^ (k + 1 + m) =
              ((t : ℂ) ^ k * (t : ℂ)) * (c (k + 1 + m) * (t : ℂ) ^ m) := fun m ↦ by
            rw [pow_add, pow_add, pow_one]; ring
          simp_rw [hfact, tsum_mul_left]
          rw [mul_assoc, mul_div_cancel_left₀ _ htf]
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_comm B t]
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        have hs_t : Summable (fun m : ℕ ↦ ‖c (k + 1 + m) * (t : ℂ) ^ m‖) := by
          refine hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htR.le m) (norm_nonneg _)
        refine (norm_tsum_le_tsum_norm hs_t).trans (hs_t.tsum_le_tsum (fun m ↦ ?_) hshift)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htR.le m) (norm_nonneg _)
      have h0 : Tendsto (fun t : ℝ ↦ B * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ B * t) 0 := (continuous_const.mul continuous_id).continuousAt
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) heq h0
    have hck : c k = 0 := tendsto_nhds_unique hlim_tail hlim_zero
    dsimp only [c] at hck
    exact (mul_eq_zero.mp hck).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

lemma taylorSeriesAtZero_tsum_eq_mkOneSidedSum {g : ℕ → PowerSeries ℂ}
    {F_n : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hFn_an : ∀ n, AnalyticAt ℂ (F_n n) 0 ∧ taylorSeriesAtZero (F_n n) = g n)
    (hF_an : AnalyticAt ℂ F 0)
    (hbound : ∀ M : ℕ, ∃ C : ℝ, ∀ w : ℂ, ‖w‖ < r →
      ‖F w - ∑ n ∈ Finset.range M, F_n n w‖ ≤ C * ‖w‖ ^ M) :
    taylorSeriesAtZero F =
      PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1), (g n).coeff k := by
  ext k
  rw [coeff_mk]
  obtain ⟨C, hC⟩ := hbound (k + 1)
  let Sfn : ℂ → ℂ := fun w ↦ ∑ n ∈ Finset.range (k + 1), F_n n w
  have hS_an : AnalyticAt ℂ Sfn 0 := Finset.analyticAt_fun_sum _ fun n _ ↦ (hFn_an n).1
  have hdiff_an : AnalyticAt ℂ (F - Sfn) 0 := hF_an.sub hS_an
  have hzero := iteratedDeriv_eq_zero_of_analyticAt_of_isBigO_pow hdiff_an hr
    (fun w hw ↦ by simpa [Sfn] using hC w hw) k (Nat.lt_succ_self k)
  have hS_t : taylorSeriesAtZero Sfn = ∑ n ∈ Finset.range (k + 1), taylorSeriesAtZero (F_n n) := by
    change taylorSeriesAtZero (fun w ↦ ∑ n ∈ Finset.range (k + 1), F_n n w) = _
    induction (Finset.range (k + 1)) using Finset.induction_on with
    | empty => simpa using taylorSeriesAtZero_const 0
    | @insert a s ha ih =>
      have hsum_fn : (fun w ↦ ∑ n ∈ insert a s, F_n n w) =
          F_n a + (fun w ↦ ∑ n ∈ s, F_n n w) := by
        ext w; simp [Finset.sum_insert ha]
      rw [hsum_fn, Finset.sum_insert ha,
        taylorSeriesAtZero_add (hFn_an a).1 (Finset.analyticAt_fun_sum _ fun n _ ↦ (hFn_an n).1),
        ih]
  have hsub_t : taylorSeriesAtZero (F - Sfn) =
      taylorSeriesAtZero F - ∑ n ∈ Finset.range (k + 1), taylorSeriesAtZero (F_n n) := by
    rw [taylorSeriesAtZero_sub hF_an hS_an, hS_t]
  have hc0 : (taylorSeriesAtZero (F - Sfn)).coeff k = 0 := by
    simp [taylorSeriesAtZero, coeff_mk, hzero]
  rw [hsub_t, map_sub, sub_eq_zero, map_sum] at hc0
  rw [hc0]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [(hFn_an n).2]

end Lib.HilbertModularForms.Geometry.Classical.X1
