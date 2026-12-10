module

public import Lib.HilbertModularForms.Eisenstein.Analytic.XiIntegralEval
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Lemma

/-!
# Holomorphy of the parametric integrals `xiPlusCont` and `xiMinusCont`

Proves complex differentiability of `xiPlusCont` (`y > 0, t > 0`) and `xiMinusCont`
(`y > 0, t < 0`) on `{s : ℂ | -1/2 < s.re}` via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Lib.HilbertModularForms

private lemma inv_Gamma_eq (s : ℂ) : (Complex.Gamma s)⁻¹ = s / Complex.Gamma (s + 1) := by
  by_cases hs : s = 0
  · simp [hs, Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one s hs, div_mul_eq_div_div, div_self hs, one_div]

private lemma differentiableOn_inv_Gamma_add (a : ℂ) (ha : (1 / 2 : ℝ) ≤ a.re) :
    DifferentiableOn ℂ (fun s ↦ (Complex.Gamma (a + s))⁻¹) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s hs
  have hs' : -(1 / 2 : ℝ) < s.re := hs
  have hre : 0 < (a + s).re := by simp only [add_re]; linarith
  have hne : ∀ m : ℕ, a + s ≠ -(m : ℂ) := fun m hm ↦ by
    have := congr_arg Complex.re hm
    simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : DifferentiableAt ℂ (fun z ↦ (Complex.Gamma z)⁻¹) (a + s) :=
    (Complex.differentiableAt_Gamma (a + s) hne).inv (Complex.Gamma_ne_zero_of_re_pos hre)
  exact (hd.comp s ((differentiableAt_id).const_add a)).differentiableWithinAt

private lemma integrableOn_kummer_integrand {lam : ℝ} (hlam : 0 < lam) {p q : ℂ}
    (hp : -(1 : ℝ) < p.re) :
    IntegrableOn
      (fun v : ℝ ↦ (v : ℂ) ^ p * ((lam + v : ℝ) : ℂ) ^ q * Complex.exp (-(v : ℂ))) (Ioi 0) := by
  set r : ℝ := max q.re 0
  set C₁ : ℝ := max (lam ^ q.re) ((lam + 1) ^ q.re)
  set C₂ : ℝ := (lam + 1) ^ r
  have hp1 : 0 < p.re + 1 := by linarith
  have hpr : 0 < p.re + 1 + r := by dsimp [r]; linarith [le_max_right q.re 0]
  refine (((Real.GammaIntegral_convergent hp1).const_mul C₁).add
    ((Real.GammaIntegral_convergent hpr).const_mul C₂)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := mem_Ioi.mp hv
  have hlv : 0 < lam + v := by linarith
  have hbd : (lam + v) ^ q.re ≤ C₁ + C₂ * v ^ r := by
    rcases le_or_gt v 1 with hv1 | hv1
    · have hC₂ : 0 ≤ C₂ * v ^ r := mul_nonneg (by positivity) (Real.rpow_nonneg hv'.le r)
      rcases le_or_gt q.re 0 with hq | hq
      · exact ((Real.rpow_le_rpow_of_nonpos hlam (by linarith) hq).trans
          (le_max_left (lam ^ q.re) ((lam + 1) ^ q.re))).trans (le_add_of_nonneg_right hC₂)
      · exact ((Real.rpow_le_rpow hlv.le (by linarith) hq.le).trans
          (le_max_right (lam ^ q.re) ((lam + 1) ^ q.re))).trans (le_add_of_nonneg_right hC₂)
    · have h1 : (lam + v) ^ q.re ≤ (lam + v) ^ r :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      have h2 : (lam + v) ^ r ≤ ((lam + 1) * v) ^ r :=
        Real.rpow_le_rpow hlv.le (by nlinarith) (le_max_right _ _)
      rw [Real.mul_rpow (by linarith) hv'.le] at h2
      have hC₁ : 0 ≤ C₁ := (Real.rpow_nonneg hlam.le q.re).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_add_of_nonneg_left hC₁)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv',
    Complex.norm_cpow_eq_rpow_re_of_pos hlv, Complex.norm_exp]
  simp only [neg_re, ofReal_re]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hv'.le _)) (Real.exp_pos _).le).trans_eq ?_
  dsimp only [Pi.add_apply]
  rw [show p.re + 1 - 1 = p.re by ring, show p.re + 1 + r - 1 = p.re + r by ring,
    Real.rpow_add hv']
  ring

private lemma differentiableOn_kummer_integral {lam : ℝ} (hlam : 0 < lam) {a b : ℂ}
    (ha : 0 ≤ a.re) :
    DifferentiableOn ℂ
      (fun s ↦ ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s + a) * ((lam + v : ℝ) : ℂ) ^ (s + b) * Complex.exp (-(v : ℂ)))
      {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀' : -(1 / 2 : ℝ) < s₀.re := hs₀
  set δ : ℝ := (s₀.re + 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set σ₁ : ℝ := s₀.re - δ
  set σ₂ : ℝ := s₀.re + δ
  have hσ₁ : -(1 / 2 : ℝ) < σ₁ := by dsimp [σ₁, δ]; linarith
  set p₁ : ℝ := σ₁ + a.re
  set p₂ : ℝ := σ₂ + a.re
  set R₁ : ℝ := min (σ₁ + b.re) 0
  set R₂ : ℝ := max (σ₂ + b.re) 0
  set A₀ : ℝ := lam ^ R₁
  set A₁ : ℝ := (lam + 1) ^ R₂
  set K : ℝ := (A₀ + A₁) * (4 + |Real.log lam| + lam + 2)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s v ↦
    (v : ℂ) ^ (s + a) * ((lam + v : ℝ) : ℂ) ^ (s + b) * Complex.exp (-(v : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s v ↦
    F s v * (Complex.log (v : ℂ) + Complex.log ((lam + v : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun v ↦
    K * (Real.exp (-v) * v ^ ((p₁ + 3 / 4) - 1)) +
      K * (Real.exp (-v) * v ^ ((p₂ + R₂ + 2) - 1))
  have hK : 0 ≤ K := by positivity
  have h_bound : ∀ᵐ v ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
    have hv' : 0 < v := mem_Ioi.mp hv
    have hlv : 0 < lam + v := by linarith
    have hsre : σ₁ < s.re ∧ s.re < σ₂ := by
      have habs : |s.re - s₀.re| < δ :=
        lt_of_le_of_lt (by simpa [sub_re, dist_eq_norm] using Complex.abs_re_le_norm (s - s₀))
          (Metric.mem_ball.mp hs)
      rcases abs_lt.mp habs with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hlogv : |Real.log v| ≤ 4 * v ^ (-(1 / 4 : ℝ)) + v := by
      rcases le_or_gt v 1 with hv1 | hv1
      · have hle : Real.log v ≤ 0 := Real.log_nonpos hv'.le hv1
        rw [abs_of_nonpos hle]
        have h1 : -Real.log v = 4 * Real.log (v ^ (-(1 / 4 : ℝ))) := by
          rw [Real.log_rpow hv']; ring
        have h2 : Real.log (v ^ (-(1 / 4 : ℝ))) ≤ v ^ (-(1 / 4 : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv' _)
        linarith
      · have hle : 0 ≤ Real.log v := Real.log_nonneg hv1.le
        rw [abs_of_nonneg hle]
        have h2 : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv'
        have h3 : 0 ≤ 4 * v ^ (-(1 / 4 : ℝ)) := by positivity
        linarith
    have hloglv : |Real.log (lam + v)| ≤ |Real.log lam| + lam + v := by
      rcases le_or_gt (lam + v) 1 with hlv1 | hlv1
      · rw [abs_of_nonpos (Real.log_nonpos hlv.le hlv1)]
        have h1 : Real.log lam ≤ Real.log (lam + v) := Real.log_le_log hlam (by linarith)
        have h2 : -Real.log lam ≤ |Real.log lam| := neg_le_abs _
        linarith
      · rw [abs_of_nonneg (Real.log_nonneg hlv1.le)]
        have h2 : Real.log (lam + v) ≤ lam + v - 1 := Real.log_le_sub_one_of_pos hlv
        have h3 : 0 ≤ |Real.log lam| := abs_nonneg _
        linarith
    have hlog_norm : ‖Complex.log (v : ℂ) + Complex.log ((lam + v : ℝ) : ℂ)‖ ≤
        |Real.log v| + |Real.log (lam + v)| := by
      rw [← Complex.ofReal_log hv'.le, ← Complex.ofReal_log hlv.le]
      exact (norm_add_le _ _).trans (by simp only [Complex.norm_real, Real.norm_eq_abs, le_refl])
    have hnormF' : ‖F' s v‖ ≤ v ^ (s.re + a.re) * (lam + v) ^ (s.re + b.re) * Real.exp (-v) *
        (|Real.log v| + |Real.log (lam + v)|) := by
      dsimp only [F', F]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv',
        Complex.norm_cpow_eq_rpow_re_of_pos hlv, Complex.norm_exp]
      simp only [add_re, neg_re, ofReal_re]
      exact mul_le_mul_of_nonneg_left hlog_norm (by positivity)
    rcases le_or_gt v 1 with hv1 | hv1
    · have hvp : v ^ (s.re + a.re) ≤ v ^ p₁ :=
        Real.rpow_le_rpow_of_exponent_ge hv' hv1 (by simp [p₁]; linarith [hsre.1])
      have hlv_bd : (lam + v) ^ (s.re + b.re) ≤ A₀ + A₁ := by
        rcases le_or_gt (lam + v) 1 with hlv1 | hlv1
        · have h1 : (lam + v) ^ (s.re + b.re) ≤ (lam + v) ^ R₁ :=
            Real.rpow_le_rpow_of_exponent_ge hlv hlv1
              (min_le_left _ _ |>.trans (by linarith [hsre.1]))
          have h2 : (lam + v) ^ R₁ ≤ lam ^ R₁ :=
            Real.rpow_le_rpow_of_nonpos hlam (by linarith) (min_le_right _ _)
          have hA₁ : 0 ≤ A₁ := by positivity
          linarith [h1.trans h2]
        · have h1 : (lam + v) ^ (s.re + b.re) ≤ (lam + v) ^ R₂ :=
            Real.rpow_le_rpow_of_exponent_le hlv1.le
              ((by linarith [hsre.2] : s.re + b.re ≤ σ₂ + b.re).trans (le_max_left _ _))
          have h2 : (lam + v) ^ R₂ ≤ (lam + 1) ^ R₂ :=
            Real.rpow_le_rpow hlv.le (by linarith) (le_max_right _ _)
          have hA₀ : 0 ≤ A₀ := by positivity
          linarith [h1.trans h2]
      have hq : (1 : ℝ) ≤ v ^ (-(1 / 4 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv' hv1 (by norm_num)
      have hlog_bd : |Real.log v| + |Real.log (lam + v)| ≤
          (4 + |Real.log lam| + lam + 2) * v ^ (-(1 / 4 : ℝ)) := by
        have hv_q : v ≤ v ^ (-(1 / 4 : ℝ)) := hv1.trans hq
        calc |Real.log v| + |Real.log (lam + v)|
            ≤ 4 * v ^ (-(1 / 4 : ℝ)) + (|Real.log lam| + lam) + 2 * v := by linarith
          _ ≤ 4 * v ^ (-(1 / 4 : ℝ)) + (|Real.log lam| + lam) * v ^ (-(1 / 4 : ℝ)) +
              2 * v ^ (-(1 / 4 : ℝ)) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hq
          _ = (4 + |Real.log lam| + lam + 2) * v ^ (-(1 / 4 : ℝ)) := by ring
      have hprod : v ^ (s.re + a.re) * (lam + v) ^ (s.re + b.re) * Real.exp (-v) *
          (|Real.log v| + |Real.log (lam + v)|) ≤
          K * (Real.exp (-v) * v ^ ((p₁ + 3 / 4) - 1)) := by
        calc v ^ (s.re + a.re) * (lam + v) ^ (s.re + b.re) * Real.exp (-v) *
              (|Real.log v| + |Real.log (lam + v)|)
            ≤ v ^ p₁ * (A₀ + A₁) * Real.exp (-v) *
              ((4 + |Real.log lam| + lam + 2) * v ^ (-(1 / 4 : ℝ))) := by
              gcongr
          _ = K * (Real.exp (-v) * (v ^ p₁ * v ^ (-(1 / 4 : ℝ)))) := by dsimp [K]; ring
          _ = K * (Real.exp (-v) * v ^ ((p₁ + 3 / 4) - 1)) := by
              rw [← Real.rpow_add hv', show p₁ + -(1 / 4 : ℝ) = (p₁ + 3 / 4) - 1 by ring]
      have h2nd : 0 ≤ K * (Real.exp (-v) * v ^ ((p₂ + R₂ + 2) - 1)) := by positivity
      exact (hnormF'.trans hprod).trans (by dsimp [bound]; linarith)
    · have hvp : v ^ (s.re + a.re) ≤ v ^ p₂ :=
        Real.rpow_le_rpow_of_exponent_le hv1.le (by simp [p₂]; linarith [hsre.2])
      have hlv1 : 1 < lam + v := by linarith
      have hlv_bd : (lam + v) ^ (s.re + b.re) ≤ (A₀ + A₁) * v ^ R₂ := by
        have h1 : (lam + v) ^ (s.re + b.re) ≤ (lam + v) ^ R₂ :=
          Real.rpow_le_rpow_of_exponent_le hlv1.le
            ((by linarith [hsre.2] : s.re + b.re ≤ σ₂ + b.re).trans (le_max_left _ _))
        have h2 : (lam + v) ^ R₂ ≤ ((lam + 1) * v) ^ R₂ :=
          Real.rpow_le_rpow hlv.le (by nlinarith) (le_max_right _ _)
        rw [Real.mul_rpow (by linarith) hv'.le] at h2
        have hA₀ : 0 ≤ A₀ * v ^ R₂ := by positivity
        linarith [h1.trans h2]
      have hq : v ^ (-(1 / 4 : ℝ)) ≤ v :=
        (Real.rpow_le_one_of_one_le_of_nonpos hv1.le (by norm_num)).trans hv1.le
      have hlog_bd : |Real.log v| + |Real.log (lam + v)| ≤
          (4 + |Real.log lam| + lam + 2) * v := by
        calc |Real.log v| + |Real.log (lam + v)|
            ≤ 4 * v ^ (-(1 / 4 : ℝ)) + (|Real.log lam| + lam) + 2 * v := by linarith
          _ ≤ 4 * v + (|Real.log lam| + lam) * v + 2 * v := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hv1.le
          _ = (4 + |Real.log lam| + lam + 2) * v := by ring
      have hprod : v ^ (s.re + a.re) * (lam + v) ^ (s.re + b.re) * Real.exp (-v) *
          (|Real.log v| + |Real.log (lam + v)|) ≤
          K * (Real.exp (-v) * v ^ ((p₂ + R₂ + 2) - 1)) := by
        calc v ^ (s.re + a.re) * (lam + v) ^ (s.re + b.re) * Real.exp (-v) *
              (|Real.log v| + |Real.log (lam + v)|)
            ≤ v ^ p₂ * ((A₀ + A₁) * v ^ R₂) * Real.exp (-v) *
              ((4 + |Real.log lam| + lam + 2) * v) := by
              gcongr
          _ = K * (Real.exp (-v) * (v ^ p₂ * v ^ R₂ * v)) := by dsimp [K]; ring
          _ = K * (Real.exp (-v) * v ^ ((p₂ + R₂ + 2) - 1)) := by
              rw [← Real.rpow_add hv', ← Real.rpow_add_one hv'.ne',
                show p₂ + R₂ + 1 = (p₂ + R₂ + 2) - 1 by ring]
      have h1st : 0 ≤ K * (Real.exp (-v) * v ^ ((p₁ + 3 / 4) - 1)) := by positivity
      exact (hnormF'.trans hprod).trans (by dsimp [bound]; linarith)
  have h_bound_int : Integrable bound μ :=
    ((Real.GammaIntegral_convergent (s := p₁ + 3 / 4) (by dsimp [p₁]; linarith)).const_mul K).add
      ((Real.GammaIntegral_convergent (s := p₂ + R₂ + 2)
        (by dsimp [p₂, R₂, σ₂]; linarith [le_max_right (σ₂ + b.re) 0])).const_mul K)
  have h_diff : ∀ᵐ v ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · v) (F' s v) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s _
    have hv' : 0 < v := mem_Ioi.mp hv
    have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv'.ne'
    have hlv0 : ((lam + v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have d1 : HasDerivAt (fun z : ℂ ↦ (v : ℂ) ^ (z + a))
        ((v : ℂ) ^ (s + a) * Complex.log (v : ℂ)) s := by
      simpa using ((hasDerivAt_id s).add_const a).const_cpow (Or.inl hv0)
    have d2 : HasDerivAt (fun z : ℂ ↦ ((lam + v : ℝ) : ℂ) ^ (z + b))
        (((lam + v : ℝ) : ℂ) ^ (s + b) * Complex.log ((lam + v : ℝ) : ℂ)) s := by
      simpa using ((hasDerivAt_id s).add_const b).const_cpow (Or.inl hlv0)
    convert (d1.mul d2).mul_const (Complex.exp (-(v : ℂ))) using 1
    simp only [F', F]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_kummer_integrand hlam (p := s₀ + a) (q := s₀ + b) (by simp; linarith))
    (Measurable.aestronglyMeasurable (by fun_prop))
    h_bound h_bound_int h_diff).2.differentiableAt.differentiableWithinAt

theorem differentiableOn_xiPlusCont {k : ℤ} (hk : 1 ≤ k) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    DifferentiableOn ℂ (fun s ↦ xiPlusCont k s y t) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  set U : Set ℂ := {s : ℂ | -(1 / 2 : ℝ) < s.re}
  set lam : ℝ := 4 * Real.pi * t * y
  have hlam : 0 < lam := by positivity
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have h4piy : ((4 * Real.pi * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hk_half : (1 / 2 : ℝ) ≤ ((k : ℂ)).re := by
    simp; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have h_int_eq : ∀ s ∈ U,
      (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ s *
        (((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) -
          ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) * Complex.exp (-(v : ℂ))) =
      ((k : ℂ) + s - 1) * (∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s + 0) * ((lam + v : ℝ) : ℂ) ^ (s + ((k : ℂ) - 2)) * Complex.exp (-(v : ℂ))) -
      (∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s + 0) * ((lam + v : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1)) * Complex.exp (-(v : ℂ))) := by
    intro s hs
    have hs' : -(1 / 2 : ℝ) < s.re := hs
    have hsre : -(1 : ℝ) < s.re := by linarith
    have hi1 : IntegrableOn (fun v : ℝ ↦
        ((k : ℂ) + s - 1) * ((v : ℂ) ^ (s + 0) * ((lam + v : ℝ) : ℂ) ^ (s + ((k : ℂ) - 2)) *
          Complex.exp (-(v : ℂ)))) (Ioi 0) :=
      (integrableOn_kummer_integrand hlam (by simpa using hsre)).const_mul _
    have hi2 : IntegrableOn (fun v : ℝ ↦
        (v : ℂ) ^ (s + 0) * ((lam + v : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1)) *
          Complex.exp (-(v : ℂ))) (Ioi 0) :=
      integrableOn_kummer_integrand hlam (by simpa using hsre)
    rw [show (fun v : ℝ ↦ (v : ℂ) ^ s *
        (((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) -
          ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) * Complex.exp (-(v : ℂ))) =
        (fun v : ℝ ↦ ((k : ℂ) + s - 1) * ((v : ℂ) ^ (s + 0) *
            ((lam + v : ℝ) : ℂ) ^ (s + ((k : ℂ) - 2)) * Complex.exp (-(v : ℂ))) -
          (v : ℂ) ^ (s + 0) * ((lam + v : ℝ) : ℂ) ^ (s + ((k : ℂ) - 1)) *
            Complex.exp (-(v : ℂ))) by
      ext v; simp only [add_zero, show s + ((k : ℂ) - 2) = (k : ℂ) + s - 2 by ring,
        show s + ((k : ℂ) - 1) = (k : ℂ) + s - 1 by ring]; ring,
      integral_sub hi1 hi2, integral_const_mul]
  have hd_int : DifferentiableOn ℂ (fun s ↦ ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ s *
      (((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) -
        ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) * Complex.exp (-(v : ℂ))) U := by
    refine DifferentiableOn.congr ?_ h_int_eq
    have hd1 := differentiableOn_kummer_integral hlam (a := 0) (b := (k : ℂ) - 2) (by simp)
    have hd2 := differentiableOn_kummer_integral hlam (a := 0) (b := (k : ℂ) - 1) (by simp)
    exact ((((differentiableOn_const _).add differentiableOn_id).sub (differentiableOn_const _)).mul hd1).sub hd2
  have hd_pre : DifferentiableOn ℂ (fun s ↦
      (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        (Complex.Gamma ((k : ℂ) + s))⁻¹ *
      ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
      Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) *
      (-(Complex.Gamma (1 + s))⁻¹ *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ s *
            (((k : ℂ) + s - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 2) -
              ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) + s - 1)) *
            Complex.exp (-(v : ℂ)))) U := by
    refine (((((differentiableOn_const _).mul
      (((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).const_cpow
        (Or.inl h2pi))).mul (differentiableOn_inv_Gamma_add (k : ℂ) hk_half)).mul
      ((((differentiableOn_const _).sub (differentiableOn_const _)).sub
        ((differentiableOn_const _).mul differentiableOn_id)).const_cpow
        (Or.inl h4piy))).mul (differentiableOn_const _)).mul
      (((differentiableOn_inv_Gamma_add 1 (by simp; norm_num)).neg).mul hd_int)
  refine hd_pre.congr fun s _ ↦ ?_
  simp only [xiPlusCont, div_eq_mul_inv, add_comm s 1]
  rfl

theorem differentiableOn_xiMinusCont {k : ℤ} (hk : 1 ≤ k) {y t : ℝ} (hy : 0 < y) (ht : t < 0) :
    DifferentiableOn ℂ (fun s ↦ xiMinusCont k s y t) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  set U : Set ℂ := {s : ℂ | -(1 / 2 : ℝ) < s.re}
  set lam : ℝ := 4 * Real.pi * (-t) * y
  have hnt : 0 < -t := neg_pos.mpr ht
  have hlam : 0 < lam := by positivity
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have h4piy : ((4 * Real.pi * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hk_half : (1 / 2 : ℝ) ≤ ((k : ℂ)).re := by
    simp; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have ha_nonneg : 0 ≤ ((k : ℂ) - 1).re := by
    simp; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hd_invΓs : DifferentiableOn ℂ (fun s ↦ (Complex.Gamma s)⁻¹) U :=
    (differentiableOn_id.mul (differentiableOn_inv_Gamma_add 1 (by simp; norm_num))).congr
      fun s _ ↦ by
        dsimp only [Pi.mul_apply, id_eq]
        rw [← div_eq_mul_inv, add_comm 1 s, ← inv_Gamma_eq]
  have hd_int := differentiableOn_kummer_integral hlam (a := (k : ℂ) - 1) (b := -1) ha_nonneg
  have hd_pre : DifferentiableOn ℂ (fun s ↦
      (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        ((Complex.Gamma ((k : ℂ) + s))⁻¹ * (Complex.Gamma s)⁻¹) *
      ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
      Complex.exp ((-2 * Real.pi * (-t) * y : ℝ) : ℂ) *
      ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s + ((k : ℂ) - 1)) * ((lam + v : ℝ) : ℂ) ^ (s + -1) * Complex.exp (-(v : ℂ))) U := by
    refine (((((differentiableOn_const _).mul
      (((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).const_cpow
        (Or.inl h2pi))).mul ((differentiableOn_inv_Gamma_add (k : ℂ) hk_half).mul hd_invΓs)).mul
      ((((differentiableOn_const _).sub (differentiableOn_const _)).sub
        ((differentiableOn_const _).mul differentiableOn_id)).const_cpow
        (Or.inl h4piy))).mul (differentiableOn_const _)).mul hd_int
  refine hd_pre.congr fun s _ ↦ ?_
  simp only [xiMinusCont, div_eq_mul_inv, mul_inv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [show s + ((k : ℂ) - 1) = (k : ℂ) + s - 1 by ring, show s + (-1 : ℂ) = s - 1 by ring]

end Lib.HilbertModularForms
