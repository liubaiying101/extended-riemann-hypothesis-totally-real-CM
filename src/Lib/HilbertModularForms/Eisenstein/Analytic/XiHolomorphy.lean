module

public import Lib.HilbertModularForms.Eisenstein.Analytic.XiIntegralEval
import Lib.HilbertModularForms.Eisenstein.Analytic.XiHolomorphyIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Lemma

/-!
# Holomorphy and `s = 0` values of `xiContinued` and `xiZeroCont`

Assembles `differentiableOn_xiContinued`, proves `differentiableAt_xiZeroCont` (including the
`k = 1` Hecke limit), and computes all exact `s = 0` evaluations of `xiContinued`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Lib.HilbertModularForms

theorem differentiableOn_xiContinued {k : ℤ} (hk : 1 ≤ k) {y t : ℝ} (hy : y ≠ 0) (ht : t ≠ 0) :
    DifferentiableOn ℂ (fun s ↦ xiContinued k s y t) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  rcases lt_or_gt_of_ne hy with hy' | hy' <;> rcases lt_or_gt_of_ne ht with ht' | ht'
  · have h : (fun s ↦ xiContinued k s y t) = fun s ↦ (-1 : ℂ) ^ k * xiPlusCont k s (-y) (-t) := by
      ext s; simp [xiContinued, hy, not_lt.mpr hy'.le, ht, neg_pos.mpr ht']
    rw [h]
    exact (differentiableOn_xiPlusCont hk (neg_pos.mpr hy') (neg_pos.mpr ht')).const_mul _
  · have h : (fun s ↦ xiContinued k s y t) = fun s ↦ (-1 : ℂ) ^ k * xiMinusCont k s (-y) (-t) := by
      ext s; simp [xiContinued, hy, not_lt.mpr hy'.le, ht, not_lt.mpr (neg_neg_of_pos ht').le]
    rw [h]
    exact (differentiableOn_xiMinusCont hk (neg_pos.mpr hy') (neg_neg_of_pos ht')).const_mul _
  · have h : (fun s ↦ xiContinued k s y t) = fun s ↦ xiMinusCont k s y t := by
      ext s; simp [xiContinued, hy, hy', ht, not_lt.mpr ht'.le]
    rw [h]
    exact differentiableOn_xiMinusCont hk hy' ht'
  · have h : (fun s ↦ xiContinued k s y t) = fun s ↦ xiPlusCont k s y t := by
      ext s; simp [xiContinued, hy, hy', ht, ht']
    rw [h]
    exact differentiableOn_xiPlusCont hk hy' ht'

theorem differentiableAt_xiZeroCont {k : ℤ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℂ (fun s ↦ xiZeroCont k s y) 0 := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hk1 : k = 1
  · subst hk1
    have hfun : (fun s ↦ xiZeroCont 1 s y) = fun s ↦
        (-2 * (Real.pi : ℂ) * Complex.I) * ((2 * y : ℝ) : ℂ) ^ (-2 * s) *
          (Complex.Gamma (2 * s + 1) / (2 * Complex.Gamma (1 + s) ^ 2)) := by
      ext s
      simp only [xiZeroCont, ↓reduceIte]
      congr 1
      by_cases hs : s = 0
      · subst hs; simp [Complex.Gamma_one]
      · simp only [hs, ↓reduceIte]
        rw [Complex.Gamma_add_one (2 * s) (mul_ne_zero two_ne_zero hs),
          sq, add_comm (1 : ℂ) s, Complex.Gamma_add_one s hs,
          show 2 * (s * Complex.Gamma s * (s * Complex.Gamma s)) =
            (2 * s) * (s * Complex.Gamma s * Complex.Gamma s) by ring,
          mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hs)]
    rw [hfun]
    have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (-2 * s)) 0 :=
      (differentiableAt_id.const_mul (-2)).const_cpow (Or.inl hy2)
    have hnum : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (2 * s + 1)) 0 :=
      (Complex.differentiableAt_Gamma _ fun m h ↦ by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp 0
        ((differentiableAt_id.const_mul 2).add_const 1)
    have hden : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * Complex.Gamma (1 + s) ^ 2) 0 :=
      (((Complex.differentiableAt_Gamma _ fun m h ↦ by
        have := congr_arg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp 0
        ((differentiableAt_const 1).add differentiableAt_id)).pow 2).const_mul 2
    have hden0 : 2 * Complex.Gamma (1 + (0 : ℂ)) ^ 2 ≠ 0 := by simp [Complex.Gamma_one]
    exact ((hpow.const_mul _).mul (hnum.div hden hden0))
  · have hk2 : 2 ≤ k := by omega
    have hfun : (fun s ↦ xiZeroCont k s y) = fun s ↦
        (-Complex.I) ^ k * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
          Complex.Gamma ((k : ℂ) + 2 * s - 1) * (Complex.Gamma ((k : ℂ) + s))⁻¹ *
          (Complex.Gamma s)⁻¹ := by
      ext s
      simp only [xiZeroCont, hk1, ↓reduceIte, div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s)) 0 :=
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2)
    have hgk2 : 0 < ((k : ℂ) + 2 * (0 : ℂ) - 1).re := by
      simp; linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
    have hgam1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma ((k : ℂ) + 2 * s - 1)) 0 :=
      (Complex.differentiableAt_Gamma _ fun m h ↦ by
        have := congr_arg Complex.re h
        simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp 0
        (((differentiableAt_const _).add (differentiableAt_id.const_mul 2)).sub_const 1)
    have hgam2 : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma ((k : ℂ) + s))⁻¹) 0 :=
      Complex.differentiable_one_div_Gamma.differentiableAt.comp 0
        ((differentiableAt_const _).add differentiableAt_id)
    have hgam3 : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 0 :=
      Complex.differentiable_one_div_Gamma.differentiableAt
    exact ((((hpow.const_mul _).mul hgam1).mul hgam2).mul hgam3)

private lemma integrableOn_lam_add_rpow_mul_exp {lam : ℝ} (hlam : 0 < lam) (q : ℝ) :
    IntegrableOn (fun v : ℝ ↦ ((lam + v : ℝ) : ℂ) ^ (q : ℂ) * Complex.exp (-(v : ℂ))) (Ioi 0) := by
  have hlv : ∀ {v : ℝ}, 1 ≤ v → (lam + v) ^ q ≤ (lam + 1) ^ max q 0 * v ^ max q 0 := fun {v} hv1 ↦ by
    have h2 := Real.rpow_le_rpow (z := max q 0) (by linarith) (show lam + v ≤ (lam + 1) * v by nlinarith) (le_max_right _ _)
    rw [Real.mul_rpow (by linarith) (by linarith)] at h2
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans h2
  set C₁ := max (lam ^ q) ((lam + 1) ^ q)
  set C₂ := (lam + 1) ^ max q 0
  refine (((Real.GammaIntegral_convergent (s := 1) zero_lt_one).const_mul C₁).add
    ((Real.GammaIntegral_convergent (s := 1 + max q 0) (by linarith [le_max_right q 0])).const_mul C₂)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := mem_Ioi.mp hv
  have hbd : (lam + v) ^ q ≤ C₁ + C₂ * v ^ max q 0 := by
    rcases le_or_gt v 1 with h1 | h1
    · rcases le_or_gt q 0 with hq | hq
      · linarith [(Real.rpow_le_rpow_of_nonpos hlam (show lam ≤ lam + v by linarith) hq).trans
          (le_max_left (lam ^ q) ((lam + 1) ^ q)), mul_nonneg (show 0 ≤ C₂ by positivity) (Real.rpow_nonneg hv'.le (max q 0))]
      · linarith [(Real.rpow_le_rpow (by linarith) (show lam + v ≤ lam + 1 by linarith) hq.le).trans
          (le_max_right (lam ^ q) ((lam + 1) ^ q)), mul_nonneg (show 0 ≤ C₂ by positivity) (Real.rpow_nonneg hv'.le (max q 0))]
    · linarith [hlv h1.le, (Real.rpow_nonneg hlam.le q).trans (le_max_left (lam ^ q) ((lam + 1) ^ q))]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < lam + v), Complex.norm_exp]
  simp only [ofReal_re, neg_re, Pi.add_apply, sub_self, Real.rpow_zero, add_sub_cancel_left]
  nlinarith [Real.exp_pos (-v)]

private lemma xiPlusCont_at_zero {k : ℤ} {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    xiPlusCont k 0 y t =
      (-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ) *
        ((t : ℝ) : ℂ) ^ (k - 1) * Complex.exp (-2 * (Real.pi : ℂ) * ((y * t : ℝ) : ℂ)) := by
  set lam : ℝ := 4 * Real.pi * t * y
  have hlam : 0 < lam := by positivity
  let F : ℝ → ℂ := fun v ↦ ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 1) * Complex.exp (-(v : ℂ))
  let F' : ℝ → ℂ := fun v ↦
    (((k : ℂ) - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 2) - ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 1)) *
      Complex.exp (-(v : ℂ))
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt F (F' v) v := fun v hv ↦ by
    have hv' : 0 < v := mem_Ioi.mp hv
    have d1 : HasDerivAt (fun x : ℝ ↦ ((lam + x : ℝ) : ℂ) ^ ((k : ℂ) - 1))
        (((k : ℂ) - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 2)) v := by
      simpa [Function.comp_def, sub_sub, one_add_one_eq_two] using
        (((hasDerivAt_id ((lam + v : ℝ) : ℂ)).cpow_const (c := (k : ℂ) - 1)
          (ofReal_mem_slitPlane.2 (by linarith : 0 < lam + v))).comp_ofReal).scomp v
          ((hasDerivAt_id v).const_add lam)
    have d2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) (-Complex.exp (-(v : ℂ))) v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.neg).cexp
    convert d1.mul d2 using 1
    simp only [F']; ring
  have hint : IntegrableOn F' (Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ ↦ ((lam + v : ℝ) : ℂ) ^ (((k : ℝ) - 2 : ℝ) : ℂ) * Complex.exp (-(v : ℂ))) (Ioi 0) :=
      integrableOn_lam_add_rpow_mul_exp hlam ((k : ℝ) - 2)
    have h2 : IntegrableOn (fun v : ℝ ↦ ((lam + v : ℝ) : ℂ) ^ (((k : ℝ) - 1 : ℝ) : ℂ) * Complex.exp (-(v : ℂ))) (Ioi 0) :=
      integrableOn_lam_add_rpow_mul_exp hlam ((k : ℝ) - 1)
    have hF' : F' = fun v : ℝ ↦ ((k : ℂ) - 1) * (((lam + v : ℝ) : ℂ) ^ (((k : ℝ) - 2 : ℝ) : ℂ) * Complex.exp (-(v : ℂ))) -
        (((lam + v : ℝ) : ℂ) ^ (((k : ℝ) - 1 : ℝ) : ℂ) * Complex.exp (-(v : ℂ))) := by
      ext v; simp only [F', Complex.ofReal_sub, Complex.ofReal_intCast, Complex.ofReal_ofNat, Complex.ofReal_one]; ring
    rw [hF']
    exact (h1.const_mul _).sub h2
  have hlim : Tendsto F atTop (𝓝 0) := by
    set r : ℝ := max ((k : ℝ) - 1) 0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [neg_one_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1 zero_lt_one).const_mul ((lam + 1) ^ r))
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with v hv
    have hv1 : 1 < v := mem_Ioi.mp hv
    have hv0 : 0 < v := zero_lt_one.trans hv1
    have hlv : (lam + v) ^ ((k : ℝ) - 1) ≤ (lam + 1) ^ r * v ^ r := by
      have h2 := Real.rpow_le_rpow (z := r) (by linarith) (show lam + v ≤ (lam + 1) * v by nlinarith) (le_max_right _ _)
      rw [Real.mul_rpow (by linarith) (by linarith)] at h2
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans h2
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < lam + v), Complex.norm_exp]
    simp only [sub_re, intCast_re, one_re, neg_re, ofReal_re]
    exact (mul_le_mul_of_nonneg_right hlv (Real.exp_pos _).le).trans_eq (by ring)
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (((continuousAt_cpow_const (by simpa using ofReal_mem_slitPlane.2 hlam)).comp
      (by fun_prop : ContinuousAt (fun v : ℝ ↦ ((lam + v : ℝ) : ℂ)) 0)).mul (by fun_prop)).continuousWithinAt
  have hftc : ∫ v in Ioi (0 : ℝ), F' v = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hint_eq : ∫ v in Ioi (0 : ℝ),
      (v : ℂ) ^ (0 : ℂ) *
        (((k : ℂ) - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 2) -
          ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 1)) *
        Complex.exp (-(v : ℂ)) = -((lam : ℂ) ^ ((k : ℂ) - 1)) := by
    rw [show (fun v : ℝ ↦ (v : ℂ) ^ (0 : ℂ) *
        (((k : ℂ) - 1) * ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 2) -
          ((lam + v : ℝ) : ℂ) ^ ((k : ℂ) - 1)) *
        Complex.exp (-(v : ℂ))) = F' by
      ext v; simp only [F', Complex.cpow_zero, one_mul]]
    rw [hftc]; simp [F]
  rw [xiPlusCont]
  dsimp only
  simp only [mul_zero, add_zero, sub_zero, zero_add, Complex.Gamma_one, inv_one]
  rw [hint_eq]
  have hpow1 : (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ (k : ℂ) = (-2 * (Real.pi : ℂ) * Complex.I) ^ k := by
    rw [Complex.cpow_intCast, ← mul_zpow]
    congr 1; push_cast; ring
  have hpow2 : ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ)) * (-(1 : ℂ) * -((lam : ℂ) ^ ((k : ℂ) - 1))) =
      ((t : ℝ) : ℂ) ^ (k - 1) := by
    rw [show -(1 : ℂ) * -((lam : ℂ) ^ ((k : ℂ) - 1)) = ((lam : ℝ) : ℂ) ^ ((k : ℂ) - 1) by ring]
    rw [show ((lam : ℝ) : ℂ) = ((4 * Real.pi * y : ℝ) : ℂ) * (t : ℂ) by simp only [lam]; push_cast; ring,
      Complex.ofReal_mul_cpow (by positivity)]
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
    rw [show (1 - (k : ℂ)) + ((k : ℂ) - 1) = 0 by ring, Complex.cpow_zero, one_mul]
    rw [show (k : ℂ) - 1 = ((k - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
  calc (-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ (k : ℂ) / Complex.Gamma (k : ℂ) *
        ((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ)) *
        Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) *
        (-(1 : ℂ) * -((lam : ℂ) ^ ((k : ℂ) - 1)))
      = ((-Complex.I) ^ k * ((2 * Real.pi : ℝ) : ℂ) ^ (k : ℂ)) / Complex.Gamma (k : ℂ) *
          (((4 * Real.pi * y : ℝ) : ℂ) ^ (1 - (k : ℂ)) * (-(1 : ℂ) * -((lam : ℂ) ^ ((k : ℂ) - 1)))) *
          Complex.exp ((-2 * Real.pi * t * y : ℝ) : ℂ) := by ring
    _ = (-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ) *
          ((t : ℝ) : ℂ) ^ (k - 1) * Complex.exp (-2 * (Real.pi : ℂ) * ((y * t : ℝ) : ℂ)) := by
        rw [hpow1, hpow2]
        congr 2; push_cast; ring

theorem xiContinued_at_zero_pos {k : ℤ} (hk : 1 ≤ k) {y t : ℝ} (hy : y ≠ 0) (hyt : 0 < y * t) :
    xiContinued k 0 y t =
      (if 0 < y then (1 : ℂ) else (-1 : ℂ) ^ k) *
        (-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ) *
        ((|t| : ℝ) : ℂ) ^ (k - 1) * Complex.exp (-2 * (Real.pi : ℂ) * ((|y * t| : ℝ) : ℂ)) := by
  let _ := hk
  rw [abs_of_pos hyt]
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · have ht' : t < 0 := by nlinarith
    have hny : 0 < -y := neg_pos.mpr hy'
    have hnt : 0 < -t := neg_pos.mpr ht'
    simp only [not_lt.mpr hy'.le, ↓reduceIte]
    have hxi : xiContinued k 0 y t = (-1 : ℂ) ^ k * xiPlusCont k 0 (-y) (-t) := by
      simp [xiContinued, hy, not_lt.mpr hy'.le, ht'.ne, hnt]
    rw [hxi, xiPlusCont_at_zero hny hnt, abs_of_neg ht']
    push_cast; ring
  · have ht' : 0 < t := by nlinarith
    simp only [hy', ↓reduceIte]
    have hxi : xiContinued k 0 y t = xiPlusCont k 0 y t := by
      simp [xiContinued, hy, hy', ht'.ne', ht']
    rw [hxi, xiPlusCont_at_zero hy' ht', abs_of_pos ht']
    ring

theorem xiContinued_at_zero_neg {k : ℤ} (hk : 1 ≤ k) {y t : ℝ} (hy : y ≠ 0) (hyt : y * t < 0) :
    xiContinued k 0 y t = 0 := by
  let _ := hk
  have hminus : ∀ y' t' : ℝ, xiMinusCont k 0 y' t' = 0 := fun y' t' ↦ by
    simp [xiMinusCont, Complex.Gamma_zero]
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · have ht' : 0 < t := by nlinarith
    simp [xiContinued, hy, not_lt.mpr hy'.le, ht'.ne', not_lt.mpr (neg_neg_of_pos ht').le, hminus]
  · have ht' : t < 0 := by nlinarith
    simp [xiContinued, hy, hy', ht'.ne, not_lt.mpr ht'.le, hminus]

theorem xiContinued_at_zero_zero_gt_one {k : ℤ} (hk : 2 ≤ k) {y : ℝ} (hy : y ≠ 0) :
    xiContinued k 0 y 0 = 0 := by
  have hk1 : k ≠ 1 := by omega
  have hzero : ∀ y' : ℝ, xiZeroCont k 0 y' = 0 := fun y' ↦ by
    simp [xiZeroCont, hk1, Complex.Gamma_zero]
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [xiContinued, hy, not_lt.mpr hy'.le, hzero]
  · simp [xiContinued, hy, hy', hzero]

theorem xiContinued_at_zero_zero_eq_one {y : ℝ} (hy : y ≠ 0) :
    xiContinued 1 0 y 0 = (if 0 < y then (1 : ℂ) else -1) * (-(Real.pi : ℂ) * Complex.I) := by
  have hzero : ∀ y' : ℝ, xiZeroCont 1 0 y' = -(Real.pi : ℂ) * Complex.I := fun y' ↦ by
    simp [xiZeroCont]
    ring
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [xiContinued, hy, not_lt.mpr hy'.le, hzero]
  · simp [xiContinued, hy, hy', hzero]

end Lib.HilbertModularForms
