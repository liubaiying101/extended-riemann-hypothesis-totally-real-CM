module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoisson

/-!
# Degree-1 Hermite–Gaussian Poisson Summation

Proves `fractionalIdeal_hermite1_poisson` by differentiating `fractionalIdeal_gaussian_poisson`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section HermitePoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Degree-1 Hermite-Gaussian Poisson summation on a fractional ideal `J`. -/
theorem fractionalIdeal_hermite1_poisson (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (ζ : HilbertHalfSpace F) (a : F) (w₀ : InfinitePlace F) :
    (∑' z : (J : Submodule (𝓞 F) F), (realEmb w₀ ((z : F) + a) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((z : F) + a) : ℂ) ^ 2 * (ζ w : ℂ))) =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
          Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        (((n : ℝ) * realEmb w₀ e : ℂ) * (ζ w₀ : ℂ))⁻¹ *
        ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          (realEmb w₀ (ξ : F) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))) := by
  let Jd := Units.mk0 (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero)
  let pref : ℂ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
      Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
    (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ)))
  let α (w : InfinitePlace F) : ℂ := ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)
  have hne_pos (w : InfinitePlace F) : 0 < (n : ℝ) * realEmb w e :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
  have hα_im (w : InfinitePlace F) : 0 < (α w).im := by
    have : ((n : ℝ) * realEmb w e : ℂ) = (((n : ℝ) * realEmb w e : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [α]; rw [this, Complex.im_ofReal_mul]
    exact mul_pos (hne_pos w) (ζ w).im_pos
  have hα_ne (w : InfinitePlace F) : α w ≠ 0 := fun h ↦ by
    have := hα_im w; rw [h, Complex.zero_im] at this; exact lt_irrefl _ this
  let L_w (w : InfinitePlace F) : ℂ :=
    ∑' z : (J : Submodule (𝓞 F) F), (realEmb w ((z : F) + a) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ∑ u : InfinitePlace F,
        ((n : ℝ) * realEmb u e : ℂ) * (realEmb u ((z : F) + a) : ℂ) ^ 2 * (ζ u : ℂ))
  let R_w (w : InfinitePlace F) : ℂ :=
    ∑' ξ : (Jd : Submodule (𝓞 F) F), (realEmb w (ξ : F) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ∑ u : InfinitePlace F,
        ((realEmb u (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb u e : ℂ) * (-1 / (ζ u : ℂ)) +
          2 * (realEmb u (ξ : F) : ℂ) * (realEmb u a : ℂ)))
  let α_d (w : InfinitePlace F) : ℂ := (-1 / (ζ w : ℂ)) / ((n : ℝ) * realEmb w e : ℂ)
  have hαd_im (w : InfinitePlace F) : 0 < (α_d w).im := by
    have hc : ((n : ℝ) * realEmb w e : ℂ) = (((n : ℝ) * realEmb w e : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [α_d]; rw [hc, Complex.div_ofReal_im]
    refine div_pos ?_ (hne_pos w)
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (ζ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (ζ w)))
  have hsumm_L (w : InfinitePlace F) : Summable (fun z : (J : Submodule (𝓞 F) F) ↦
      (realEmb w ((z : F) + a) : ℂ) *
        Complex.exp (Real.pi * Complex.I * ∑ u,
          ((n : ℝ) * realEmb u e : ℂ) * (realEmb u ((z : F) + a) : ℂ) ^ 2 * (ζ u : ℂ))) := by
    let δ (u : InfinitePlace F) := Real.pi * (α u).im
    have hδ (u) : 0 < δ u := mul_pos Real.pi_pos (hα_im u)
    refine Summable.of_norm_bounded
      (summable_linear_mul_gaussian J hδ (fun u ↦ 2 * δ u * |realEmb u a|) (K := |realEmb w a| + 1) (by positivity))
      fun z ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    · rw [map_add]
      calc |realEmb w (z : F) + realEmb w a| ≤ |realEmb w (z : F)| + |realEmb w a| := abs_add_le _ _
        _ ≤ (|realEmb w a| + 1) + ∑ u, |realEmb u (z : F)| := by
            linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (z : F))) (Finset.mem_univ w)]
    · rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hre : (Real.pi * Complex.I * (((n : ℝ) * realEmb u e : ℂ) *
          (realEmb u ((z : F) + a) : ℂ) ^ 2 * (ζ u : ℂ))).re =
          -δ u * (realEmb u (z : F) + realEmb u a) ^ 2 := by
        rw [show ((n : ℝ) * realEmb u e : ℂ) * (realEmb u ((z : F) + a) : ℂ) ^ 2 * (ζ u : ℂ) =
            α u * (realEmb u ((z : F) + a) : ℂ) ^ 2 by dsimp [α]; ring]
        set r := realEmb u ((z : F) + a)
        rw [show (realEmb u (z : F) + realEmb u a) = r from (map_add (realEmb u) (z : F) a).symm]
        simp [δ, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]; ring
      rw [hre]
      have : -2 * realEmb u (z : F) * realEmb u a ≤ 2 * |realEmb u (z : F)| * |realEmb u a| := by
        have := neg_abs_le (realEmb u (z : F) * realEmb u a); rw [abs_mul] at this; linarith
      nlinarith [hδ u, sq_nonneg (realEmb u a)]
  have hsumm_R (w : InfinitePlace F) : Summable (fun ξ : (Jd : Submodule (𝓞 F) F) ↦
      (realEmb w (ξ : F) : ℂ) *
        Complex.exp (Real.pi * Complex.I * ∑ u,
          ((realEmb u (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb u e : ℂ) * (-1 / (ζ u : ℂ)) +
            2 * (realEmb u (ξ : F) : ℂ) * (realEmb u a : ℂ)))) := by
    let δ (u : InfinitePlace F) := Real.pi * (α_d u).im
    have hδ (u) : 0 < δ u := mul_pos Real.pi_pos (hαd_im u)
    refine Summable.of_norm_bounded
      (summable_linear_mul_gaussian Jd hδ (fun _ ↦ 0) (K := 1) zero_le_one) fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    · linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (ξ : F))) (Finset.mem_univ w)]
    · rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hre : (Real.pi * Complex.I *
          ((realEmb u (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb u e : ℂ) * (-1 / (ζ u : ℂ)) +
            2 * (realEmb u (ξ : F) : ℂ) * (realEmb u a : ℂ))).re =
          -δ u * (realEmb u (ξ : F)) ^ 2 := by
        rw [show (realEmb u (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb u e : ℂ) * (-1 / (ζ u : ℂ)) =
            α_d u * (realEmb u (ξ : F) : ℂ) ^ 2 by dsimp [α_d]; ring]
        simp [δ, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]; ring
      rw [hre]; simp
  have hlin_zero (v : F) :
      ∑ w : InfinitePlace F, (realEmb w v : ℂ) * (α w * L_w w - pref * R_w w) = 0 := by
    let fL (t : ℝ) : ℂ := ∑' z : (J : Submodule (𝓞 F) F),
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (α w * ((realEmb w (z : F) + realEmb w a + t * realEmb w v : ℝ) : ℂ) ^ 2 +
          2 * 0 * ((realEmb w (z : F) + realEmb w a + t * realEmb w v : ℝ) : ℂ)))
    let rterm (ξ : (Jd : Submodule (𝓞 F) F)) (t : ℝ) : ℂ :=
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
          2 * (realEmb w (ξ : F) : ℂ) * ((realEmb w a + t * realEmb w v : ℝ) : ℂ)))
    let fR (t : ℝ) : ℂ := pref * ∑' ξ, rterm ξ t
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfL (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :=
      hasDerivAt_tsum_gaussian_shift J (β := fun _ ↦ 0) hα_im (fun w ↦ realEmb w a) (fun w ↦ realEmb w v) ht
    have hr_hd (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
        HasDerivAt (fun s ↦ ∑' ξ, rterm ξ s)
          (∑' ξ : (Jd : Submodule (𝓞 F) F), (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ξ : F) : ℂ) * (realEmb w v : ℂ)) *
            rterm ξ t) t := by
      let δ (u : InfinitePlace F) := Real.pi * (α_d u).im
      have hδ (u) : 0 < δ u := mul_pos Real.pi_pos (hαd_im u)
      let Mv : ℝ := 2 * Real.pi * (1 + ∑ w : InfinitePlace F, |realEmb w v|)
      have hrnorm (ξ : (Jd : Submodule (𝓞 F) F)) (s : ℝ) :
          ‖rterm ξ s‖ = Real.exp (∑ w, -δ w * (realEmb w (ξ : F)) ^ 2) := by
        rw [Complex.norm_exp]; congr 1; rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show (realEmb u (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb u e : ℂ) * (-1 / (ζ u : ℂ)) =
            α_d u * (realEmb u (ξ : F) : ℂ) ^ 2 by dsimp [α_d]; ring]
        simp [δ, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]; ring
      refine hasDerivAt_tsum_of_isPreconnected (F := ℂ) (g := rterm)
        (g' := fun ξ s ↦ (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ξ : F) : ℂ) * (realEmb w v : ℂ)) * rterm ξ s)
        ((summable_linear_mul_gaussian Jd hδ (fun _ ↦ 0) (K := 1) zero_le_one).mul_left Mv)
        isOpen_Ioo isPreconnected_Ioo (fun ξ s _ ↦ ?_) (fun ξ s _ ↦ ?_) ht ?_ ht
      · have hs : HasDerivAt
            (fun u : ℝ ↦ Real.pi * Complex.I * ∑ w : InfinitePlace F,
              ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
                2 * (realEmb w (ξ : F) : ℂ) * ((realEmb w a + u * realEmb w v : ℝ) : ℂ)))
            (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ξ : F) : ℂ) * (realEmb w v : ℂ)) s := by
          have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (w : InfinitePlace F) _ ↦
            ((((hasDerivAt_id s).mul_const (realEmb w v)).const_add (realEmb w a)).ofReal_comp.const_mul
              (2 * (realEmb w (ξ : F) : ℂ))).const_add
              ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)))
          exact (hsum.const_mul (Real.pi * Complex.I)).congr_deriv (by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; simp; ring)
        exact hs.cexp.congr_deriv (mul_comm _ _)
      · rw [norm_mul, hrnorm ξ s]; simp only [zero_mul, add_zero]
        rw [← mul_assoc Mv]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        dsimp only [Mv]; rw [mul_assoc (2 * Real.pi)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two Real.pi_pos.le)
        calc ‖∑ w, (realEmb w (ξ : F) : ℂ) * (realEmb w v : ℂ)‖
            ≤ ∑ w, |realEmb w (ξ : F)| * |realEmb w v| := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
              simp [Complex.norm_real]
          _ ≤ ∑ w, (1 + ∑ u, |realEmb u (ξ : F)|) * |realEmb w v| := by
              refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (ξ : F))) (Finset.mem_univ w)]
          _ = (∑ w, |realEmb w v|) * (1 + ∑ u, |realEmb u (ξ : F)|) := by
              rw [← Finset.mul_sum, mul_comm]
          _ ≤ (1 + ∑ w, |realEmb w v|) * (1 + ∑ u, |realEmb u (ξ : F)|) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · refine Summable.of_norm_bounded (summable_real_gaussian_lattice Jd hδ) fun ξ ↦ ?_
        rw [hrnorm ξ t]; simp only [neg_mul, Finset.sum_neg_distrib, le_refl]
    have hrat (q : ℚ) : fL (q : ℝ) = fR (q : ℝ) := by
      have hp := fractionalIdeal_gaussian_poisson J he hn ζ (a + (q : F) * v)
      have haq (w : InfinitePlace F) :
          realEmb w (a + (q : F) * v) = realEmb w a + (q : ℝ) * realEmb w v := by
        simp [map_add, map_mul, map_ratCast]
      have hL_eq : fL (q : ℝ) = ∑' z : (J : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w,
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((z : F) + (a + (q : F) * v)) : ℂ) ^ 2 * (ζ w : ℂ)) := by
        refine tsum_congr fun z ↦ ?_; congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_add, haq, ← add_assoc]; dsimp only [α]; ring
      have hR_eq : fR (q : ℝ) = pref * ∑' ξ : (Jd : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w (a + (q : F) * v) : ℂ))) := by
        dsimp only [fR, rterm]; congr 1; refine tsum_congr fun ξ ↦ ?_; congr 2
        refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [haq]
      rw [hL_eq, hR_eq]; exact hp
    have hd := deriv_zero_eq_of_rat_eq
      (fun t ht ↦ (hfL t ht).deriv ▸ hfL t ht)
      (fun t ht ↦ ((hr_hd t ht).const_mul pref).deriv ▸ (hr_hd t ht).const_mul pref)
      (hfL 0 h0) ((hr_hd 0 h0).const_mul pref) hrat
    have hdL : (∑' z : (J : Submodule (𝓞 F) F),
        (2 * Real.pi * Complex.I * ∑ w,
          (α w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) + 0) * (realEmb w v : ℂ)) *
        Complex.exp (Real.pi * Complex.I * ∑ w,
          (α w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) ^ 2 +
            2 * 0 * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ)))) =
        (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) * (α w * L_w w) := by
      have hrew (z : (J : Submodule (𝓞 F) F)) :
          (2 * Real.pi * Complex.I * ∑ w,
            (α w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) + 0) * (realEmb w v : ℂ)) *
          Complex.exp (Real.pi * Complex.I * ∑ w,
            (α w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) ^ 2 +
              2 * 0 * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ))) =
          (2 * Real.pi * Complex.I) * ∑ w, ((realEmb w v : ℂ) * α w) *
            ((realEmb w ((z : F) + a) : ℂ) * Complex.exp (Real.pi * Complex.I * ∑ u,
              ((n : ℝ) * realEmb u e : ℂ) * (realEmb u ((z : F) + a) : ℂ) ^ 2 * (ζ u : ℂ))) := by
        simp only [zero_mul, add_zero, mul_zero, ← map_add]
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hexp : ∑ u, α u * (realEmb u ((z : F) + a) : ℂ) ^ 2 =
            ∑ u, ((n : ℝ) * realEmb u e : ℂ) * (realEmb u ((z : F) + a) : ℂ) ^ 2 * (ζ u : ℂ) :=
          Finset.sum_congr rfl fun u _ ↦ by dsimp [α]; ring
        rw [hexp]; ring
      rw [tsum_congr hrew, tsum_mul_left,
        Summable.tsum_finsetSum (fun w _ ↦ (hsumm_L w).mul_left _)]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [tsum_mul_left, mul_assoc]
    have hdR : pref * (∑' ξ : (Jd : Submodule (𝓞 F) F),
        (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ξ : F) : ℂ) * (realEmb w v : ℂ)) *
          rterm ξ 0) =
        (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) * (pref * R_w w) := by
      have hrew (ξ : (Jd : Submodule (𝓞 F) F)) :
          (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ξ : F) : ℂ) * (realEmb w v : ℂ)) * rterm ξ 0 =
          (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) *
            ((realEmb w (ξ : F) : ℂ) * rterm ξ 0) := by
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ by ring
      have hr0 (ξ : (Jd : Submodule (𝓞 F) F)) : rterm ξ 0 =
          Complex.exp (Real.pi * Complex.I * ∑ u,
            ((realEmb u (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb u e : ℂ) * (-1 / (ζ u : ℂ)) +
              2 * (realEmb u (ξ : F) : ℂ) * (realEmb u a : ℂ))) := by
        dsimp only [rterm]; simp
      rw [tsum_congr hrew, tsum_mul_left,
        Summable.tsum_finsetSum (fun w _ ↦ ((hsumm_R w).congr fun ξ ↦ by rw [hr0]).mul_left _)]
      rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [tsum_mul_left, mul_left_comm]; congr 2; exact tsum_congr fun ξ ↦ by rw [hr0]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hsum_eq := mul_left_cancel₀ h2pi (hdL.symm.trans (hd.trans hdR))
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]; exact hsum_eq
  have hw₀ := sub_eq_zero.mp (eq_zero_of_sum_realEmb_eq_zero hlin_zero w₀)
  change L_w w₀ = pref * (α w₀)⁻¹ * R_w w₀
  rw [show pref * (α w₀)⁻¹ * R_w w₀ = (α w₀)⁻¹ * (pref * R_w w₀) by ring, ← hw₀,
    inv_mul_cancel_left₀ (hα_ne w₀)]

end HermitePoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
