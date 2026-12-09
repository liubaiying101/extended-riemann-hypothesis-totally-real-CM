module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoisson
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoissonBase
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaPoissonOne
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Poisson `E₂₁(c)` Transformation Proof for `rmThetaAbDeriv`

Proves:
1. `summable_rmThetaAbDeriv_term` and `summable_rmThetaAbDeriv_term_norm`.
2. `rmThetaAbDeriv_e21_poisson1`: differentiates `rmThetaAb_e21_poisson1` along `a + t * v`.
3. `rmThetaAbDeriv_e21_doublePoisson`: applies `fractionalIdeal_hermite1_poisson` on `dualOneUnit F`,
   yielding the exact `E₂₁(c)` transformation of `rmThetaAbDeriv` with the same finite Gauss-sum
   coefficients `C_e21` as `rmThetaAb_e21_doublePoisson` and the Jacobian factor `-(c_{w₀} τ_{w₀} + 1)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section HermiteDoublePoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def oneIdealEquiv (F : Type) [Field F] [NumberField F] :
    𝓞 F ≃ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule (𝓞 F) F) :=
  Equiv.ofBijective
    (fun x ↦ ⟨(x : F), (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ h ↦ IsFractionRing.injective (𝓞 F) F (Subtype.mk.inj h),
     fun ⟨_, hv⟩ ↦ by
       obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hv
       exact ⟨x, Subtype.ext hx⟩⟩

/-- Absolute summability of the `rmThetaAbDeriv` summand. -/
lemma summable_rmThetaAbDeriv_term_norm {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (a b : F) (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F) :
    Summable (fun x : 𝓞 F ↦ ‖(realEmb w₀ ((x : F) + a) : ℂ) *
      rmThetaTerm e n τ a (fun w ↦ (realEmb w b : ℂ)) x‖) := by
  let δ (u : InfinitePlace F) : ℝ := Real.pi * ((n : ℝ) * realEmb u e) * (τ u).im
  have hδ (u : InfinitePlace F) : 0 < δ u :=
    mul_pos (mul_pos Real.pi_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he u (IsTotallyReal.isReal u)))) (τ u).im_pos
  have hbase := (summable_linear_mul_gaussian (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) hδ
    (fun u ↦ 2 * δ u * |realEmb u a|) (K := |realEmb w₀ a| + 1) (by positivity)).comp_injective
    (oneIdealEquiv F).injective
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hbase
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rmThetaTerm, Complex.norm_exp]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · rw [map_add]
    calc |realEmb w₀ (x : F) + realEmb w₀ a| ≤ |realEmb w₀ (x : F)| + |realEmb w₀ a| := abs_add_le _ _
      _ ≤ (|realEmb w₀ a| + 1) + ∑ u, |realEmb u (x : F)| := by
          linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (x : F))) (Finset.mem_univ w₀)]
  · rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hre : (Real.pi * Complex.I *
        (((n : ℝ) * realEmb u e : ℂ) * ((realEmb u ((x : F) + a) : ℂ) ^ 2 * (τ u : ℂ) +
          2 * (realEmb u ((x : F) + a) : ℂ) * (realEmb u b : ℂ)))).re =
        -δ u * (realEmb u (x : F) + realEmb u a) ^ 2 := by
      set r := realEmb u ((x : F) + a)
      rw [show (realEmb u (x : F) + realEmb u a) = r from (map_add (realEmb u) (x : F) a).symm]
      have hc1 : ((n : ℝ) * realEmb u e : ℂ) = (((n : ℝ) * realEmb u e : ℝ) : ℂ) := by push_cast; rfl
      rw [hc1]; simp [δ, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, UpperHalfPlane.coe_im]; ring
    rw [hre, show (oneIdealEquiv F x : F) = (x : F) from rfl]
    have : -2 * realEmb u (x : F) * realEmb u a ≤ 2 * |realEmb u (x : F)| * |realEmb u a| := by
      have := neg_abs_le (realEmb u (x : F) * realEmb u a); rw [abs_mul] at this; linarith
    nlinarith [hδ u, sq_nonneg (realEmb u a)]

lemma summable_rmThetaAbDeriv_term {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (a b : F) (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F) :
    Summable (fun x : 𝓞 F ↦ (realEmb w₀ ((x : F) + a) : ℂ) *
      rmThetaTerm e n τ a (fun w ↦ (realEmb w b : ℂ)) x) :=
  (summable_rmThetaAbDeriv_term_norm he hn a b w₀ τ).of_norm

lemma summable_dualOne_deriv {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (a b c : F) (τ : HilbertHalfSpace F) :
    let δ (u : InfinitePlace F) : ℝ := Real.pi * (zetaE21 c τ u).im / ((n : ℝ) * realEmb u e)
    let neb : F := (n : F) * e * b
    (∀ u, 0 < δ u) ∧
    (∀ (K : ℝ) (_ : 0 ≤ K), Summable (fun η : dualOneZ F ↦
      (K + ∑ u, |realEmb u (η : F)|) *
        Real.exp (∑ u, (-δ u * (realEmb u (η : F)) ^ 2 +
          (2 * δ u * |realEmb u neb|) * |realEmb u (η : F)|)))) ∧
    (∀ (η : dualOneZ F) (s : ℝ) (v : F),
      ‖Complex.exp (Real.pi * Complex.I * ∑ u,
        ((realEmb u (η : F) - (n : ℝ) * realEmb u e * realEmb u b : ℂ) ^ 2 /
            ((n : ℝ) * realEmb u e : ℂ) * (zetaE21 c τ u : ℂ) +
          2 * (realEmb u (η : F) : ℂ) * ((realEmb u a + s * realEmb u v : ℝ) : ℂ)))‖ ≤
        Real.exp (∑ u, (-δ u * (realEmb u (η : F)) ^ 2 +
          (2 * δ u * |realEmb u neb|) * |realEmb u (η : F)|))) := by
  intro δ neb
  have hne_pos (u) : 0 < (n : ℝ) * realEmb u e :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he u (IsTotallyReal.isReal u))
  have hδ (u) : 0 < δ u := div_pos (mul_pos Real.pi_pos (zetaE21 c τ u).im_pos) (hne_pos u)
  refine ⟨hδ, fun K hK ↦ summable_linear_mul_gaussian (dualOneUnit F) hδ
    (fun u ↦ 2 * δ u * |realEmb u neb|) hK, fun η s v ↦ ?_⟩
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
  have hneb_u : realEmb u neb = (n : ℝ) * realEmb u e * realEmb u b := by
    simp [neb, map_mul, map_natCast]
  have hre : (Real.pi * Complex.I *
      ((realEmb u (η : F) - (n : ℝ) * realEmb u e * realEmb u b : ℂ) ^ 2 /
          ((n : ℝ) * realEmb u e : ℂ) * (zetaE21 c τ u : ℂ) +
        2 * (realEmb u (η : F) : ℂ) * ((realEmb u a + s * realEmb u v : ℝ) : ℂ))).re =
      -δ u * (realEmb u (η : F) - realEmb u neb) ^ 2 := by
    have hc1 : (realEmb u (η : F) - (n : ℝ) * realEmb u e * realEmb u b : ℂ) =
        ((realEmb u (η : F) - realEmb u neb : ℝ) : ℂ) := by rw [hneb_u]; push_cast; rfl
    have hc2 : ((n : ℝ) * realEmb u e : ℂ) = (((n : ℝ) * realEmb u e : ℝ) : ℂ) := by push_cast; rfl
    rw [hc1, hc2, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im, δ]
    ring
  rw [hre]
  have : 2 * realEmb u (η : F) * realEmb u neb ≤ 2 * |realEmb u (η : F)| * |realEmb u neb| := by
    have := le_abs_self (realEmb u (η : F) * realEmb u neb); rw [abs_mul] at this; linarith
  nlinarith [hδ u, sq_nonneg (realEmb u neb)]

/-- First Poisson step for `rmThetaAbDeriv` at `E₂₁(c) • τ`. -/
theorem rmThetaAbDeriv_e21_poisson1 {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₀ : ℕ} (hn : n ≠ 0) (hM0 : 0 < M₀) (a b c : F)
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F) [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})] :
    rmThetaAbDeriv e n a b w₀ (E21 c • τ) =
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        (∏ w : InfinitePlace F,
          (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((E21 c • τ) w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        (((n : ℝ) * realEmb w₀ e : ℂ) * ((E21 c • τ) w₀ : ℂ))⁻¹ *
        ∑' η : dualOneZ F,
          (realEmb w₀ ((η : F) - (n : F) * e * b) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
              2 * (realEmb w (η : F) : ℂ) * (realEmb w a : ℂ))) := by
  let ζ := E21 c • τ
  let pref : ℂ := (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
    (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ)))
  let α (w : InfinitePlace F) : ℂ := ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)
  let β (w : InfinitePlace F) : ℂ := ((n : ℝ) * realEmb w e * realEmb w b : ℂ)
  have hne_pos (w) : 0 < (n : ℝ) * realEmb w e :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
  have hα_im (w) : 0 < (α w).im := by
    have hc : ((n : ℝ) * realEmb w e : ℂ) = (((n : ℝ) * realEmb w e : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [α]; rw [hc, Complex.im_ofReal_mul]; exact mul_pos (hne_pos w) (ζ w).im_pos
  have hα_ne (w) : α w ≠ 0 := fun h ↦ by
    have := hα_im w; rw [h, Complex.zero_im] at this; exact lt_irrefl _ this
  obtain ⟨hδ, hbd_summ, hnorm_η⟩ := summable_dualOne_deriv he hn a b c τ
  let r0 (η : dualOneZ F) : ℂ := Complex.exp (Real.pi * Complex.I * ∑ u,
    ((realEmb u (η : F) - (n : ℝ) * realEmb u e * realEmb u b : ℂ) ^ 2 /
        ((n : ℝ) * realEmb u e : ℂ) * (zetaE21 c τ u : ℂ) +
      2 * (realEmb u (η : F) : ℂ) * (realEmb u a : ℂ)))
  have hsumm_r0 : Summable r0 := Summable.of_norm_bounded (hbd_summ 1 zero_le_one) fun η ↦ by
    have hn1 := hnorm_η η 0 0; simp only [zero_mul, add_zero] at hn1
    refine hn1.trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  have hsumm_ηr (w : InfinitePlace F) : Summable (fun η : dualOneZ F ↦ (realEmb w (η : F) : ℂ) * r0 η) :=
    Summable.of_norm_bounded (hbd_summ 1 zero_le_one) fun η ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hn1 := hnorm_η η 0 0; simp only [zero_mul, add_zero] at hn1
      refine mul_le_mul ?_ hn1 (norm_nonneg _) (by positivity)
      linarith [Finset.single_le_sum (fun u _ ↦ abs_nonneg (realEmb u (η : F))) (Finset.mem_univ w)]
  have hlin (v : F) : ∑ w : InfinitePlace F, (realEmb w v : ℂ) *
      ((α w * rmThetaAbDeriv e n a b w ζ + β w * rmThetaAb e n a b ζ) -
        pref * ∑' η : dualOneZ F, (realEmb w (η : F) : ℂ) * r0 η) = 0 := by
    let eqv := oneIdealEquiv F
    let fL (t : ℝ) : ℂ := ∑' z : ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule (𝓞 F) F),
      Complex.exp (Real.pi * Complex.I * ∑ w,
        (α w * ((realEmb w (z : F) + realEmb w a + t * realEmb w v : ℝ) : ℂ) ^ 2 +
          2 * β w * ((realEmb w (z : F) + realEmb w a + t * realEmb w v : ℝ) : ℂ)))
    let rterm (η : dualOneZ F) (t : ℝ) : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w,
      ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
          ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
        2 * (realEmb w (η : F) : ℂ) * ((realEmb w a + t * realEmb w v : ℝ) : ℂ)))
    let fR (t : ℝ) : ℂ := pref * ∑' η, rterm η t
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hfL (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :=
      hasDerivAt_tsum_gaussian_shift (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (β := β) hα_im
        (fun w ↦ realEmb w a) (fun w ↦ realEmb w v) ht
    have hr_hd (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
        HasDerivAt (fun s ↦ ∑' η, rterm η s)
          (∑' η : dualOneZ F, (2 * Real.pi * Complex.I * ∑ w, (realEmb w (η : F) : ℂ) * (realEmb w v : ℂ)) *
            rterm η t) t := by
      let Mv : ℝ := 2 * Real.pi * (1 + ∑ w : InfinitePlace F, |realEmb w v|)
      refine hasDerivAt_tsum_of_isPreconnected (F := ℂ) (g := rterm)
        (g' := fun η s ↦ (2 * Real.pi * Complex.I * ∑ w, (realEmb w (η : F) : ℂ) * (realEmb w v : ℂ)) * rterm η s)
        ((hbd_summ 1 zero_le_one).mul_left Mv)
        isOpen_Ioo isPreconnected_Ioo (fun η s _ ↦ ?_) (fun η s _ ↦ ?_) ht ?_ ht
      · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun (w : InfinitePlace F) _ ↦
          ((((hasDerivAt_id s).mul_const (realEmb w v)).const_add (realEmb w a)).ofReal_comp.const_mul
            (2 * (realEmb w (η : F) : ℂ))).const_add
            ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
              ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ))).const_mul (Real.pi * Complex.I)
        exact (hs.congr_deriv (by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring)).cexp.congr_deriv (mul_comm _ _)
      · rw [norm_mul, mul_assoc, ← mul_assoc Mv]
        refine mul_le_mul ?_ (hnorm_η η s v) (norm_nonneg _) (by positivity)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, one_mul]
        dsimp only [Mv]; rw [mul_assoc (2 * Real.pi)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two Real.pi_pos.le)
        calc ‖∑ w, (realEmb w (η : F) : ℂ) * (realEmb w v : ℂ)‖
            ≤ ∑ w, (1 + ∑ u, |realEmb u (η : F)|) * |realEmb w v| :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ by
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                linarith [Finset.single_le_sum (f := fun u : InfinitePlace F ↦ |realEmb u (η : F)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)])
          _ = (∑ w, |realEmb w v|) * (1 + ∑ u, |realEmb u (η : F)|) := by rw [← Finset.mul_sum, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · refine Summable.of_norm_bounded (hbd_summ 1 zero_le_one) fun η ↦
          (hnorm_η η t v).trans (le_mul_of_one_le_left (Real.exp_pos _).le
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    have hrat (q : ℚ) : fL (q : ℝ) = fR (q : ℝ) := by
      have hp := rmThetaAb_e21_poisson1 he hn hM0 (a + (q : F) * v) b c hb_M0 τ
      have haq (w) : realEmb w (a + (q : F) * v) = realEmb w a + (q : ℝ) * realEmb w v := by
        simp [map_add, map_mul, map_ratCast]
      have hL_eq : fL (q : ℝ) = rmThetaAb e n (a + (q : F) * v) b ζ := by
        dsimp only [fL, rmThetaAb, rmClassicalTheta]; rw [← eqv.tsum_eq]
        refine tsum_congr fun x ↦ ?_; rw [rmThetaTerm]; congr 2
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [show (eqv x : F) = (x : F) from rfl, map_add, haq, ← add_assoc]; dsimp only [α, β]; ring
      have hR_eq : fR (q : ℝ) = pref * ∑' η : dualOneZ F,
          Complex.exp (Real.pi * Complex.I * ∑ w,
            ((realEmb w (η : F) - (n : ℝ) * realEmb w e * realEmb w b : ℂ) ^ 2 /
                ((n : ℝ) * realEmb w e : ℂ) * (zetaE21 c τ w : ℂ) +
              2 * (realEmb w (η : F) : ℂ) * (realEmb w (a + (q : F) * v) : ℂ))) := by
        dsimp only [fR, rterm]; congr 1; refine tsum_congr fun η ↦ ?_; congr 2
        refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [haq]
      rw [hL_eq, hR_eq]; exact hp
    have hd := deriv_zero_eq_of_rat_eq
      (fun t ht ↦ (hfL t ht).deriv ▸ hfL t ht)
      (fun t ht ↦ ((hr_hd t ht).const_mul pref).deriv ▸ (hr_hd t ht).const_mul pref)
      (hfL 0 h0) ((hr_hd 0 h0).const_mul pref) hrat
    have hterm0 (x : 𝓞 F) : Complex.exp (Real.pi * Complex.I * ∑ u,
        (α u * ((realEmb u (eqv x : F) + realEmb u a + 0 * realEmb u v : ℝ) : ℂ) ^ 2 +
          2 * β u * ((realEmb u (eqv x : F) + realEmb u a + 0 * realEmb u v : ℝ) : ℂ))) =
        rmThetaTerm e n ζ a (fun u ↦ (realEmb u b : ℂ)) x := by
      rw [rmThetaTerm]; congr 2; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [show (eqv x : F) = (x : F) from rfl, zero_mul, add_zero, ← map_add]; dsimp only [α, β]; ring
    have hdL : (∑' z : ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule (𝓞 F) F),
        (2 * Real.pi * Complex.I * ∑ w,
          (α w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) + β w) * (realEmb w v : ℂ)) *
        Complex.exp (Real.pi * Complex.I * ∑ w,
          (α w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) ^ 2 +
            2 * β w * ((realEmb w (z : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ)))) =
        (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) *
        (α w * rmThetaAbDeriv e n a b w ζ + β w * rmThetaAb e n a b ζ) := by
      rw [← eqv.tsum_eq]
      have hrew (x : 𝓞 F) :
          (2 * Real.pi * Complex.I * ∑ w,
            (α w * ((realEmb w (eqv x : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) + β w) * (realEmb w v : ℂ)) *
          Complex.exp (Real.pi * Complex.I * ∑ w,
            (α w * ((realEmb w (eqv x : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ) ^ 2 +
              2 * β w * ((realEmb w (eqv x : F) + realEmb w a + 0 * realEmb w v : ℝ) : ℂ))) =
          (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) *
          (α w * ((realEmb w ((x : F) + a) : ℂ) * rmThetaTerm e n ζ a (fun u ↦ (realEmb u b : ℂ)) x) +
            β w * rmThetaTerm e n ζ a (fun u ↦ (realEmb u b : ℂ)) x) := by
        rw [hterm0 x, mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [show (eqv x : F) = (x : F) from rfl, zero_mul, add_zero, ← map_add]; ring
      rw [tsum_congr hrew, tsum_mul_left, Summable.tsum_finsetSum fun w _ ↦
        (((summable_rmThetaAbDeriv_term he hn a b w ζ).mul_left _).add
          ((summable_rmThetaTerm he hn ζ a _).mul_left _)).mul_left _]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [tsum_mul_left, ((summable_rmThetaAbDeriv_term he hn a b w ζ).mul_left _).tsum_add
        ((summable_rmThetaTerm he hn ζ a _).mul_left _), tsum_mul_left, tsum_mul_left]; rfl
    have hdR : pref * (∑' η : dualOneZ F,
        (2 * Real.pi * Complex.I * ∑ w, (realEmb w (η : F) : ℂ) * (realEmb w v : ℂ)) * rterm η 0) =
        (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) *
          (pref * ∑' η : dualOneZ F, (realEmb w (η : F) : ℂ) * r0 η) := by
      have hr0_eq (η) : rterm η 0 = r0 η := by dsimp only [rterm, r0]; simp
      have hrew (η : dualOneZ F) :
          (2 * Real.pi * Complex.I * ∑ w, (realEmb w (η : F) : ℂ) * (realEmb w v : ℂ)) * rterm η 0 =
          (2 * Real.pi * Complex.I) * ∑ w, (realEmb w v : ℂ) *
          ((realEmb w (η : F) : ℂ) * r0 η) := by
        rw [hr0_eq, mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [tsum_congr hrew, tsum_mul_left,
        Summable.tsum_finsetSum fun w _ ↦ (hsumm_ηr w).mul_left _,
        mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [tsum_mul_left, mul_left_comm]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hsum_eq := mul_left_cancel₀ h2pi (hdL.symm.trans (hd.trans hdR))
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]; exact hsum_eq
  have hw₀ := sub_eq_zero.mp (eq_zero_of_sum_realEmb_eq_zero hlin w₀)
  have hp0 : rmThetaAb e n a b ζ = pref * ∑' η : dualOneZ F, r0 η :=
    rmThetaAb_e21_poisson1 he hn hM0 a b c hb_M0 τ
  have hsub_tsum : (∑' η : dualOneZ F, (realEmb w₀ ((η : F) - (n : F) * e * b) : ℂ) * r0 η) =
      (∑' η : dualOneZ F, (realEmb w₀ (η : F) : ℂ) * r0 η) - β w₀ * ∑' η : dualOneZ F, r0 η := by
    rw [← tsum_mul_left, ← (hsumm_ηr w₀).tsum_sub (hsumm_r0.mul_left _)]
    refine tsum_congr fun η ↦ ?_
    simp only [β, map_sub, map_mul, map_natCast, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast]; ring
  change rmThetaAbDeriv e n a b w₀ ζ = pref * (α w₀)⁻¹ *
    ∑' η : dualOneZ F, (realEmb w₀ ((η : F) - (n : F) * e * b) : ℂ) * r0 η
  rw [hsub_tsum]
  have hα_eq : α w₀ * rmThetaAbDeriv e n a b w₀ ζ =
      pref * ((∑' η : dualOneZ F, (realEmb w₀ (η : F) : ℂ) * r0 η) - β w₀ * ∑' η : dualOneZ F, r0 η) := by
    rw [hp0] at hw₀; linear_combination hw₀
  rw [mul_comm pref (α w₀)⁻¹, mul_assoc (α w₀)⁻¹, ← hα_eq, inv_mul_cancel_left₀ (hα_ne w₀)]

end HermiteDoublePoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
