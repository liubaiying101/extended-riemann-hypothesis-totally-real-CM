module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Absolute Convergence of `muTorsThetaQSeries` on `ℍ^F` (`MuTorsionQSeriesConv`)

Proves `isConvergentQSeries_muTorsThetaQSeries`: the formal `q`-series `muTorsThetaQSeries`
converges absolutely on `ℍ^F` to
`muTorsScaleFactor e r (muTorsRep t) τ * rmLevelThetaCoord (P.t c) e 1 r τ s (rmPeriodMap τ ![0, muTorsRep t])`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsQSeriesConv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma summable_norm_eF_muTors {e : F} (he : NumberField.IsTotallyPositive e)
    (a : F) (τ : HilbertHalfSpace F) :
    Summable (fun x : 𝓞 F ↦ ‖eF (((1 : F) / 2) * e * ((x : F) + a) ^ 2) τ‖) := by
  let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * (τ w).im, by simp [(τ w).im_pos]⟩
  refine (Complex.reCLM.summable (summable_rmThetaTerm he one_ne_zero τ_im a 0)).congr fun x ↦ ?_
  have hre : ‖eF (((1 : F) / 2) * e * ((x : F) + a) ^ 2) τ‖ =
      Real.exp (-Real.pi * (1 : ℝ) * ∑ w : InfinitePlace F,
        realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) := by
    rw [eF, Complex.norm_exp]; congr 1; rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show 2 * Real.pi * Complex.I *
        (((realEmb w (((1 : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (τ w : ℂ)) =
        ((2 * Real.pi * realEmb w (((1 : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) *
          (Complex.I * (τ w : ℂ)) by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_im, zero_mul, sub_zero, map_mul, map_div₀, map_one, map_pow,
      map_ofNat]; ring
  have him : rmThetaTerm e 1 τ_im a 0 x =
      (Real.exp (-Real.pi * (1 : ℝ) * ∑ w : InfinitePlace F,
        realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) : ℂ) := by
    rw [rmThetaTerm, Complex.ofReal_exp]; congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have htw : (τ_im w : ℂ) = Complex.I * ((τ w).im : ℂ) := rfl
    rw [htw, show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero, ← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]; ring
  rw [him, Complex.reCLM_apply, Complex.ofReal_re, hre]

/-- Absolute convergence of `muTorsThetaQSeries` on `ℍ^F` to
`muTorsScaleFactor ... τ * rmLevelThetaCoord ... s (rmPeriodMap τ ![0, muTorsRep t])`. -/
theorem isConvergentQSeries_muTorsThetaQSeries (P : PolarizationData F) (c : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ}
    (hr : Odd r) (i M_big : ℕ) [Finite (RMLevelIndex (P.t c) e (r * r * 1))]
    (hMT_odd : Odd (Nat.card (RMLevelIndex (P.t c) e (r * r * 1))))
    (hMT_dvd : Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) ∣ M_big)
    (hN_dvd : torsNorm 𝔫 ∣ M_big) (hr_dvd : r ∣ M_big) (hM_ne : M_big ≠ 0)
    (t : MuTorsIdx P 𝔫 c) (s : RMLevelIndex (P.t c) e (r * r * 1)) :
    IsConvergentQSeries (muTorsThetaQSeries P c 𝔫 he hr i M_big t s (zetaBigComplex M_big))
      (fun τ ↦ muTorsScaleFactor e r (muTorsRep t) τ *
        rmLevelThetaCoord (P.t c) e 1 r τ s (rmPeriodMap τ ![0, muTorsRep t])) := by
  classical
  intro τ
  let N := r * r * 1
  let M_T := Nat.card (RMLevelIndex (P.t c) e N)
  let u₁ := muTorsRep t
  let v₀ := rmLevelU0 (P.t c) e N s
  let v₁ := rmLevelU1 (P.t c) e N s
  let xv : Fin 2 → F := ![0, u₁]
  let yv : Fin 2 → F := ![v₀, v₁]
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') one_ne_zero
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hM0 : (M_big : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne
  have hv0_int : (M_T : F) * v₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    have hv₀ : rmPeriodMap τ₀ yv ∈ rmDualLattice (P.t c) e N τ₀ :=
      (mem_rmDualLattice_periodMap_iff (P.t c) he0 hN0 τ₀ yv).mpr
        ⟨rmLevelU0_mem_dualIdeal0 (P.t c) e N s, rmLevelU1_mem_dualIdeal1 (P.t c) e N s⟩
    obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice (P.t c) he hN0 τ₀ hv₀
    have hMy : M_T • yv = y := rmPeriodMap_injective τ₀ (by rw [map_nsmul, hy_eq])
    have h1 := (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1
    rwa [← hMy, Pi.smul_apply, nsmul_eq_mul] at h1
  have hv0_P : (N : F) * e * v₀ ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
    mul_rmLevelU0_mem_P (P.t c) he0 hN0 s
  have hv1_dual : (N : F) * e * v₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    mul_rmLevelU1_mem_dual (P.t c) he0 hN0 s
  have hu1_dual : (torsNorm 𝔫 : F) * u₁ ∈ muTorsDualIdeal P c :=
    muTorsRep_torsNorm_mem P 𝔫 c t
  have htr1 (a b : F) (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (hb : b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      (((Algebra.trace ℚ F (a * b)).num : ℤ) : ℂ) = ∑ w : InfinitePlace F, (realEmb w (a * b) : ℂ) := by
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) (rat_num_of_trace_mem_dual_one ha hb); push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  have htrP (a b : F) (ha : a ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F))
      (hb : b ∈ muTorsDualIdeal P c) :
      (((Algebra.trace ℚ F (a * b)).num : ℤ) : ℂ) = ∑ w : InfinitePlace F, (realEmb w (a * b) : ℂ) := by
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) (trace_mem_int_num P c ha hb); push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  let C_pre : ℂ := (rmRescaledMult (P.t c) e 1 r τ (rmPeriodMap τ yv))⁻¹ *
      Complex.exp (∑ w : InfinitePlace F, ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w v₀ : ℝ) : ℂ) *
        Complex.I * (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2))
  have hgauss_smul (u : RMComplexSpace F) : rmGaussFactor e 1 τ ((r : ℂ) • u) = rmGaussFactor e N τ u := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by push_cast [N]; ring
  have hgauss_cancel : (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
      (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ xv) +
        rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ yv) / 2)) *
        rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv)) =
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w v₀ : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2)) := by
    rw [rmGaussFactor_add]
    have hnz : rmGaussFactor e N τ (rmPeriodMap τ xv) ≠ 0 := Complex.exp_ne_zero _
    rw [show ∀ a b : ℂ, (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
        (a * (b * rmGaussFactor e N τ (rmPeriodMap τ xv))) = a * b from
      fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hconj : rmPeriodMap τ yv w - starRingEnd ℂ (rmPeriodMap τ yv w) =
        (realEmb w v₀ : ℂ) * (2 * Complex.I * ((τ w).im : ℂ)) := by
      have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
        rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, yv, Matrix.cons_val_zero,
        Matrix.cons_val_one, htau, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [show -(↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (rmPeriodMap τ yv w) *
            rmPeriodMap τ xv w + ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
            starRingEnd ℂ (rmPeriodMap τ yv w) * rmPeriodMap τ yv w / 2) +
          ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
            (rmPeriodMap τ yv w * rmPeriodMap τ xv w + rmPeriodMap τ yv w ^ 2 / 2) =
        ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
          ((rmPeriodMap τ yv w - starRingEnd ℂ (rmPeriodMap τ yv w)) *
            (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2)) by ring, hconj]
    push_cast; field_simp [him]
  have hval : muTorsScaleFactor e r u₁ τ * rmLevelThetaCoord (P.t c) e 1 r τ s (rmPeriodMap τ xv) =
      C_pre * rmClassicalTheta e 1 τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) := by
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat (P.t c) e 1)
    have hcl : rmClassicalTheta e 1 τ (rmThetaLift (P.t c) e 1 0) ((r : ℂ) • (rmPeriodMap τ xv + rmPeriodMap τ yv)) =
        rmClassicalTheta e 1 τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) := by
      rw [← map_add]; simpa [hx₀] using rmClassicalTheta_add_int e 1 τ 0 x₀ ((r : ℂ) • rmPeriodMap τ (xv + yv))
    have hl2 : rmLevelLift (P.t c) e (r * r * 1) τ s = rmPeriodMap τ yv := rfl
    change (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
        rmLevelThetaCoord (P.t c) e 1 r τ s (rmPeriodMap τ xv) = _
    simp only [rmLevelThetaCoord, hl2, Pi.smul_apply, smul_eq_mul,
      thetaShift_apply_apply, rmLagTheta0, rmThetaCoord, hgauss_smul, hcl]
    change (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
        ((rmRescaledMult (P.t c) e 1 r τ (rmPeriodMap τ yv))⁻¹ *
          (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ xv) +
            rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ yv) / 2)) *
            (rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv) *
              rmClassicalTheta e 1 τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv))))) = _
    rw [show (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ * ((rmRescaledMult (P.t c) e 1 r τ (rmPeriodMap τ yv))⁻¹ *
          (Complex.exp _ * (rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv) *
            rmClassicalTheta e 1 τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv))))) =
        (rmRescaledMult (P.t c) e 1 r τ (rmPeriodMap τ yv))⁻¹ * ((rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
          (Complex.exp _ * rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv))) *
          rmClassicalTheta e 1 τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) by ring, hgauss_cancel]
  have hrm : (rmRescaledMult (P.t c) e 1 r τ (rmPeriodMap τ yv))⁻¹ =
      Complex.exp (-Real.pi * Complex.I * (M_T : ℂ) * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ)) := by
    simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1
    have hxy : ∑ w : InfinitePlace F, (((N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ yv) *
        rmCoordY τ w (rmPeriodMap τ yv) : ℝ) : ℂ) =
        (N : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [(rmCoord_rmPeriodMap τ yv w).1, (rmCoord_rmPeriodMap τ yv w).2]; simp [yv, map_mul]; ring
    rw [hxy]; ring
  have hterm (x : 𝓞 F) : C_pre * rmThetaTerm e 1 τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) x =
      ((zetaBigComplex M_big ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x : ℂˣ) : ℂ) *
        eF (muTorsQuadExp (P.t c) e r s x) τ := by
    let S_vv : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ)
    let S_vu : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * v₀ * u₁) : ℂ)
    let S_xu : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * u₁) : ℂ)
    let S_xv : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * v₁) : ℂ)
    have h1 : (((Algebra.trace ℚ F (((M_T : F) * v₀) * (((N : F) * e) * v₁))).num : ℤ) : ℂ) =
        (M_T : ℂ) * (N : ℂ) * S_vv := by
      rw [htr1 _ _ hv0_int hv1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have h2 : (((Algebra.trace ℚ F (((N : F) * e * v₀) * ((torsNorm 𝔫 : F) * u₁))).num : ℤ) : ℂ) =
        (N : ℂ) * (torsNorm 𝔫 : ℂ) * S_vu := by
      rw [htrP _ _ hv0_P hu1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have hxeP : (x : F) * e ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (x : F) * e = x • e by rw [Algebra.smul_def]]
      exact Submodule.smul_mem _ x he.1
    have h3 : (((Algebra.trace ℚ F (((x : F) * e) * ((torsNorm 𝔫 : F) * u₁))).num : ℤ) : ℂ) =
        (torsNorm 𝔫 : ℂ) * S_xu := by
      rw [htrP _ _ hxeP hu1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have h4 : (((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * v₁))).num : ℤ) : ℂ) =
        (N : ℂ) * S_xv := by
      rw [htr1 _ _ ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) hv1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have hMT2 : (M_T : ℂ) = 2 * ((M_T / 2 : ℕ) : ℂ) + 1 := by
      dsimp only [M_T] at *
      exact_mod_cast (show Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) =
          2 * (Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) / 2) + 1 by
        have := Nat.div_add_mod (Nat.card (RMLevelIndex (P.t c) e (r * r * 1))) 2
        have := Nat.odd_iff.mp hMT_odd; omega)
    have hdiv1 : ((M_big / M_T : ℕ) : ℂ) * (M_T : ℂ) = (M_big : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hMT_dvd
    have hdiv2 : ((M_big / torsNorm 𝔫 : ℕ) : ℂ) * (torsNorm 𝔫 : ℂ) = (M_big : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hN_dvd
    have hdiv4 : ((M_big / r : ℕ) : ℂ) * (r : ℂ) = (M_big : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hr_dvd
    have hζ : ((zetaBigComplex M_big ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x : ℂˣ) : ℂ) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M_T / 2 : ℕ) : ℂ) * (N : ℂ) * S_vv +
          2 * Real.pi * Complex.I * (N : ℂ) * S_vu +
          2 * Real.pi * Complex.I * (r : ℂ) * (S_xu + S_xv)) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaBigComplex, Units.val_mk0, ← Complex.exp_intCast_mul]; congr 1
      dsimp only [muTorsPhaseInt]
      rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_mul,
        Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, Nat.cast_mul (M_big / M_T), Nat.cast_mul (M_big / torsNorm 𝔫) r]
      dsimp only [M_T, N, v₀, v₁, u₁] at h1 h2 h3 h4 hdiv1 hdiv2 hdiv4
      rw [h1, h2, h3, h4]
      have hNc : ((r * r * 1 : ℕ) : ℂ) = (r : ℂ) * (r : ℂ) := by push_cast; ring
      have ht1 : ((M_big / Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) : ℕ) : ℂ) *
          ((Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) / 2 : ℕ) : ℂ) *
          ((Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) : ℂ) * ((r * r * 1 : ℕ) : ℂ) * S_vv) =
          (M_big : ℂ) * (((Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) / 2 : ℕ) : ℂ) *
            ((r * r * 1 : ℕ) : ℂ) * S_vv) := by
        linear_combination (((Nat.card (RMLevelIndex (P.t c) e (r * r * 1)) / 2 : ℕ) : ℂ) *
          ((r * r * 1 : ℕ) : ℂ) * S_vv) * hdiv1
      have ht2 : ((M_big / torsNorm 𝔫 : ℕ) : ℂ) *
          (((r * r * 1 : ℕ) : ℂ) * (torsNorm 𝔫 : ℂ) * S_vu) =
          (M_big : ℂ) * (((r * r * 1 : ℕ) : ℂ) * S_vu) := by
        linear_combination (((r * r * 1 : ℕ) : ℂ) * S_vu) * hdiv2
      have ht3 : ((M_big / torsNorm 𝔫 : ℕ) : ℂ) * (r : ℂ) * ((torsNorm 𝔫 : ℂ) * S_xu) =
          (M_big : ℂ) * ((r : ℂ) * S_xu) := by
        linear_combination ((r : ℂ) * S_xu) * hdiv2
      have ht4 : ((M_big / r : ℕ) : ℂ) * (((r * r * 1 : ℕ) : ℂ) * S_xv) =
          (M_big : ℂ) * ((r : ℂ) * S_xv) := by
        rw [hNc]; linear_combination ((r : ℂ) * S_xv) * hdiv4
      rw [neg_mul, ht1, ht2, ht3, ht4]; field_simp [hM0]; ring
    dsimp only [C_pre]; rw [hrm, rmThetaTerm, hζ, eF, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [S_vv, S_vu, S_xu, S_xv, Pi.smul_apply, smul_eq_mul, add_zero, muTorsQuadExp,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxw : rmPeriodMap τ xv w = (realEmb w u₁ : ℂ) := by
      simp [rmPeriodMap, xv]
    have hyw : rmPeriodMap τ yv w = (realEmb w v₀ : ℂ) * (τ w : ℂ) + (realEmb w v₁ : ℂ) := rfl
    have hxyw : rmPeriodMap τ (xv + yv) w =
        (realEmb w v₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ + realEmb w v₁ : ℂ) := by
      rw [map_add, Pi.add_apply, hxw, hyw]; ring
    rw [hMT2, hxw, hyw, hxyw]
    simp only [N, v₀, map_mul, map_div₀, map_add, map_pow, map_one, map_ofNat, map_natCast]
    push_cast; ring
  have hsum_x : HasSum (fun x : 𝓞 F ↦
      ((zetaBigComplex M_big ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x : ℂˣ) : ℂ) *
        eF (muTorsQuadExp (P.t c) e r s x) τ)
      (muTorsScaleFactor e r (muTorsRep t) τ *
        rmLevelThetaCoord (P.t c) e 1 r τ s (rmPeriodMap τ ![0, muTorsRep t])) := by
    rw [hval, rmClassicalTheta]
    exact ((summable_rmThetaTerm he.2.1 one_ne_zero τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv))).hasSum.mul_left
      C_pre).congr_fun fun x ↦ (hterm x).symm
  have hζ1 (x : 𝓞 F) :
      ‖((zetaBigComplex M_big ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]; dsimp [zetaBigComplex]
    rw [show 2 * Real.pi * Complex.I / (M_big : ℂ) = ((2 * Real.pi / (M_big : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow]
  have hnorm_x : Summable (fun x : 𝓞 F ↦
      ‖((zetaBigComplex M_big ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x : ℂˣ) : ℂ) *
        eF (muTorsQuadExp (P.t c) e r s x) τ‖) :=
    (summable_norm_eF_muTors he.2.1 ((r : F) * v₀) τ).congr fun x ↦ by
      rw [norm_mul, hζ1, one_mul]; rfl
  let proj : 𝓞 F → PosSupport (rmLevelLiftQLattice (P.t c) he odd_one hr i) :=
    fun x ↦ ⟨muTorsQuadExp (P.t c) e r s x, muTorsQuadExp_mem_posSupport (P.t c) he hr i s x⟩
  let f := muTorsThetaQSeries P c 𝔫 he hr i M_big t s (zetaBigComplex M_big)
  let c_fun : 𝓞 F → ℂ := fun x ↦ ((zetaBigComplex M_big ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x : ℂˣ) : ℂ)
  have hfib_sum (ν : PosSupport (rmLevelLiftQLattice (P.t c) he odd_one hr i)) {α : Type}
      [AddCommMonoid α] [TopologicalSpace α] (g : 𝓞 F → α) :
      HasSum (fun y : {x // proj x = ν} ↦ g y.1)
        (∑ x ∈ (finite_muTorsQuadExp_fiber (P.t c) he.2.1 r s ν.1).toFinset, g x) := by
    have : Finite {x // proj x = ν} :=
      ((finite_muTorsQuadExp_fiber (P.t c) he.2.1 r s ν.1).subset
        (t := {x | proj x = ν}) fun x hx ↦ congrArg Subtype.val hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _
    let eqv : {x // proj x = ν} ≃ (finite_muTorsQuadExp_fiber (P.t c) he.2.1 r s ν.1).toFinset :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← (Fintype.sum_equiv eqv (fun y ↦ g y.1) (fun x ↦ g x.1) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort _ g)]
    exact hasSum_fintype _
  have hfib_eq (ν : PosSupport (rmLevelLiftQLattice (P.t c) he odd_one hr i)) :
      ∑ x ∈ (finite_muTorsQuadExp_fiber (P.t c) he.2.1 r s ν.1).toFinset,
          c_fun x * eF (muTorsQuadExp (P.t c) e r s x) τ = f.coeff ν * eF ν.1 τ := by
    change _ = (∑ x ∈ _, c_fun x) * eF ν.1 τ; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ν ↦ hfib_eq ν ▸ norm_sum_le _ _)
    (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm_x.hasSum).sigma
      fun ν ↦ hfib_sum ν fun x ↦ ‖c_fun x * eF (muTorsQuadExp (P.t c) e r s x) τ‖).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hsum_x).sigma
      fun ν ↦ by rw [← hfib_eq ν]; exact hfib_sum ν fun x ↦ c_fun x * eF (muTorsQuadExp (P.t c) e r s x) τ⟩

end MuTorsQSeriesConv

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
