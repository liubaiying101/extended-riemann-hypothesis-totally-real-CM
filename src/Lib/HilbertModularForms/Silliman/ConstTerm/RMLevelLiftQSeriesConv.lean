module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Absolute Convergence of `rmLevelLiftQSeries` on `ℍ^F`

Proves `isConvergentQSeries_rmLevelLiftQSeries`: the formal `q`-series `rmLevelLiftQSeries`
converges absolutely on `ℍ^F` to `rmLevelScaleFactor ... ω τ * rmLevelThetaCoord ... s (rmLevelLift ... ω)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section LevelLiftQSeriesConv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma summable_norm_eF_quadExp' {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ}
    (hn : n ≠ 0) (a : F) (τ : HilbertHalfSpace F) :
    Summable (fun x : 𝓞 F ↦ ‖eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖) := by
  let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * (τ w).im, by simp [(τ w).im_pos]⟩
  refine (Complex.reCLM.summable (summable_rmThetaTerm he hn τ_im a 0)).congr fun x ↦ ?_
  have hre : ‖eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖ =
      Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F, realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) := by
    rw [eF, Complex.norm_exp]; congr 1; rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show 2 * Real.pi * Complex.I * (((realEmb w (((n : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (τ w : ℂ)) =
        ((2 * Real.pi * realEmb w (((n : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (Complex.I * (τ w : ℂ))
      by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_im, zero_mul, sub_zero, map_mul, map_div₀, map_natCast, map_pow, map_ofNat]; ring
  have him : rmThetaTerm e n τ_im a 0 x =
      (Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F, realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) : ℂ) := by
    rw [rmThetaTerm, Complex.ofReal_exp]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have htw : (τ_im w : ℂ) = Complex.I * ((τ w).im : ℂ) := rfl
    rw [htw, show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero, ← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]; ring
  rw [him, Complex.reCLM_apply, Complex.ofReal_re, hre]

theorem isConvergentQSeries_rmLevelLiftQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
    IsConvergentQSeries (rmLevelLiftQSeries P he hn hr i ω s (zetaLevelComplex' P e n r i))
      (fun τ ↦ rmLevelScaleFactor P e n r i ω τ *
        rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
  classical
  intro τ
  let N := r * r * n; let N' := r ^ i * N
  let M_T := Nat.card (RMLevelIndex P e N); let M' := Nat.card (RMLevelIndex P e N')
  let u₀ := rmLevelU0 P e N' ω; let u₁ := rmLevelU1 P e N' ω
  let v₀ := rmLevelU0 P e N s; let v₁ := rmLevelU1 P e N s
  let xv : Fin 2 → F := ![u₀, u₁]; let yv : Fin 2 → F := ![v₀, v₁]
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN'0 : N' ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hMT_card : M_T = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN0
  have hM'_card : M' = (N' ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN'0
  have hMT_odd : Odd M_T := by rw [hMT_card]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM'_odd : Odd M' := by rw [hM'_card]; exact ((hr.pow.mul ((hr.mul hr).mul hn)).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM'0 : (M' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM'_odd.pos.ne'
  have hg_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hM'_eq : M' = r ^ (2 * Module.finrank ℚ F * i) * M_T := by
    rw [hM'_card, hMT_card]; dsimp only [N']
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show i * (Module.finrank ℚ F * 2) = 2 * Module.finrank ℚ F * i by ring]; ring
  have hMT_dvd : M_T ∣ M' := ⟨r ^ (2 * Module.finrank ℚ F * i), by rw [hM'_eq, mul_comm]⟩
  have hMTri_dvd : M_T * r ^ i ∣ M' := by
    rw [hM'_eq, mul_comm M_T]; exact mul_dvd_mul (pow_dvd_pow r (by nlinarith)) dvd_rfl
  have hri1_dvd : r ^ (i + 1) ∣ M' := by
    have h1 : r ^ (i + 1) ∣ N' := ⟨r * n, by dsimp only [N', N]; rw [pow_succ]; ring⟩
    have h2 : N' ∣ M' := by
      rw [hM'_card]; exact dvd_trans (dvd_pow_self N' hg_pos.ne') (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero))
    exact dvd_trans h1 h2
  have hr_dvd : r ∣ M' := dvd_trans (dvd_pow_self r (Nat.succ_ne_zero i)) hri1_dvd
  have hv0_int : (M_T : F) * v₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    have hv₀ : rmPeriodMap τ₀ yv ∈ rmDualLattice P e N τ₀ :=
      (mem_rmDualLattice_periodMap_iff P he0 hN0 τ₀ yv).mpr ⟨rmLevelU0_mem_dualIdeal0 P e N s, rmLevelU1_mem_dualIdeal1 P e N s⟩
    obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ₀ hv₀
    have hMy : M_T • yv = y := rmPeriodMap_injective τ₀ (by rw [map_nsmul, hy_eq])
    have h1 := (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1
    rwa [← hMy, Pi.smul_apply, nsmul_eq_mul] at h1
  have hu1_dual := mul_rmLevelU1_mem_dual P he0 hN'0 ω
  have hv1_dual := mul_rmLevelU1_mem_dual P he0 hN0 s
  have hgauss_smul (u : RMComplexSpace F) : rmGaussFactor e n τ ((r : ℂ) • u) = rmGaussFactor e N τ u := by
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
    rw [show ∀ a b : ℂ, (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ * (a * (b * rmGaussFactor e N τ (rmPeriodMap τ xv))) = a * b
      from fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hconj : rmPeriodMap τ yv w - starRingEnd ℂ (rmPeriodMap τ yv w) =
        (realEmb w v₀ : ℂ) * (2 * Complex.I * ((τ w).im : ℂ)) := by
      have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, yv, Matrix.cons_val_zero, Matrix.cons_val_one, htau,
        map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [show -(↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (rmPeriodMap τ yv w) * rmPeriodMap τ xv w +
          ↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (rmPeriodMap τ yv w) * rmPeriodMap τ yv w / 2) +
        ↑(Real.pi * ↑N * realEmb w e / (τ w).im) * (rmPeriodMap τ yv w * rmPeriodMap τ xv w + rmPeriodMap τ yv w ^ 2 / 2) =
      ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
        ((rmPeriodMap τ yv w - starRingEnd ℂ (rmPeriodMap τ yv w)) * (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2)) by ring, hconj]
    push_cast; field_simp [him]
  let C_pre : ℂ := Complex.exp (Real.pi * Complex.I * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ)) *
      (rmRescaledMult P e n r τ (rmPeriodMap τ yv))⁻¹ *
      Complex.exp (∑ w : InfinitePlace F, ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w v₀ : ℝ) : ℂ) *
        Complex.I * (rmPeriodMap τ xv w + rmPeriodMap τ yv w / 2))
  have hval : rmLevelScaleFactor P e n r i ω τ * rmLevelThetaCoord P e n r τ s (rmLevelLift P e N' τ ω) =
      C_pre * rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) := by
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
    have hcl : rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • (rmPeriodMap τ xv + rmPeriodMap τ yv)) =
        rmClassicalTheta e n τ 0 ((r : ℂ) • (rmPeriodMap τ xv + rmPeriodMap τ yv)) := by
      simpa [hx₀] using rmClassicalTheta_add_int e n τ 0 x₀ ((r : ℂ) • (rmPeriodMap τ xv + rmPeriodMap τ yv))
    have hl1 : rmLevelLift P e (r ^ i * (r * r * n)) τ ω = rmPeriodMap τ xv := rfl
    have hl2 : rmLevelLift P e (r * r * n) τ s = rmPeriodMap τ yv := rfl
    change rmLevelScaleFactor P e n r i ω τ * rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) = _
    simp only [rmLevelScaleFactor, rmLevelThetaCoord, hl1, hl2, Pi.smul_apply, smul_eq_mul,
      thetaShift_apply_apply, rmLagTheta0, rmThetaCoord, hgauss_smul, map_add, hcl]
    change (rmGaussFactor e N τ (rmPeriodMap τ xv))⁻¹ *
        Complex.exp (Real.pi * Complex.I * (N : ℂ) * ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ)) *
        ((rmRescaledMult P e n r τ (rmPeriodMap τ yv))⁻¹ *
          (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ xv) +
            rmAutomorphyForm e N τ (rmPeriodMap τ yv) (rmPeriodMap τ yv) / 2)) *
            (rmGaussFactor e N τ (rmPeriodMap τ xv + rmPeriodMap τ yv) *
              rmClassicalTheta e n τ 0 ((r : ℂ) • (rmPeriodMap τ xv + rmPeriodMap τ yv))))) = _
    rw [show ∀ a b c d e f : ℂ, a * b * (c * (d * (e * f))) = b * c * (a * (d * e)) * f from
      fun _ _ _ _ _ _ ↦ by ring, hgauss_cancel]
  have hrm : (rmRescaledMult P e n r τ (rmPeriodMap τ yv))⁻¹ =
      Complex.exp (-Real.pi * Complex.I * (M_T : ℂ) * (N : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ)) := by
    simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1
    have hxy : ∑ w : InfinitePlace F, (((N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ yv) *
        rmCoordY τ w (rmPeriodMap τ yv) : ℝ) : ℂ) = (N : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [(rmCoord_rmPeriodMap τ yv w).1, (rmCoord_rmPeriodMap τ yv w).2]; simp [yv, map_mul]; ring
    rw [hxy]; ring
  have htr (a b : F) (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (hb : b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      (((Algebra.trace ℚ F (a * b)).num : ℤ) : ℂ) = ∑ w : InfinitePlace F, (realEmb w (a * b) : ℂ) := by
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) (rat_num_of_trace_mem_dual_one ha hb); push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  have hterm (x : 𝓞 F) : C_pre * rmThetaTerm e n τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv)) x =
      ((zetaLevelComplex' P e n r i ^ rmLevelLiftPhaseInt P e n r i ω s x : ℂˣ) : ℂ) *
        eF (rmLevelLiftQuadExp P e n r i ω s x) τ := by
    let S_vv : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * v₀ * v₁) : ℂ)
    let S_vu : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * v₀ * u₁) : ℂ)
    let S_xu : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * u₁) : ℂ)
    let S_xv : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * v₁) : ℂ)
    have h1 : (((Algebra.trace ℚ F (((M_T : F) * v₀) * (((N : F) * e) * v₁))).num : ℤ) : ℂ) = (M_T : ℂ) * (N : ℂ) * S_vv := by
      rw [htr _ _ hv0_int hv1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have h2 : (((Algebra.trace ℚ F (((M_T : F) * v₀) * (((N' : F) * e) * u₁))).num : ℤ) : ℂ) = (M_T : ℂ) * (N' : ℂ) * S_vu := by
      rw [htr _ _ hv0_int hu1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have h3 : (((Algebra.trace ℚ F ((x : F) * (((N' : F) * e) * u₁))).num : ℤ) : ℂ) = (N' : ℂ) * S_xu := by
      rw [htr _ _ ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) hu1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have h4 : (((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * v₁))).num : ℤ) : ℂ) = (N : ℂ) * S_xv := by
      rw [htr _ _ ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) hv1_dual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_natCast]; push_cast; ring
    have hMT2 : (M_T : ℂ) = 2 * ((M_T / 2 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (show M_T = 2 * (M_T / 2) + 1 by have := Nat.div_add_mod M_T 2; have := Nat.odd_iff.mp hMT_odd; omega)
    have hdiv1 : ((M' / M_T : ℕ) : ℂ) * (M_T : ℂ) = (M' : ℂ) := by exact_mod_cast Nat.div_mul_cancel hMT_dvd
    have hdiv2 : ((M' / (M_T * r ^ i) : ℕ) : ℂ) * ((M_T : ℂ) * (r : ℂ) ^ i) = (M' : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hMTri_dvd
    have hdiv3 : ((M' / r ^ (i + 1) : ℕ) : ℂ) * (r : ℂ) ^ (i + 1) = (M' : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hri1_dvd
    have hdiv4 : ((M' / r : ℕ) : ℂ) * (r : ℂ) = (M' : ℂ) := by exact_mod_cast Nat.div_mul_cancel hr_dvd
    have hζ : ((zetaLevelComplex' P e n r i ^ rmLevelLiftPhaseInt P e n r i ω s x : ℂˣ) : ℂ) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M_T / 2 : ℕ) : ℂ) * (N : ℂ) * S_vv +
          2 * Real.pi * Complex.I * (N : ℂ) * S_vu +
          2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * (S_xu + S_xv)) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaLevelComplex', Units.val_mk0, ← Complex.exp_intCast_mul]; congr 1
      dsimp only [rmLevelLiftPhaseInt]
      rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_mul, Int.cast_mul,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
      dsimp only [M', M_T, N', N, u₁, v₀, v₁] at h1 h2 h3 h4 hM'0 hdiv1 hdiv2 hdiv3 hdiv4
      rw [h1, h2, h3, h4]
      have hN'c : ((r ^ i * (r * r * n) : ℕ) : ℂ) = (r : ℂ) ^ i * ((r * r * n : ℕ) : ℂ) := by push_cast; ring
      have hN'c2 : ((r ^ i * (r * r * n) : ℕ) : ℂ) = (r : ℂ) ^ (i + 1) * ((r : ℂ) * (n : ℂ)) := by
        rw [pow_succ]; push_cast; ring
      have hNc : ((r * r * n : ℕ) : ℂ) = (r : ℂ) * ((r : ℂ) * (n : ℂ)) := by push_cast; ring
      have ht1 : ((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) / Nat.card (RMLevelIndex P e (r * r * n)) : ℕ) : ℂ) *
          ((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) * ((Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * ((r * r * n : ℕ) : ℂ) * S_vv) =
          (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) * (((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * S_vv) := by
        linear_combination (((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * S_vv) * hdiv1
      have ht2 : ((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) / (Nat.card (RMLevelIndex P e (r * r * n)) * r ^ i) : ℕ) : ℂ) *
          ((Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * ((r ^ i * (r * r * n) : ℕ) : ℂ) * S_vu) =
          (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) * (((r * r * n : ℕ) : ℂ) * S_vu) := by
        rw [hN'c]; linear_combination (((r * r * n : ℕ) : ℂ) * S_vu) * hdiv2
      have ht3 : ((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) / r ^ (i + 1) : ℕ) : ℂ) *
          (((r ^ i * (r * r * n) : ℕ) : ℂ) * S_xu) =
          (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) * ((r : ℂ) * (n : ℂ) * S_xu) := by
        rw [hN'c2]; linear_combination ((r : ℂ) * (n : ℂ) * S_xu) * hdiv3
      have ht4 : ((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) / r : ℕ) : ℂ) *
          (((r * r * n : ℕ) : ℂ) * S_xv) =
          (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) * ((r : ℂ) * (n : ℂ) * S_xv) := by
        rw [hNc]; linear_combination ((r : ℂ) * (n : ℂ) * S_xv) * hdiv4
      rw [neg_mul, ht1, ht2, ht3, ht4]; field_simp [hM'0]; ring
    dsimp only [C_pre]; rw [hrm, rmThetaTerm, hζ, eF, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [S_vv, S_vu, S_xu, S_xv, Pi.smul_apply, smul_eq_mul, add_zero, rmLevelLiftQuadExp,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxw : rmPeriodMap τ xv w = (realEmb w u₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ : ℂ) := rfl
    have hyw : rmPeriodMap τ yv w = (realEmb w v₀ : ℂ) * (τ w : ℂ) + (realEmb w v₁ : ℂ) := rfl
    have hxyw : rmPeriodMap τ (xv + yv) w = (realEmb w u₀ + realEmb w v₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ + realEmb w v₁ : ℂ) := by
      rw [map_add, Pi.add_apply, hxw, hyw]; ring
    rw [hMT2, hxw, hyw, hxyw]
    simp only [N, u₀, v₀, map_mul, map_div₀, map_natCast, map_pow, map_add, map_ofNat]
    push_cast; ring
  have hsum_x : HasSum (fun x : 𝓞 F ↦ ((zetaLevelComplex' P e n r i ^ rmLevelLiftPhaseInt P e n r i ω s x : ℂˣ) : ℂ) *
      eF (rmLevelLiftQuadExp P e n r i ω s x) τ)
      (rmLevelScaleFactor P e n r i ω τ * rmLevelThetaCoord P e n r τ s (rmLevelLift P e N' τ ω)) := by
    rw [hval, rmClassicalTheta]
    exact ((summable_rmThetaTerm he.2.1 hn.pos.ne' τ 0 ((r : ℂ) • rmPeriodMap τ (xv + yv))).hasSum.mul_left C_pre).congr_fun
      fun x ↦ (hterm x).symm
  have hζ1 (x : 𝓞 F) : ‖((zetaLevelComplex' P e n r i ^ rmLevelLiftPhaseInt P e n r i ω s x : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]; dsimp [zetaLevelComplex']
    rw [show 2 * Real.pi * Complex.I / (M' : ℂ) = ((2 * Real.pi / (M' : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_zpow]
  have hnorm_x : Summable (fun x : 𝓞 F ↦
      ‖((zetaLevelComplex' P e n r i ^ rmLevelLiftPhaseInt P e n r i ω s x : ℂˣ) : ℂ) *
        eF (rmLevelLiftQuadExp P e n r i ω s x) τ‖) :=
    (summable_norm_eF_quadExp' he.2.1 hn.pos.ne' ((r : F) * (u₀ + v₀)) τ).congr fun x ↦ by rw [norm_mul, hζ1, one_mul]; rfl
  let proj : 𝓞 F → PosSupport (rmLevelLiftQLattice P he hn hr i) :=
    fun x ↦ ⟨rmLevelLiftQuadExp P e n r i ω s x, rmLevelLiftQuadExp_mem_posSupport P he hn hr i ω s x⟩
  let f := rmLevelLiftQSeries P he hn hr i ω s (zetaLevelComplex' P e n r i)
  let c : 𝓞 F → ℂ := fun x ↦ ((zetaLevelComplex' P e n r i ^ rmLevelLiftPhaseInt P e n r i ω s x : ℂˣ) : ℂ)
  have hfib_sum (ν : PosSupport (rmLevelLiftQLattice P he hn hr i)) {α : Type} [AddCommMonoid α] [TopologicalSpace α]
      (g : 𝓞 F → α) : HasSum (fun y : {x // proj x = ν} ↦ g y.1)
        (∑ x ∈ (finite_rmLevelLiftQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset, g x) := by
    have : Finite {x // proj x = ν} :=
      ((finite_rmLevelLiftQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).subset
        (t := {x | proj x = ν}) fun x hx ↦ congrArg Subtype.val hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _
    let eqv : {x // proj x = ν} ≃ (finite_rmLevelLiftQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← (Fintype.sum_equiv eqv (fun y ↦ g y.1) (fun x ↦ g x.1) fun _ ↦ rfl).trans (Finset.sum_coe_sort _ g)]
    exact hasSum_fintype _
  have hfib_eq (ν : PosSupport (rmLevelLiftQLattice P he hn hr i)) :
      ∑ x ∈ (finite_rmLevelLiftQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset,
          c x * eF (rmLevelLiftQuadExp P e n r i ω s x) τ = f.coeff ν * eF ν.1 τ := by
    change _ = (∑ x ∈ _, c x) * eF ν.1 τ; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ν ↦ hfib_eq ν ▸ norm_sum_le _ _)
    (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm_x.hasSum).sigma
      fun ν ↦ hfib_sum ν fun x ↦ ‖c x * eF (rmLevelLiftQuadExp P e n r i ω s x) τ‖).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hsum_x).sigma
      fun ν ↦ by rw [← hfib_eq ν]; exact hfib_sum ν fun x ↦ c x * eF (rmLevelLiftQuadExp P e n r i ω s x) τ⟩

end LevelLiftQSeriesConv

end Lib.HilbertModularForms.Silliman.ConstTerm
