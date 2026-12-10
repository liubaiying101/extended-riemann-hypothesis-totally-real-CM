module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeries
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Complex Convergence of Level-`r^i r² n` Torsion Theta `q`-Series on `ℍ^F` (`M2b`)

Proves `isConvergentQSeries_rmLevelTorsionQSeries`: for every `ω : RMLevelIndex P e (r^i r² n)`
and `s : RMLevelIndex P e (r² n)`, the formal `q`-series `rmLevelTorsionQSeries` converges
absolutely on all of `HilbertHalfSpace F` to `rmLevelTorsionThetaCoord`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule New New.ThetaTori
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section TorsionConvergence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Absolute convergence of `rmLevelTorsionQSeries` on `ℍ^F` to `rmLevelTorsionThetaCoord`. -/
theorem isConvergentQSeries_rmLevelTorsionQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
    IsConvergentQSeries
      (rmLevelTorsionQSeries P he hn hr i ω s (zetaLevelTorsionComplex P e n r i))
      (fun τ ↦ rmLevelTorsionThetaCoord P e n r i τ ω s) := fun τ ↦ by
  let N := r * r * n; let N₁ := r ^ i * N
  let M := Nat.card (RMLevelIndex P e N); let M₁ := Nat.card (RMLevelIndex P e N₁)
  let u₀ := rmLevelU0 P e N s; let u₁ := rmLevelU1 P e N s
  let v₀ := rmLevelU0 P e N₁ ω; let v₁ := rmLevelU1 P e N₁ ω
  let xvec : Fin 2 → F := ![v₀, v₁]; let yvec : Fin 2 → F := ![u₀, u₁]
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN₁0 : N₁ ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have hdiv := card_rmLevelIndex_divisibilities P he hn hr i
  have hM_card : M = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN0
  have hM_odd : Odd M := by
    rw [hM_card]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM₁_pos : 0 < M₁ := by
    have _ : Finite (RMLevelIndex P e N₁) := finite_rmLevelIndex P he hN₁0
    exact Nat.card_pos
  have hM₁0 : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁_pos.ne'
  have hM_div2 : (M : ℂ) = 2 * ((M / 2 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (show M = 2 * (M / 2) + 1 by
      have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; omega)
  have hgauss_smul (u : RMComplexSpace F) :
      rmGaussFactor e n τ ((r : ℂ) • u) = rmGaussFactor e N τ u := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul, N]; congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by push_cast; ring
  have hgauss_cancel :
      (rmGaussFactor e N τ (rmPeriodMap τ xvec))⁻¹ *
        (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yvec) (rmPeriodMap τ xvec) +
          rmAutomorphyForm e N τ (rmPeriodMap τ yvec) (rmPeriodMap τ yvec) / 2)) *
          rmGaussFactor e N τ (rmPeriodMap τ xvec + rmPeriodMap τ yvec)) =
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap τ xvec w + rmPeriodMap τ yvec w / 2)) := by
    rw [rmGaussFactor_add]
    have hnz : rmGaussFactor e N τ (rmPeriodMap τ xvec) ≠ 0 := Complex.exp_ne_zero _
    rw [show ∀ a b : ℂ, (rmGaussFactor e N τ (rmPeriodMap τ xvec))⁻¹ *
        (a * (b * rmGaussFactor e N τ (rmPeriodMap τ xvec))) = a * b from
      fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hconj : rmPeriodMap τ yvec w - starRingEnd ℂ (rmPeriodMap τ yvec w) =
        (realEmb w u₀ : ℂ) * (2 * Complex.I * ((τ w).im : ℂ)) := by
      have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
        rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, yvec, Matrix.cons_val_zero,
        Matrix.cons_val_one, htau, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [show -(↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (rmPeriodMap τ yvec w) *
            rmPeriodMap τ xvec w + ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
            starRingEnd ℂ (rmPeriodMap τ yvec w) * rmPeriodMap τ yvec w / 2) +
          ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
            (rmPeriodMap τ yvec w * rmPeriodMap τ xvec w + rmPeriodMap τ yvec w ^ 2 / 2) =
        ↑(Real.pi * ↑N * realEmb w e / (τ w).im) *
          ((rmPeriodMap τ yvec w - starRingEnd ℂ (rmPeriodMap τ yvec w)) *
            (rmPeriodMap τ xvec w + rmPeriodMap τ yvec w / 2)) by ring, hconj]
    push_cast; field_simp [him]
  let C_pre : ℂ :=
    Complex.exp (Real.pi * Complex.I * (N : ℂ) *
      ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w v₀ : ℂ) ^ 2 * (τ w : ℂ)) *
    (rmRescaledMult P e n r τ (rmPeriodMap τ yvec))⁻¹ *
    Complex.exp (∑ w : InfinitePlace F,
      ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) *
        Complex.I * (rmPeriodMap τ xvec w + rmPeriodMap τ yvec w / 2))
  have hcoord : rmLevelTorsionThetaCoord P e n r i τ ω s =
      C_pre * rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ (xvec + yvec)) := by
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
    have hcl : rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • rmPeriodMap τ (xvec + yvec)) =
        rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ (xvec + yvec)) := by
      simpa [hx₀] using rmClassicalTheta_add_int e n τ 0 x₀ ((r : ℂ) • rmPeriodMap τ (xvec + yvec))
    have hlx : rmLevelLift P e N₁ τ ω = rmPeriodMap τ xvec := rfl
    have hly : rmLevelLift P e N τ s = rmPeriodMap τ yvec := rfl
    simp only [rmLevelTorsionThetaCoord, rmLevelTorsionScale, rmLevelThetaCoord, Pi.smul_apply,
      smul_eq_mul, thetaShift_apply_apply, rmLagTheta0, rmThetaCoord]
    change Complex.exp (Real.pi * Complex.I * (N : ℂ) *
          ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w v₀ : ℂ) ^ 2 * (τ w : ℂ)) *
        (rmGaussFactor e N τ (rmPeriodMap τ xvec))⁻¹ *
        ((rmRescaledMult P e n r τ (rmPeriodMap τ yvec))⁻¹ *
          (Complex.exp (-(rmAutomorphyForm e N τ (rmPeriodMap τ yvec) (rmPeriodMap τ xvec) +
            rmAutomorphyForm e N τ (rmPeriodMap τ yvec) (rmPeriodMap τ yvec) / 2)) *
          (rmGaussFactor e n τ ((r : ℂ) • (rmPeriodMap τ xvec + rmPeriodMap τ yvec)) *
            rmClassicalTheta e n τ (rmThetaLift P e n 0)
              ((r : ℂ) • (rmPeriodMap τ xvec + rmPeriodMap τ yvec))))) = _
    rw [hgauss_smul, ← map_add, hcl]
    rw [show ∀ E1 E2 a b c t : ℂ, E1 * E2 * (a * (b * (c * t))) =
        E1 * a * (E2 * (b * c)) * t from fun _ _ _ _ _ _ ↦ by ring]
    rw [map_add, hgauss_cancel, ← map_add]
  have hu0_int : (M : F) * u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    by_cases hs0 : s.1 = 0
    · simp [u₀, rmLevelU0, hs0, FractionalIdeal.zero_mem]
    · let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
      obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ₀
        ((mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ₀
          ![u₀, u₁]).mpr ⟨rmLevelU0_mem_dualIdeal0 P e N s, rmLevelU1_mem_dualIdeal1 P e N s⟩)
      have hy0 := congrFun (rmPeriodMap_injective τ₀ (a₁ := y) (a₂ := M • ![u₀, u₁])
        (by rw [hy_eq, map_nsmul])) 0
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.cons_val_zero] at hy0
      exact hy0 ▸ (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1
  have hdual (N' : ℕ) (hN' : N' ≠ 0) (t : RMLevelIndex P e N') :
      ((N' : F) * e) * rmLevelU1 P e N' t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU1_mem_dualIdeal1 P e N' t
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, _, hyz⟩ := h
    rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN')
      (ne_zero_of_isTotallyPositive he.2.1)), one_mul]
  have htr_c (a : F) (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (N' : ℕ) (hN' : N' ≠ 0) (t : RMLevelIndex P e N') :
      (((Algebra.trace ℚ F (a * (((N' : F) * e) * rmLevelU1 P e N' t))).num : ℤ) : ℂ) =
        (N' : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * a * rmLevelU1 P e N' t) : ℂ) := by
    have hmem : a * (((N' : F) * e) * rmLevelU1 P e N' t) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa only [one_mul] using FractionalIdeal.mul_mem_mul ha (hdual N' hN' t)
    have hq : ((Algebra.trace ℚ F (a * (((N' : F) * e) * rmLevelU1 P e N' t))).num : ℚ) =
        (N' : ℚ) * Algebra.trace ℚ F (e * a * rmLevelU1 P e N' t) := by
      rw [trace_int_dual_eq_num_cusp hmem, show a * (((N' : F) * e) * rmLevelU1 P e N' t) =
          (N' : ℚ) • (e * a * rmLevelU1 P e N' t) by rw [Rat.smul_def, Rat.cast_natCast]; ring,
        map_smul, smul_eq_mul]
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq
    push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  let Suu : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * u₀ * u₁) : ℂ)
  let Suv : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * u₀ * v₁) : ℂ)
  have hterm (x : 𝓞 F) :
      C_pre * rmThetaTerm e n τ 0 ((r : ℂ) • rmPeriodMap τ (xvec + yvec)) x =
        ((zetaLevelTorsionComplex P e n r i ^ rmLevelTorsionPhaseInt P e n r i ω s x : ℂˣ) : ℂ) *
          eF (rmLevelTorsionQuadExp P e n r i ω s x) τ := by
    let Sxv : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * v₁) : ℂ)
    let Sxu : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * u₁) : ℂ)
    have hrm : (rmRescaledMult P e n r τ (rmPeriodMap τ yvec))⁻¹ =
        Complex.exp (-Real.pi * Complex.I * (M : ℂ) * (N : ℂ) * Suu) := by
      simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      congr 1
      have hxy : ∑ w : InfinitePlace F,
          (((N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ yvec) *
            rmCoordY τ w (rmPeriodMap τ yvec) : ℝ) : ℂ) = (N : ℂ) * Suu := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [(rmCoord_rmPeriodMap τ yvec w).1, (rmCoord_rmPeriodMap τ yvec w).2]
        simp [yvec, map_mul]; ring
      rw [hxy]; ring
    have hζ : ((zetaLevelTorsionComplex P e n r i ^ rmLevelTorsionPhaseInt P e n r i ω s x : ℂˣ) : ℂ) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (N : ℂ) * Suu +
          2 * Real.pi * Complex.I * (N : ℂ) * Suv +
          2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * Sxv +
          2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * Sxu) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaLevelTorsionComplex, Units.val_mk0,
        ← Complex.exp_intCast_mul]
      congr 1
      have ht1 : (((Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * e) * u₁))).num : ℤ) : ℂ) =
          (N : ℂ) * ((M : ℂ) * Suu) := by
        have h := htr_c ((M : F) * u₀) hu0_int N hN0 s
        rw [h]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      have ht2 : (((Algebra.trace ℚ F (((M : F) * u₀) * (((N₁ : F) * e) * v₁))).num : ℤ) : ℂ) =
          (N₁ : ℂ) * ((M : ℂ) * Suv) := by
        have h := htr_c ((M : F) * u₀) hu0_int N₁ hN₁0 ω
        rw [h]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      have ht3 : (((Algebra.trace ℚ F ((x : F) * (((N₁ : F) * e) * v₁))).num : ℤ) : ℂ) =
          (N₁ : ℂ) * Sxv := htr_c (x : F) ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) N₁ hN₁0 ω
      have ht4 : (((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * u₁))).num : ℤ) : ℂ) =
          (N : ℂ) * Sxu := htr_c (x : F) ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) N hN0 s
      have hM1M : ((M₁ / M : ℕ) : ℂ) * (M : ℂ) = (M₁ : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hdiv.1
      have hM1Mri : ((M₁ / (M * r ^ i) : ℕ) : ℂ) * ((M : ℂ) * (r : ℂ) ^ i) = (M₁ : ℂ) := by
        have h := Nat.div_mul_cancel hdiv.2.1; exact_mod_cast h
      have hM1rri : ((M₁ / (r * r ^ i) : ℕ) : ℂ) * ((r : ℂ) * (r : ℂ) ^ i) = (M₁ : ℂ) := by
        have h := Nat.div_mul_cancel hdiv.2.2.1; exact_mod_cast h
      have hM1r : ((M₁ / r : ℕ) : ℂ) * (r : ℂ) = (M₁ : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hdiv.2.2.2
      have hN1_eq : (N₁ : ℂ) = (r : ℂ) ^ i * (N : ℂ) := by dsimp [N₁]; push_cast; ring
      have hN_eq : (N : ℂ) = (r : ℂ) * (r : ℂ) * (n : ℂ) := by dsimp [N]; push_cast; ring
      have hphase : (rmLevelTorsionPhaseInt P e n r i ω s x : ℂ) =
          (M₁ : ℂ) * (-((M / 2 : ℕ) : ℂ) * (N : ℂ) * Suu + (N : ℂ) * Suv +
            (r : ℂ) * (n : ℂ) * Sxv + (r : ℂ) * (n : ℂ) * Sxu) := by
        dsimp only [rmLevelTorsionPhaseInt]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        dsimp only [M, M₁, N, N₁, u₀, u₁, v₁] at ht1 ht2 ht3 ht4 hM1M hM1Mri hM1rri hM1r hN1_eq hN_eq ⊢
        rw [ht1, ht2, ht3, ht4, Nat.cast_mul]
        linear_combination
          -(((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) * ((r * r * n : ℕ) : ℂ) * Suu) * hM1M +
          (((r * r * n : ℕ) : ℂ) * Suv) * hM1Mri +
          ((r : ℂ) * (n : ℂ) * Sxv) * hM1rri +
          ((r : ℂ) * (n : ℂ) * Sxu) * hM1r +
          (((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) /
              (Nat.card (RMLevelIndex P e (r * r * n)) * r ^ i) : ℕ) : ℂ) *
            (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * Suv) * hN1_eq +
          (((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) / (r * r ^ i) : ℕ) : ℂ) * Sxv) *
            (hN1_eq.trans (by rw [hN_eq])) +
          (((Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) / r : ℕ) : ℂ) * Sxu) * hN_eq
      rw [hphase]
      change (M₁ : ℂ) * _ * (2 * Real.pi * Complex.I / (M₁ : ℂ)) = _
      field_simp [hM₁0]
    rw [hζ, show C_pre * rmThetaTerm e n τ 0 ((r : ℂ) • rmPeriodMap τ (xvec + yvec)) x =
        Complex.exp (Real.pi * Complex.I * (N : ℂ) *
            ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w v₀ : ℂ) ^ 2 * (τ w : ℂ)) *
          (rmRescaledMult P e n r τ (rmPeriodMap τ yvec))⁻¹ *
          Complex.exp (∑ w : InfinitePlace F,
            ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) *
              Complex.I * (rmPeriodMap τ xvec w + rmPeriodMap τ yvec w / 2)) *
          rmThetaTerm e n τ 0 ((r : ℂ) • rmPeriodMap τ (xvec + yvec)) x from rfl,
      hrm, rmThetaTerm, eF, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hsplit : ∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap τ xvec w + rmPeriodMap τ yvec w / 2) =
        2 * Real.pi * Complex.I * (N : ℂ) *
          (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) *
            ((realEmb w v₀ : ℂ) + (realEmb w u₀ : ℂ) / 2) * (τ w : ℂ)) +
        2 * Real.pi * Complex.I * (N : ℂ) * Suv +
        Real.pi * Complex.I * (N : ℂ) * Suu := by
      simp only [Suv, Suu, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change _ * Complex.I * ((realEmb w v₀ : ℂ) * (τ w : ℂ) + (realEmb w v₁ : ℂ) +
        ((realEmb w u₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ : ℂ)) / 2) = _
      simp only [map_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]; ring
    have htheta_sum : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((x : F) + 0) : ℂ) ^ 2 * (τ w : ℂ) +
          2 * (realEmb w ((x : F) + 0) : ℂ) * (((r : ℂ) • rmPeriodMap τ (xvec + yvec)) w)) =
        Real.pi * Complex.I * (n : ℂ) * ∑ w : InfinitePlace F, (realEmb w e : ℂ) *
          ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) *
            ((realEmb w v₀ : ℂ) + (realEmb w u₀ : ℂ))) * (τ w : ℂ) +
        2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * Sxv +
        2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * Sxu := by
      simp only [Sxv, Sxu, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change _ * (_ * (_ + 2 * _ * ((r : ℂ) * ((realEmb w (v₀ + u₀) : ℂ) * (τ w : ℂ) +
        (realEmb w (v₁ + u₁) : ℂ))))) = _
      simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast]; ring
    have hτ_eq : Real.pi * Complex.I * (N : ℂ) *
          (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w v₀ : ℂ) ^ 2 * (τ w : ℂ)) +
        2 * Real.pi * Complex.I * (N : ℂ) *
          (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) *
            ((realEmb w v₀ : ℂ) + (realEmb w u₀ : ℂ) / 2) * (τ w : ℂ)) +
        Real.pi * Complex.I * (n : ℂ) *
          (∑ w : InfinitePlace F, (realEmb w e : ℂ) *
            ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) *
              ((realEmb w v₀ : ℂ) + (realEmb w u₀ : ℂ))) * (τ w : ℂ)) =
        2 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F, (realEmb w (rmLevelTorsionQuadExp P e n r i ω s x) : ℂ) *
            (τ w : ℂ) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change _ = 2 * Real.pi * Complex.I *
        ((realEmb w (((n : F) / 2) * e * ((x : F) + (r : F) * (v₀ + u₀)) ^ 2) : ℂ) * (τ w : ℂ))
      simp only [map_mul, map_div₀, map_natCast, map_pow, map_add, map_ofNat, N]
      push_cast; ring
    rw [hsplit, htheta_sum]
    linear_combination hτ_eq - (Real.pi * Complex.I * (N : ℂ) * Suu) * hM_div2
  have hsum_x : HasSum (fun x : 𝓞 F ↦
      ((zetaLevelTorsionComplex P e n r i ^ rmLevelTorsionPhaseInt P e n r i ω s x : ℂˣ) : ℂ) *
        eF (rmLevelTorsionQuadExp P e n r i ω s x) τ)
      (rmLevelTorsionThetaCoord P e n r i τ ω s) := by
    rw [hcoord]
    exact ((summable_rmThetaTerm he.2.1 hn.pos.ne' τ 0
      ((r : ℂ) • rmPeriodMap τ (xvec + yvec))).hasSum.mul_left C_pre).congr_fun
        fun x ↦ (hterm x).symm
  let proj : 𝓞 F → PosSupport (rmLevelTorsionQLattice P he hn hr i) :=
    fun x ↦ ⟨rmLevelTorsionQuadExp P e n r i ω s x,
      rmLevelTorsionQuadExp_mem_posSupport P he hn hr i ω s x⟩
  let c : 𝓞 F → ℂ := fun x ↦
    ((zetaLevelTorsionComplex P e n r i ^ rmLevelTorsionPhaseInt P e n r i ω s x : ℂˣ) : ℂ)
  have hc1 (x : 𝓞 F) : ‖c x‖ = 1 := by
    simp only [c, Units.val_zpow_eq_zpow_val, norm_zpow, zetaLevelTorsionComplex, Units.val_mk0]
    rw [show 2 * Real.pi * Complex.I / (M₁ : ℂ) = ((2 * Real.pi / (M₁ : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow]
  let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * (τ w).im, by simp [(τ w).im_pos]⟩
  have hnorm_x : Summable (fun x : 𝓞 F ↦ ‖c x * eF (rmLevelTorsionQuadExp P e n r i ω s x) τ‖) := by
    refine ((Complex.reCLM.summable (summable_rmThetaTerm he.2.1 hn.pos.ne' τ_im
      ((r : F) * (v₀ + u₀)) 0)).congr fun x ↦ ?_).congr fun x ↦ by rw [norm_mul, hc1, one_mul]
    have hre : ‖eF (rmLevelTorsionQuadExp P e n r i ω s x) τ‖ =
        Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F,
          realEmb w e * realEmb w ((x : F) + (r : F) * (v₀ + u₀)) ^ 2 * (τ w).im) := by
      rw [eF, Complex.norm_exp]; congr 1
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show 2 * Real.pi * Complex.I * ((realEmb w (rmLevelTorsionQuadExp P e n r i ω s x) : ℂ) *
            (τ w : ℂ)) = ((2 * Real.pi * realEmb w (rmLevelTorsionQuadExp P e n r i ω s x) : ℝ) : ℂ) *
            (Complex.I * (τ w : ℂ)) by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
      simp only [rmLevelTorsionQuadExp, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, sub_zero, one_mul,
        map_mul, map_div₀, map_natCast, map_pow, map_ofNat]
      ring
    have him : rmThetaTerm e n τ_im ((r : F) * (v₀ + u₀)) 0 x =
        (Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F,
          realEmb w e * realEmb w ((x : F) + (r : F) * (v₀ + u₀)) ^ 2 * (τ w).im) : ℂ) := by
      rw [rmThetaTerm, Complex.ofReal_exp]; congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show (τ_im w : ℂ) = Complex.I * ((τ w).im : ℂ) from rfl,
        show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero, ← Complex.ofReal_pow]
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]; ring
    rw [him, Complex.reCLM_apply, Complex.ofReal_re, hre]
  have hfib_sum (ν : PosSupport (rmLevelTorsionQLattice P he hn hr i))
      {β : Type} [AddCommMonoid β] [TopologicalSpace β] (g : 𝓞 F → β) :
      HasSum (fun y : {x : 𝓞 F // proj x = ν} ↦ g y.1)
        (∑ x ∈ (finite_rmLevelTorsionQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset, g x) := by
    have _ : Finite {x : 𝓞 F // proj x = ν} :=
      ((finite_rmLevelTorsionQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).subset
        (t := {x | proj x = ν}) fun x hx ↦ congrArg Subtype.val hx).to_subtype
    let _ : Fintype {x : 𝓞 F // proj x = ν} := Fintype.ofFinite _
    let S_fib := (finite_rmLevelTorsionQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset
    let heq : {x : 𝓞 F // proj x = ν} ≃ S_fib :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Equiv.hasSum_iff heq).mpr
      ((Finset.sum_coe_sort S_fib g) ▸ hasSum_fintype (fun x : S_fib ↦ g x.1))
  have hfib_eq (ν : PosSupport (rmLevelTorsionQLattice P he hn hr i)) :
      ∑ x ∈ (finite_rmLevelTorsionQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset,
        c x * eF (rmLevelTorsionQuadExp P e n r i ω s x) τ =
        (rmLevelTorsionQSeries P he hn hr i ω s (zetaLevelTorsionComplex P e n r i)).coeff ν *
          eF ν.1 τ := by
    change _ = (∑ x ∈ _, c x) * eF ν.1 τ
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ hfib_eq ν ▸ norm_sum_le _ _)
      (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm_x.hasSum).sigma
        fun ν ↦ hfib_sum ν fun x ↦ ‖c x * eF (rmLevelTorsionQuadExp P e n r i ω s x) τ‖).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hsum_x).sigma
      fun ν ↦ hfib_eq ν ▸ hfib_sum ν fun x ↦ c x * eF (rmLevelTorsionQuadExp P e n r i ω s x) τ⟩

end TorsionConvergence

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
