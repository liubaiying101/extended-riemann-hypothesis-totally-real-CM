module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Mathlib.Tactic.Lemma

/-!
# Prefactor & Exponential Factorization for `rmLevelThetaCoord` (`P3.ThetaZDerivPrefactor`)

Isolates `rmLevelThetaCoord_eq_gauss_mul_tsum` and `hasFDerivAt_rmGaussFactor_zero` for
`ThetaZDerivSpec`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section ThetaZDerivPrefactor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma trace_num_coe_eq_sum_realEmb {a b : F} {c : ℚ}
    (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc : Algebra.trace ℚ F (a * b) = c * Algebra.trace ℚ F (a / c * b)) :
    (((Algebra.trace ℚ F (a * b)).num : ℤ) : ℂ) =
      (c : ℂ) * ∑ w : InfinitePlace F, (realEmb w (a / c * b) : ℂ) := by
  have hab : a * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [one_mul] using FractionalIdeal.mul_mem_mul ha hb
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hab 1
    (FractionalIdeal.one_mem_one _)
  have hk' : ((Algebra.trace ℚ F (a * b)).num : ℚ) = Algebra.trace ℚ F (a * b) := by
    have := (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = _)
    rw [← this, Rat.num_intCast]
  have hq : ((Algebra.trace ℚ F (a * b)).num : ℚ) = c * Algebra.trace ℚ F (a / c * b) :=
    hk'.trans hc
  have hc_eq := congrArg (fun q : ℚ ↦ (q : ℂ)) hq; push_cast at hc_eq
  rw [hc_eq, ← Complex.ofReal_ratCast (Algebra.trace ℚ F (a / ↑c * b)), ← sum_realEmb_eq_trace,
    Complex.ofReal_sum]

lemma hasFDerivAt_rmGaussFactor_zero (e : F) (N : ℕ) (τ : HilbertHalfSpace F) :
    HasFDerivAt (rmGaussFactor e N τ) (0 : RMComplexSpace F →L[ℂ] ℂ) (0 : RMComplexSpace F) := by
  let g : RMComplexSpace F → ℂ := fun z ↦ ∑ w : InfinitePlace F,
    ((Real.pi * (N : ℝ) * realEmb w e / (2 * (τ w).im) : ℝ) : ℂ) * (z w) ^ 2
  have hg_zero : HasFDerivAt g (0 : RMComplexSpace F →L[ℂ] ℂ) (0 : RMComplexSpace F) := by
    have hterm (w : InfinitePlace F) :
        HasFDerivAt (fun z : RMComplexSpace F ↦
          ((Real.pi * (N : ℝ) * realEmb w e / (2 * (τ w).im) : ℝ) : ℂ) * (z w) ^ 2)
          (0 : RMComplexSpace F →L[ℂ] ℂ) (0 : RMComplexSpace F) := by
      let c : ℂ := ((Real.pi * (N : ℝ) * realEmb w e / (2 * (τ w).im) : ℝ) : ℂ)
      have hp : HasFDerivAt (fun z : RMComplexSpace F ↦ z w)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w) 0 :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w).hasFDerivAt
      have hmul := (hp.const_mul c).mul hp
      refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [c, sq, mul_assoc])).congr_fderiv ?_
      simp
    have hsum : HasFDerivAt (fun z : RMComplexSpace F ↦ ∑ w ∈ Finset.univ,
        ((Real.pi * (N : ℝ) * realEmb w e / (2 * (τ w).im) : ℝ) : ℂ) * (z w) ^ 2)
        (∑ _ ∈ (Finset.univ : Finset (InfinitePlace F)), (0 : RMComplexSpace F →L[ℂ] ℂ)) 0 :=
      HasFDerivAt.fun_sum fun w _ ↦ hterm w
    simpa [g] using hsum
  exact (hg_zero.cexp).congr_fderiv (by simp)

lemma rmLevelThetaCoord_eq_gauss_mul_tsum (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (z : RMComplexSpace F) :
    let N := r * r * n
    let u₀ := rmLevelU0 P e N s
    let C₀ : 𝓞 F → ℂ := fun x ↦
      ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ) *
        eF (rmLevelQuadExp P e n r s x) τ
    let L_x : 𝓞 F → RMComplexSpace F →L[ℂ] ℂ := fun x ↦ ∑ w : InfinitePlace F,
      ((2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
        (realEmb w ((x : F) + (r : F) * u₀) : ℂ) : ℂ)) •
        ContinuousLinearMap.proj (R := ℂ) w
    rmLevelThetaCoord P e n r τ s z =
      rmGaussFactor e N τ z * ∑' x : 𝓞 F, C₀ x * Complex.exp ((L_x x) z) := by
  classical
  intro N u₀ C₀ L_x
  let M := Nat.card (RMLevelIndex P e N)
  let u₁ := rmLevelU1 P e N s
  let u : RMComplexSpace F := rmLevelLift P e N τ s
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hNe0 : (N : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0
  have hM_card : M = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN0
  have hM_odd : Odd M := by
    rw [hM_card]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hM_div2 : (M : ℂ) = 2 * ((M / 2 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (show M = 2 * (M / 2) + 1 by
      have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; omega)
  have hM_divr : ((M / r : ℕ) : ℂ) * (r : ℂ) = (M : ℂ) := by
    have hrM : r ∣ M := by
      rw [hM_card]; exact dvd_trans (dvd_trans ⟨r * n, by ring⟩
        (dvd_pow_self N (by have := Module.finrank_pos (R := ℚ) (M := F); omega)))
        (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero))
    exact_mod_cast Nat.div_mul_cancel hrM
  have hgauss_smul (v : RMComplexSpace F) : rmGaussFactor e n τ ((r : ℂ) • v) = rmGaussFactor e N τ v := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by push_cast [N]; ring
  have hgauss_cancel :
      (rmGaussFactor e N τ z)⁻¹ * (Complex.exp (-(rmAutomorphyForm e N τ u z +
          rmAutomorphyForm e N τ u u / 2)) * rmGaussFactor e N τ (z + u)) =
        Complex.exp (∑ w : InfinitePlace F,
          ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) * Complex.I *
            (z w + u w / 2)) := by
    rw [rmGaussFactor_add]
    have hnz : rmGaussFactor e N τ z ≠ 0 := Complex.exp_ne_zero _
    rw [show ∀ a b : ℂ, (rmGaussFactor e N τ z)⁻¹ * (a * (b * rmGaussFactor e N τ z)) = a * b from
      fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]
    congr 1; simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hconj : u w - starRingEnd ℂ (u w) = (realEmb w u₀ : ℂ) * (2 * Complex.I * ((τ w).im : ℂ)) := by
      have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
        rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
      change (rmPeriodMap τ ![u₀, u₁]) w - starRingEnd ℂ ((rmPeriodMap τ ![u₀, u₁]) w) = _
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, htau, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [show -(↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (u w) * z w +
            ↑(Real.pi * ↑N * realEmb w e / (τ w).im) * starRingEnd ℂ (u w) * u w / 2) +
          ↑(Real.pi * ↑N * realEmb w e / (τ w).im) * (u w * z w + u w ^ 2 / 2) =
        ↑(Real.pi * ↑N * realEmb w e / (τ w).im) * ((u w - starRingEnd ℂ (u w)) * (z w + u w / 2))
      by ring, hconj]
    push_cast; field_simp [him]
  let C_s : ℂ := (rmRescaledMult P e n r τ u)⁻¹ *
    Complex.exp (∑ w : InfinitePlace F, ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) *
      Complex.I * (u w / 2))
  have h_pref : rmLevelThetaCoord P e n r τ s z =
      rmGaussFactor e N τ z * (C_s * Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) * Complex.I * z w) *
        rmClassicalTheta e n τ 0 ((r : ℂ) • (z + u))) := by
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
    have hcl : rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • (z + u)) =
        rmClassicalTheta e n τ 0 ((r : ℂ) • (z + u)) := by
      simpa [hx₀] using rmClassicalTheta_add_int e n τ 0 x₀ ((r : ℂ) • (z + u))
    have hsum_exp : Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) * Complex.I * (z w + u w / 2)) =
        Complex.exp (∑ w : InfinitePlace F,
          ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) * Complex.I * (u w / 2)) *
        Complex.exp (∑ w : InfinitePlace F,
          ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) * Complex.I * z w) := by
      rw [← Complex.exp_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnz : rmGaussFactor e N τ z ≠ 0 := Complex.exp_ne_zero _
    change (rmRescaledMult P e n r τ u)⁻¹ * (Complex.exp (-(rmAutomorphyForm e N τ u z +
        rmAutomorphyForm e N τ u u / 2)) * rmLagTheta0 P e n r τ (z + u)) = _
    have hlag : rmLagTheta0 P e n r τ (z + u) =
        rmGaussFactor e N τ (z + u) * rmClassicalTheta e n τ 0 ((r : ℂ) • (z + u)) := by
      dsimp only [rmLagTheta0]
      rw [rmThetaCoord, hgauss_smul, hcl]
    rw [hlag]
    calc (rmRescaledMult P e n r τ u)⁻¹ * (Complex.exp (-(rmAutomorphyForm e N τ u z +
            rmAutomorphyForm e N τ u u / 2)) *
            (rmGaussFactor e N τ (z + u) * rmClassicalTheta e n τ 0 ((r : ℂ) • (z + u))))
        = rmGaussFactor e N τ z * ((rmRescaledMult P e n r τ u)⁻¹ *
            ((rmGaussFactor e N τ z)⁻¹ * (Complex.exp (-(rmAutomorphyForm e N τ u z +
              rmAutomorphyForm e N τ u u / 2)) * rmGaussFactor e N τ (z + u))) *
            rmClassicalTheta e n τ 0 ((r : ℂ) • (z + u))) := by
          field_simp [hnz]
      _ = _ := by rw [hgauss_cancel, hsum_exp]; dsimp only [C_s]; ring
  rw [h_pref, rmClassicalTheta, ← tsum_mul_left]
  congr 1; refine tsum_congr fun x ↦ ?_
  have hu0_mem : u₀ ∈ rmDualIdeal0 P e N := by
    by_cases h : s.1 = 0 <;> simp [u₀, rmLevelU0, h, rmThetaLift_mem]
  have hu1_mem : u₁ ∈ rmDualIdeal1 e N := by
    dsimp only [u₁]
    by_cases h : s.2 = 0 <;> simp [rmLevelU1, h]
    exact (Quotient.out s.2 : rmDualIdeal1 e N).2
  have hu1_dual : ((N : F) * e) * u₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hu1_mem
    obtain ⟨w, hw, hyw⟩ := hu1_mem; rwa [hyw, ← mul_assoc, mul_inv_cancel₀ hNe0, one_mul]
  have hu0_int : (M : F) * u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    have hv₀ := (mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1)
      hN0 τ₀ ![u₀, u₁]).mpr ⟨hu0_mem, hu1_mem⟩
    obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ₀ hv₀
    have hMy : M • ![u₀, u₁] = y := rmPeriodMap_injective τ₀ (by rw [map_nsmul, hy_eq])
    have h1 := (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1
    rwa [← hMy, Pi.smul_apply, nsmul_eq_mul] at h1
  let S_u : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * u₀ * u₁) : ℂ)
  let S_x : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * u₁) : ℂ)
  have hrm : (rmRescaledMult P e n r τ u)⁻¹ =
      Complex.exp (-Real.pi * Complex.I * (M : ℂ) * (N : ℂ) * S_u) := by
    simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1
    have hxy : ∑ w : InfinitePlace F,
        (((N : ℝ) * realEmb w e * rmCoordX τ w u * rmCoordY τ w u : ℝ) : ℂ) = (N : ℂ) * S_u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hx := (rmCoord_rmPeriodMap τ ![u₀, u₁] w).1; have hy := (rmCoord_rmPeriodMap τ ![u₀, u₁] w).2
      change rmCoordX τ w u = _ at hx; change rmCoordY τ w u = _ at hy
      rw [hx, hy]; simp [map_mul]; ring
    rw [hxy]; ring
  have htr_pair : (((Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * e) * u₁))).num : ℤ) : ℂ) =
      (M : ℂ) * (N : ℂ) * S_u := by
    have h := trace_num_coe_eq_sum_realEmb hu0_int hu1_dual (c := (M : ℚ) * (N : ℚ)) (by
      rw [show ((M : F) * u₀) * (((N : F) * e) * u₁) = ((M : ℚ) * (N : ℚ)) •
          (((M : F) * u₀) / (((M : ℚ) * (N : ℚ) : ℚ) : F) * (((N : F) * e) * u₁)) by
        have hMN : (M : F) * (N : F) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hM_odd.pos.ne') (Nat.cast_ne_zero.mpr hN0)
        rw [Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; field_simp [hMN],
        map_smul, smul_eq_mul])
    refine h.trans ?_
    rw [show ((((M : ℚ) * (N : ℚ)) : ℚ) : ℂ) = (M : ℂ) * (N : ℂ) by push_cast; ring, ← mul_assoc]
    exact congrArg (((M : ℂ) * (N : ℂ)) * ·) (Finset.sum_congr rfl fun w _ ↦ by
      have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
      have hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      congr 1; apply congrArg (realEmb w); push_cast; field_simp [hM, hN])
  have htr_term : (((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * u₁))).num : ℤ) : ℂ) =
      (N : ℂ) * S_x := by
    have h := trace_num_coe_eq_sum_realEmb ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩)
      hu1_dual (c := (N : ℚ)) (by
      rw [show (x : F) * (((N : F) * e) * u₁) = (N : ℚ) • ((x : F) / ((N : ℚ) : F) * (((N : F) * e) * u₁)) by
        have hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        rw [Rat.smul_def, Rat.cast_natCast]; field_simp [hN], map_smul, smul_eq_mul])
    refine h.trans ?_
    rw [show (((N : ℚ) : ℚ) : ℂ) = (N : ℂ) by push_cast; rfl]
    exact congrArg ((N : ℂ) * ·) (Finset.sum_congr rfl fun w _ ↦ by
      have hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      congr 1; apply congrArg (realEmb w); push_cast; field_simp [hN])
  have hζ : ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (N : ℂ) * S_u +
        2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * S_x) := by
    simp only [Units.val_zpow_eq_zpow_val, zetaLevelComplex, Units.val_mk0, ← Complex.exp_intCast_mul]
    congr 1; dsimp only [rmLevelPhaseInt]
    rw [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    dsimp only [M, N, u₀, u₁] at htr_pair htr_term hM0 hM_divr; rw [htr_pair, htr_term]
    have h_mr : ((Nat.card (RMLevelIndex P e (r * r * n)) / r : ℕ) : ℂ) * ((↑(r * r * n) : ℂ) * S_x) =
        (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * ((r : ℂ) * (n : ℂ) * S_x) := by
      rw [show (↑(r * r * n) : ℂ) = (r : ℂ) * (r : ℂ) * (n : ℂ) by push_cast; ring]
      linear_combination ((r : ℂ) * (n : ℂ) * S_x) * hM_divr
    rw [h_mr]; field_simp [hM0]; ring
  have hL_val : (L_x x) z = ∑ w : InfinitePlace F, 2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) *
      (realEmb w e : ℂ) * (realEmb w ((x : F) + (r : F) * u₀) : ℂ) * z w := by
    simp [L_x, sum_apply, smul_eq_mul]
  dsimp only [C_s, C₀]; rw [hrm, rmThetaTerm, hζ, eF, hL_val]
  simp_rw [← Complex.exp_add]; congr 1
  have hu_sum : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((x : F) + 0) : ℂ) ^ 2 * (τ w : ℂ) +
        2 * (realEmb w ((x : F) + 0) : ℂ) * (((r : ℂ) • (z + u)) w)) =
      (∑ w : InfinitePlace F, (n : ℂ) * (realEmb w e : ℂ) *
        ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w u₀ : ℂ)) *
        (τ w : ℂ)) + 2 * (r : ℂ) * (n : ℂ) * S_x +
      2 * (r : ℂ) * (n : ℂ) * ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * z w := by
    simp only [add_zero, S_x, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have huw : u w = (realEmb w u₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ : ℂ) := rfl
    rw [huw]; simp only [map_mul]; push_cast; ring
  have hu_half : ∑ w : InfinitePlace F,
      ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) * Complex.I * (u w / 2) =
      Real.pi * Complex.I * (N : ℂ) * S_u + Real.pi * Complex.I * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ) := by
    simp only [S_u, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have huw : u w = (realEmb w u₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ : ℂ) := rfl
    rw [huw]; simp only [map_mul]; push_cast; ring
  have hquad_sum : ∑ w : InfinitePlace F, (realEmb w (rmLevelQuadExp P e n r s x) : ℂ) * (τ w : ℂ) =
      ∑ w : InfinitePlace F, (((n : ℂ) / 2) * (realEmb w e : ℂ) *
        ((realEmb w (x : F) : ℂ) + (r : ℂ) * (realEmb w u₀ : ℂ)) ^ 2 * (τ w : ℂ)) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change (realEmb w (((n : F) / 2) * e * ((x : F) + (r : F) * u₀) ^ 2) : ℂ) * (τ w : ℂ) = _
    simp only [map_mul, map_div₀, map_natCast, map_pow, map_add, map_ofNat]; push_cast; ring
  have hτ_eq : Real.pi * Complex.I * (N : ℂ) *
      (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ)) +
      Real.pi * Complex.I * (∑ w : InfinitePlace F, (n : ℂ) * (realEmb w e : ℂ) *
        ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w u₀ : ℂ)) *
        (τ w : ℂ)) =
      2 * Real.pi * Complex.I * (∑ w : InfinitePlace F, ((n : ℂ) / 2) * (realEmb w e : ℂ) *
        ((realEmb w (x : F) : ℂ) + (r : ℂ) * (realEmb w u₀ : ℂ)) ^ 2 * (τ w : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hN_eq : (N : ℂ) = (r : ℂ) * (r : ℂ) * (n : ℂ) := by push_cast [N]; ring
    rw [hN_eq]; ring
  have hz_eq : (∑ w : InfinitePlace F, ((2 * Real.pi * (N : ℝ) * realEmb w e * realEmb w u₀ : ℝ) : ℂ) *
      Complex.I * z w) + Real.pi * Complex.I * (2 * (r : ℂ) * (n : ℂ) *
      ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * z w) =
      ∑ w : InfinitePlace F, 2 * Real.pi * Complex.I * ((r * n : ℕ) : ℂ) * (realEmb w e : ℂ) *
        (realEmb w ((x : F) + (r : F) * u₀) : ℂ) * z w := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hN_eq : (N : ℂ) = (r : ℂ) * (r : ℂ) * (n : ℂ) := by push_cast [N]; ring
    simp only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    push_cast [hN_eq]; ring
  have hpi : Real.pi * Complex.I * (∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((x : F) + 0) : ℂ) ^ 2 * (τ w : ℂ) +
        2 * (realEmb w ((x : F) + 0) : ℂ) * (((r : ℂ) • (z + u)) w))) =
      Real.pi * Complex.I * (∑ w : InfinitePlace F, (n : ℂ) * (realEmb w e : ℂ) *
        ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w u₀ : ℂ)) *
        (τ w : ℂ)) + 2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * S_x +
      Real.pi * Complex.I * (2 * (r : ℂ) * (n : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w (x : F) : ℂ) * z w) := by
    rw [hu_sum, mul_add, mul_add]; ring
  change -Real.pi * Complex.I * (M : ℂ) * (N : ℂ) * S_u + _ + _ + _ = _
  rw [hu_half, hpi, hquad_sum]
  linear_combination hτ_eq + hz_eq - (Real.pi * Complex.I * (N : ℂ) * S_u) * hM_div2

end ThetaZDerivPrefactor

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
