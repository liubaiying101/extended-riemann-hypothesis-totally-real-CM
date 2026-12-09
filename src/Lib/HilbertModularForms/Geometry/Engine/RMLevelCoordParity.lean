module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordShift
import Mathlib.Algebra.Order.Star.Real

/-!
# Parity of the Level-`r² n` RM Theta Constants

The base theta function `rmLagTheta0` is even, hence the theta constants `θ_t(0)` and `θ_{-t}(0)`
differ by a root of unity and have the same valuation at every valuation of `ℂ`.
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLagTheta0_neg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : n ≠ 0) (r : ℕ) (τ : HilbertHalfSpace F)
    (z : RMComplexSpace F) :
    rmLagTheta0 P e n r τ (-z) = rmLagTheta0 P e n r τ z := by
  have _ := he
  have _ := hn
  obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
  let σ : 𝓞 F ≃ 𝓞 F := ⟨fun x ↦ -x - 2 * x₀, fun x ↦ -x - 2 * x₀, fun x ↦ by ring, fun x ↦ by ring⟩
  have hterm (x : 𝓞 F) :
      rmThetaTerm e n τ (rmThetaLift P e n 0) ((r : ℂ) • (-z)) x =
        rmThetaTerm e n τ (rmThetaLift P e n 0) ((r : ℂ) • z) (σ x) := by
    simp only [rmThetaTerm, σ, Equiv.coe_fn_mk, ← hx₀]
    congr 2
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, map_sub, map_neg, map_mul, map_ofNat,
      map_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_add]
    ring
  have hgauss :
      rmGaussFactor e n τ ((r : ℂ) • (-z)) = rmGaussFactor e n τ ((r : ℂ) • z) := by
    simp only [rmGaussFactor]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  simp only [rmLagTheta0, rmThetaCoord, hgauss, rmClassicalTheta, hterm]
  rw [σ.tsum_eq (rmThetaTerm e n τ (rmThetaLift P e n 0) ((r : ℂ) • z))]

theorem exists_rmLevelThetaCoord_neg_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (t : RMLevelIndex P e (r * r * n)) :
    ∃ c : ℂ, (∃ k : ℕ, k ≠ 0 ∧ c ^ k = 1) ∧
      rmLevelThetaCoord P e n r τ t 0 = c * rmLevelThetaCoord P e n r τ (-t) 0 := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let u := rmLevelLift P e (r * r * n) τ t
  have hu : u ∈ rmDualLattice P e (r * r * n) τ := rmLevelLift_mem_rmDualLattice P he hN0 τ t
  have hsub : -u - rmLevelLift P e (r * r * n) τ (-t) ∈ rmLattice P τ := by
    rw [show -u - rmLevelLift P e (r * r * n) τ (-t) =
      -(rmLevelLift P e (r * r * n) τ (-t) + u) by abel]
    exact neg_mem (rmLevelLift_neg_add_mem P e (r * r * n) τ t)
  obtain ⟨c₁, ⟨k, hk0, hck⟩, hshift⟩ :=
    rmLevelThetaCoord_thetaShift_eq_smul P he hn hr τ (neg_mem hu) hsub 0
  rw [rmLevelThetaCoord_zero, add_zero] at hshift
  have h0 :
      (rmAutomorphyForm e (r * r * n) τ).thetaShift (-u) (rmLagTheta0 P e n r τ) 0 =
        (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLagTheta0 P e n r τ) 0 := by
    simp [thetaShift_apply_apply, rmLagTheta0_neg P he hn.pos.ne' r τ u]
  have hshift0 := congrFun hshift 0
  simp only [Pi.smul_apply, smul_eq_mul] at hshift0
  have hdef :
      (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLagTheta0 P e n r τ) 0 =
        rmRescaledMult P e n r τ u * rmLevelThetaCoord P e n r τ t 0 := by
    have hne : rmRescaledMult P e n r τ u ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have h := congrFun (show rmLevelThetaCoord P e n r τ t =
      (rmRescaledMult P e n r τ u)⁻¹ •
        (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLagTheta0 P e n r τ) from rfl) 0
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hsq : rmRescaledMult P e n r τ u ^ 2 = 1 := rmRescaledMult_sq_eq_one P he hn hr τ hu
  refine ⟨rmRescaledMult P e n r τ u * c₁, ⟨2 * k, mul_ne_zero two_ne_zero hk0, ?_⟩, ?_⟩
  · rw [mul_pow, pow_mul, hsq, one_pow, one_mul, pow_mul', hck, one_pow]
  · calc rmLevelThetaCoord P e n r τ t 0
        = rmRescaledMult P e n r τ u *
            (rmRescaledMult P e n r τ u * rmLevelThetaCoord P e n r τ t 0) := by
          linear_combination -rmLevelThetaCoord P e n r τ t 0 * hsq
      _ = rmRescaledMult P e n r τ u * (c₁ * rmLevelThetaCoord P e n r τ (-t) 0) := by
          rw [← hdef, ← h0, hshift0]
      _ = (rmRescaledMult P e n r τ u * c₁) * rmLevelThetaCoord P e n r τ (-t) 0 := by ring

theorem valuation_rmLevelThetaCoord_neg_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) (t : RMLevelIndex P e (r * r * n)) :
    v (rmLevelThetaCoord P e n r τ t 0) = v (rmLevelThetaCoord P e n r τ (-t) 0) := by
  obtain ⟨c, ⟨k, hk0, hck⟩, heq⟩ := exists_rmLevelThetaCoord_neg_zero P he hn hr τ t
  have hvc : v c ^ k = 1 := by rw [← map_pow, hck, map_one]
  have hv1 : v c = 1 := (pow_eq_one_iff_of_nonneg zero_le hk0).mp hvc
  rw [heq, map_mul, hv1, one_mul]

end Lib.HilbertModularForms.Geometry.Engine
