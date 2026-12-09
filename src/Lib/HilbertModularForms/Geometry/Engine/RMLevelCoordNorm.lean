module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordShift
import Lib.Shimura.ThetaNormality.NormalGeneration
import Mathlib.Algebra.Order.Star.Real

/-!
# Theta Norms of the Level-`r² n` RM Theta Coordinates

All coordinates `θ_s` have the same (positive) theta norm at every valuation of `ℂ`, and their
values at torsion points are bounded by that norm times the Gaussian factor.
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelThetaCoord_thetaNorm_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) (s : RMLevelIndex P e (r * r * n)) :
    LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ s) =
      LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ 0) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hu : rmLevelLift P e (r * r * n) τ s ∈ rmDualLattice P e (r * r * n) τ :=
    rmLevelLift_mem_rmDualLattice P he hN0 τ s
  obtain ⟨c, ⟨k, hk0, hck⟩, hshift⟩ :=
    rmLevelThetaCoord_thetaShift_eq_smul P he hn hr τ hu (by rw [sub_self]; exact zero_mem _) 0
  have hvc_pow : v c ^ k = 1 := by rw [← map_pow, hck, map_one]
  have hvc : v c = 1 := (pow_eq_one_iff_of_nonneg zero_le hk0).mp hvc_pow
  rw [add_zero] at hshift
  calc
    LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
        (rmLevelThetaCoord P e n r τ s)
      = v c * LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
          (rmLevelThetaCoord P e n r τ s) := by rw [hvc, one_mul]
    _ = LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
          (c • rmLevelThetaCoord P e n r τ s) := (thetaNorm_smul c).symm
    _ = LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
          ((rmAutomorphyForm e (r * r * n) τ).thetaShift (rmLevelLift P e (r * r * n) τ s)
            (rmLevelThetaCoord P e n r τ 0)) := by rw [← hshift]
    _ = LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
          (rmLevelThetaCoord P e n r τ 0) :=
        (rmIsAmpleType_level P he hn hr τ).thetaNorm_thetaShift hu

theorem rmLevelThetaCoord_pow_thetaNorm_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) (s : RMLevelIndex P e (r * r * n)) (m : ℕ) :
    LatticeForm.thetaNorm (L := rmLattice P τ) (m • rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ s ^ m) =
      LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ 0) ^ m := by
  rw [thetaNorm_pow, rmLevelThetaCoord_thetaNorm_eq P he hn hr τ v s]

theorem rmLevelThetaCoord_thetaNorm_pos (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) (s : RMLevelIndex P e (r * r * n)) :
    0 < LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ s) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  exact (rmIsAmpleType_level P he hn hr τ).thetaNorm_pos
    (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s)
    (rmLevelThetaCoord_ne_zero P he hn hr τ s)

theorem valuation_rmLevelThetaCoord_le (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) (t : RMLevelIndex P e (r * r * n)) (z : torsionPoints (rmLattice P τ)) :
    v (rmLevelThetaCoord P e n r τ t z) ≤ v (Complex.exp (rmAutomorphyForm e (r * r * n) τ z z / 2)) *
      LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ 0) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have h_size :
      LatticeForm.sizeAt (L := rmLattice P τ) v (rmAutomorphyForm e (r * r * n) τ)
          (rmLevelThetaCoord P e n r τ t) ∈
        LatticeForm.sizes (L := rmLattice P τ) v (rmAutomorphyForm e (r * r * n) τ) :=
    LatticeForm.IsSize.of_mem_thetaSpace (rmIsAmpleType_level P he hn hr τ)
      (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ t)
  have h_le :
      LatticeForm.sizeAt (L := rmLattice P τ) v (rmAutomorphyForm e (r * r * n) τ)
          (rmLevelThetaCoord P e n r τ t) z ≤
        LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
          (rmLevelThetaCoord P e n r τ 0) := by
    rw [← rmLevelThetaCoord_thetaNorm_eq P he hn hr τ v t]
    exact le_iSup_of_mem_sizes h_size z
  have h_size_eq :
      LatticeForm.sizeAt (L := rmLattice P τ) v (rmAutomorphyForm e (r * r * n) τ)
          (rmLevelThetaCoord P e n r τ t) z =
        (v (Complex.exp (rmAutomorphyForm e (r * r * n) τ z z / 2)))⁻¹ *
          v (rmLevelThetaCoord P e n r τ t z) := by
    rw [LatticeForm.sizeAt, thetaShift_apply_apply]
    simp [Complex.exp_neg, map_mul, map_inv₀]
  have h_exp_ne : v (Complex.exp (rmAutomorphyForm e (r * r * n) τ z z / 2)) ≠ 0 := by
    intro h0
    have h1 : v (Complex.exp (rmAutomorphyForm e (r * r * n) τ z z / 2)) *
        v (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ z z / 2))) = 1 := by
      rw [← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, map_one]
    simp [h0] at h1
  rw [h_size_eq, inv_mul_le_iff₀ (pos_iff_ne_zero.mpr h_exp_ne)] at h_le
  exact h_le

end Lib.HilbertModularForms.Geometry.Engine
