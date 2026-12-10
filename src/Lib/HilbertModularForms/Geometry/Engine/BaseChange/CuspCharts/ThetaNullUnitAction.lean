module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullShiftBasics
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Squared-Unit Action and Stabilizer Invariance on Shifted Theta-Null Ratios (`M2b`)

Proves:
1. `smulUnit_sq_rmAugNullDenomQSeries`: every `v²` (`v : (𝓞 F)ˣ`) fixes `rmAugNullDenomQSeries`.
2. `smulUnit_sq_rmAugNullRatioQSeries_shiftLevelIndex`: exact unit action `v² • f_w = f_{v w}` for
   every `v, w : (𝓞 F)ˣ`.
3. `rmAugNullRatioQSeries_shiftLevelIndex_of_stab`: `f_{w u} = f_w` for `u ∈ shiftUnitStab`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section UnitAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma inv_unit_mem_fracIdeal_iff' (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (u : (𝓞 F)ˣ) (ν : F) :
    ((u⁻¹ : (𝓞 F)ˣ) : F) * ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ↔
      ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
  constructor
  · intro h
    have h' := Submodule.smul_mem (M : Submodule (𝓞 F) F) (u : 𝓞 F) h
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, map_one, one_mul] at h'
    exact h'
  · intro h
    simpa [Algebra.smul_def] using
      Submodule.smul_mem (M : Submodule (𝓞 F) F) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) h

/-- Every squared unit `v²` (`v : (𝓞 F)ˣ`) fixes `rmAugNullDenomQSeries`. -/
theorem smulUnit_sq_rmAugNullDenomQSeries
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big : ℕ} (hn : Odd n) (hr_big : Odd r_big) {R : Type*} [CommRing R] (ζ : Rˣ)
    (v : (𝓞 F)ˣ) :
    FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v) (rmAugNullDenomQSeries P he hn hr_big ζ) =
      rmAugNullDenomQSeries P he hn hr_big ζ := by
  dsimp only [rmAugNullDenomQSeries]; rw [map_pow]; congr 1; ext ν
  let M1 := rmThetaQLattice P he.2.1
    (mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') hn.pos.ne')
  change (rmThetaQLatticeToAug P he hn hr_big R
      (rmLevelThetaNullQSeries P he hn hr_big 0 ζ)).coeff
      (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν) =
    (rmThetaQLatticeToAug P he hn hr_big R
      (rmLevelThetaNullQSeries P he hn hr_big 0 ζ)).coeff ν
  dsimp only [rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  by_cases hν : ν.1 ∈ (M1 : FractionalIdeal (𝓞 F)⁰ F)
  · have hν' : (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν).1 ∈
        (M1 : FractionalIdeal (𝓞 F)⁰ F) := (inv_unit_mem_fracIdeal_iff' M1 (v ^ 2) ν.1).mpr hν
    rw [dite_eq_left hν', dite_eq_left hν]
    have hph (x : 𝓞 F) : rmLevelPhaseInt P e n r_big 0 x = 0 := by
      simp [rmLevelPhaseInt, rmLevelU0, rmLevelU1]
    change ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r_big) 0 _).toFinset, _ =
      ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r_big) 0 ν.1).toFinset, _
    simp_rw [hph, zpow_zero, Units.val_one, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
    refine Finset.card_bij (fun x _ ↦ (v : 𝓞 F) * x) ?_
      (fun _ _ _ _ h ↦ by simpa [← mul_assoc, ← Units.val_mul] using congrArg (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ·) h) ?_
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      have hu0 : rmLevelU0 P e (r_big * r_big * n) 0 = 0 := by simp [rmLevelU0]
      change ((n : F) / 2) * e * ((x : F) + (r_big : F) * rmLevelU0 P e _ 0) ^ 2 = _ at hx
      rw [hu0, mul_zero, add_zero] at hx
      change ((n : F) / 2) * e * ((((v : 𝓞 F) * x : 𝓞 F) : F) + (r_big : F) * rmLevelU0 P e _ 0) ^ 2 = ν.1
      rw [hu0, mul_zero, add_zero]
      have hvv : ((v : 𝓞 F) : F) ^ 2 * (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, map_one]
      have hmul : ((n : F) / 2) * e * ((((v : 𝓞 F) * x : 𝓞 F) : F)) ^ 2 =
          ((v : 𝓞 F) : F) ^ 2 * (((n : F) / 2) * e * (x : F) ^ 2) := by push_cast; ring
      rw [hmul, hx]
      change ((v : 𝓞 F) : F) ^ 2 * ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) * ν.1) = ν.1
      rw [← mul_assoc, hvv, one_mul]
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      have hu0 : rmLevelU0 P e (r_big * r_big * n) 0 = 0 := by simp [rmLevelU0]
      refine ⟨((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * y, (Set.Finite.mem_toFinset _).mpr ?_, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
      change ((n : F) / 2) * e * ((y : F) + (r_big : F) * rmLevelU0 P e _ 0) ^ 2 = ν.1 at hy
      rw [hu0, mul_zero, add_zero] at hy
      change ((n : F) / 2) * e * (((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * y : 𝓞 F) : F) +
        (r_big : F) * rmLevelU0 P e _ 0) ^ 2 = (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) * ν.1
      rw [hu0, mul_zero, add_zero]
      have hv2inv : (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 = (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow]
      have hmul : ((n : F) / 2) * e * (((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * y : 𝓞 F) : F)) ^ 2 =
          ((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2) * (((n : F) / 2) * e * (y : F) ^ 2) := by
        push_cast; ring
      rw [hmul, hv2inv, hy]
  · have hν' : (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν).1 ∉
        (M1 : FractionalIdeal (𝓞 F)⁰ F) := fun h ↦ hν ((inv_unit_mem_fracIdeal_iff' M1 (v ^ 2) ν.1).mp h)
    rw [dite_eq_right hν', dite_eq_right hν]

/-- **Exact unit action on shifted ratios (`M2b`):** for EVERY `v, w : (𝓞 F)ˣ`,
`v² • rmAugNullRatioQSeries (Sum.inl (shiftLevelIndex w)) = rmAugNullRatioQSeries (Sum.inl (shiftLevelIndex (v * w)))`. -/
theorem smulUnit_sq_rmAugNullRatioQSeries_shiftLevelIndex
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big) (hM₁_ge : 3 ≤ M₁)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big)
    {R : Type*} [CommRing R] (ζ : Rˣ) (v w : (𝓞 F)ˣ) :
    FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v)
        (rmAugNullRatioQSeries P he hn hr_big
          (Sum.inl (shiftLevelIndex P he hn hr_big a ha hdiv w)) ζ) =
      rmAugNullRatioQSeries P he hn hr_big
        (Sum.inl (shiftLevelIndex P he hn hr_big a ha hdiv (v * w))) ζ := by
  dsimp only [rmAugNullRatioQSeries, rmAugNullNumQSeries]; rw [map_mul, map_pow]
  let Dinv : FormalQSeries F (rmAugQLattice P he hn hr_big) R :=
    ↑((isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).unit⁻¹)
  have hden_inv : FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v) Dinv = Dinv := by
    have h1 := congrArg (FormalQSeries.smulUnit (v ^ 2) (sq_unit_totPos v))
      (isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).mul_val_inv
    rw [map_mul, map_one, smulUnit_sq_rmAugNullDenomQSeries P he hn hr_big ζ v] at h1
    have h2 := congrArg (Dinv * ·) h1
    rwa [← mul_assoc, (isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).val_inv_mul,
      one_mul, mul_one] at h2
  rw [hden_inv]; congr 2; ext ν
  let M1 := rmThetaQLattice P he.2.1
    (mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') hn.pos.ne')
  change (rmThetaQLatticeToAug P he hn hr_big R
      (rmLevelThetaNullQSeries P he hn hr_big (shiftLevelIndex P he hn hr_big a ha hdiv w) ζ)).coeff
      (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν) =
    (rmThetaQLatticeToAug P he hn hr_big R
      (rmLevelThetaNullQSeries P he hn hr_big
        (shiftLevelIndex P he hn hr_big a ha hdiv (v * w)) ζ)).coeff ν
  dsimp only [rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  by_cases hν : ν.1 ∈ (M1 : FractionalIdeal (𝓞 F)⁰ F)
  · have hν' : (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν).1 ∈
        (M1 : FractionalIdeal (𝓞 F)⁰ F) := (inv_unit_mem_fracIdeal_iff' M1 (v ^ 2) ν.1).mpr hν
    rw [dite_eq_left hν', dite_eq_left hν,
      rmLevelThetaNullQSeries_shiftLevelIndex_coeff P he hn hr_big hM₁_ge a ha hdiv w ζ,
      rmLevelThetaNullQSeries_shiftLevelIndex_coeff P he hn hr_big hM₁_ge a ha hdiv (v * w) ζ]
    congr 1
    refine Finset.card_bij (fun x _ ↦ (v : 𝓞 F) * x) ?_
      (fun _ _ _ _ h ↦ by simpa [← mul_assoc, ← Units.val_mul] using congrArg (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ·) h) ?_
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      have hvv : ((v : 𝓞 F) : F) ^ 2 * (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, map_one]
      have hx' : ((n : F) / 2) * e * ((x : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 =
          (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) * ν.1 := hx
      change ((n : F) / 2) * e * ((((v : 𝓞 F) * x : 𝓞 F) : F) +
        (((v * w : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1
      have hmul : ((n : F) / 2) * e * ((((v : 𝓞 F) * x : 𝓞 F) : F) +
          (((v * w : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 =
          ((v : 𝓞 F) : F) ^ 2 * (((n : F) / 2) * e * ((x : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2) := by
        simp only [Units.val_mul, map_mul]; ring
      rw [hmul, hx']
      change ((v : 𝓞 F) : F) ^ 2 * ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) * ν.1) = ν.1
      rw [← mul_assoc, hvv, one_mul]
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      refine ⟨((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * y, (Set.Finite.mem_toFinset _).mpr ?_, by
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
      have hv2inv : (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2 = (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, inv_pow]
      have hvw : ((w : 𝓞 F) : F) = (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (((v * w : (𝓞 F)ˣ) : 𝓞 F) : F) := by
        have h1 : (w : 𝓞 F) = ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v * w : (𝓞 F)ˣ) : 𝓞 F) := by
          rw [← Units.val_mul, inv_mul_cancel_left]
        exact_mod_cast h1
      have hy' : ((n : F) / 2) * e * ((y : F) +
          (((v * w : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1 := hy
      change ((n : F) / 2) * e * (((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * y : 𝓞 F) : F) +
        ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = (((v ^ 2)⁻¹ : (𝓞 F)ˣ) : F) * ν.1
      have hmul : ((n : F) / 2) * e * (((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * y : 𝓞 F) : F) +
          ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 =
          ((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2) * (((n : F) / 2) * e *
            ((y : F) + (((v * w : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a) ^ 2) := by
        rw [hvw]; simp only [map_mul]; ring
      rw [hmul, hv2inv, hy']
  · have hν' : (PosSupport.smulUnit (v ^ 2)⁻¹ (inv_mem (sq_unit_totPos v)) ν).1 ∉
        (M1 : FractionalIdeal (𝓞 F)⁰ F) := fun h ↦ hν ((inv_unit_mem_fracIdeal_iff' M1 (v ^ 2) ν.1).mp h)
    rw [dite_eq_right hν', dite_eq_right hν]

/-- Invariance of `rmAugNullRatioQSeries (Sum.inl (shiftLevelIndex w))` under `w ↦ w * u` for
`u ∈ shiftUnitStab`. -/
theorem rmAugNullRatioQSeries_shiftLevelIndex_of_stab
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big C_odd M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big) (hM₁_ge : 3 ≤ M₁)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big)
    {R : Type*} [CommRing R] (ζ : Rˣ) (w : (𝓞 F)ˣ)
    {u : congUnitSubgroup (F := F) C_odd} (hu : u ∈ shiftUnitStab C_odd M₁ a) :
    rmAugNullRatioQSeries P he hn hr_big
        (Sum.inl (shiftLevelIndex P he hn hr_big a ha hdiv (w * u.1))) ζ =
      rmAugNullRatioQSeries P he hn hr_big
        (Sum.inl (shiftLevelIndex P he hn hr_big a ha hdiv w)) ζ := by
  dsimp only [rmAugNullRatioQSeries, rmAugNullNumQSeries]; congr 3
  ext ν
  rw [rmLevelThetaNullQSeries_shiftLevelIndex_coeff P he hn hr_big hM₁_ge a ha hdiv (w * u.1) ζ,
    rmLevelThetaNullQSeries_shiftLevelIndex_coeff P he hn hr_big hM₁_ge a ha hdiv w ζ]
  obtain ⟨z₀, hz₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu
  have hshift : (((w * u.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a =
      ((w : 𝓞 F) : F) * shiftElem M₁ a + (((w : 𝓞 F) * z₀ : 𝓞 F) : F) := by
    have hzF : algebraMap (𝓞 F) F z₀ = (((u.1 : 𝓞 F) : F) - 1) * shiftElem M₁ a := hz₀
    change (algebraMap (𝓞 F) F ((w : 𝓞 F) * (u.1 : 𝓞 F))) * shiftElem M₁ a =
      (algebraMap (𝓞 F) F (w : 𝓞 F)) * shiftElem M₁ a + algebraMap (𝓞 F) F ((w : 𝓞 F) * z₀)
    rw [map_mul, map_mul, hzF]; ring
  congr 1
  refine Finset.card_bij (fun x _ ↦ x + (w : 𝓞 F) * z₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
  · intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢
    have hx' : ((n : F) / 2) * e * ((x : F) + (((w * u.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1 := hx
    rw [hshift] at hx'
    change ((n : F) / 2) * e * (((x + (w : 𝓞 F) * z₀ : 𝓞 F) : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1
    rw [show (((x + (w : 𝓞 F) * z₀ : 𝓞 F) : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) =
      (x : F) + (((w : 𝓞 F) : F) * shiftElem M₁ a + (((w : 𝓞 F) * z₀ : 𝓞 F) : F)) by push_cast; ring]
    exact hx'
  · intro y hy; rw [Set.Finite.mem_toFinset] at hy
    have hy' : ((n : F) / 2) * e * ((y : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1 := hy
    refine ⟨y - (w : 𝓞 F) * z₀, (Set.Finite.mem_toFinset _).mpr ?_, sub_add_cancel _ _⟩
    change ((n : F) / 2) * e * (((y - (w : 𝓞 F) * z₀ : 𝓞 F) : F) +
      (((w * u.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1
    rw [hshift, show (((y - (w : 𝓞 F) * z₀ : 𝓞 F) : F) +
        (((w : 𝓞 F) : F) * shiftElem M₁ a + (((w : 𝓞 F) * z₀ : 𝓞 F) : F))) =
      (y : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a by push_cast; ring]
    exact hy'

end UnitAction

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
