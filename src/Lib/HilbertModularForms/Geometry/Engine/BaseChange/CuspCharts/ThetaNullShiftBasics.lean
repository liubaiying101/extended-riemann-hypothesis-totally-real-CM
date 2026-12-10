module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MinNormThetaPower
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
import Mathlib.Algebra.Order.Star.Int
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shifted Theta-Null Indices, Unit-Action Permutation, and Denominator Norm Bound (`M2b`)

Provides the building blocks for constructing a `NormDivisionSystem` from higher-level augmented
theta-null ratios `rmAugNullRatioQSeries`:
1. `shiftLevelIndex ... w : RMLevelIndex P e (r_big² n)` with second coordinate `0` and
   `shiftLevelIndex_fst_ne_zero`.
2. `rmLevelThetaNullQSeries_shiftLevelIndex_coeff`: exact natural-number coefficient independent
   of `ζ`, and `shiftUnitStab` invariance (`rmAugNullRatioQSeries_shiftLevelIndex_of_stab`).
3. `smulUnit_sq_rmAugNullRatioQSeries_shiftLevelIndex`: exact unit action `v² • f_w = f_{v w}` for
   EVERY `v : (𝓞 F)ˣ`.
4. `rmAugNullDenomQSeries_inv_support`: every nonzero exponent of `(θ_0^{4·2^g})⁻¹` has norm
   `≥ ((n : ℝ) / 2)^g · N(e)`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section ShiftIndex

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma norm_pos_of_totPos {a : 𝓞 F} (ha : NumberField.IsTotallyPositive (a : F)) :
    0 < Algebra.norm ℤ a := by
  have hprod : (Algebra.norm ℤ a : ℝ) = ∏ v : InfinitePlace F, realEmb v (a : F) := by
    rw [prod_realEmb_eq_norm_real (a : F), ← Algebra.coe_norm_int a]; simp
  have hgt : (0 : ℝ) < (Algebra.norm ℤ a : ℝ) :=
    hprod ▸ Finset.prod_pos fun v _ ↦ NumberField.isTotallyPositive_iff.mp ha v
      (IsTotallyReal.isReal v)
  exact_mod_cast hgt

omit [NumberField.IsTotallyReal F] in
theorem sq_unit_totPos (v : (𝓞 F)ˣ) :
    v ^ 2 ∈ NumberField.totallyPositiveIntegerUnits (K := F) :=
  NumberField.mem_totallyPositiveIntegerUnits.mpr (by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact NumberField.isTotallyPositive_sq
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero v)))

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma inv_unit_mem_fracIdeal_iff (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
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

theorem shiftElem_mul_unit_div_mem_dualIdeal0
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : (𝓞 F)ˣ) :
    ((w : 𝓞 F) : F) * shiftElem M₁ a / (r_big : F) ∈ rmDualIdeal0 P e (r_big * r_big * n) := by
  have hNa_pos := norm_pos_of_totPos ha
  have hNa_eq : (Algebra.norm ℤ a : F) = ((Algebra.norm ℤ a).natAbs : F) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hNa_pos.le]
  obtain ⟨q, hq⟩ := hdiv
  have hM₁_ne : M₁ ≠ 0 := fun h0 ↦ hr_big.pos.ne' (by simpa [h0] using hq)
  have hNa_ne : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hNa_pos.ne'
  have hq_ne : q ≠ 0 := fun h0 ↦ hr_big.pos.ne' (by simpa [h0] using hq)
  have hM₁F : (M₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr hM₁_ne
  have hNaF : ((Algebra.norm ℤ a).natAbs : F) ≠ 0 := Nat.cast_ne_zero.mpr hNa_ne
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
  have hn_ne : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  have he_ne : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  refine ⟨(((q * n : ℕ) : 𝓞 F) * (w : 𝓞 F) * a : 𝓞 F) • e,
    (P : Submodule (𝓞 F) F).smul_mem _ he.1, ?_⟩
  rw [Algebra.smul_def, map_mul, map_mul, map_natCast, shiftElem, hNa_eq]
  have hr_cast : (r_big : F) = (M₁ : F) * ((Algebra.norm ℤ a).natAbs : F) * (q : F) := by
    exact_mod_cast hq
  push_cast; rw [hr_cast]; field_simp [hM₁F, hNaF, hqF, hn_ne, he_ne]

/-- Level-`r_big² n` index `(w · s_a / r_big mod 𝓞_F, 0)` with zero second coordinate. -/
def shiftLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r_big M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : (𝓞 F)ˣ) :
    RMLevelIndex P e (r_big * r_big * n) :=
  (Submodule.Quotient.mk ⟨((w : 𝓞 F) : F) * shiftElem M₁ a / (r_big : F),
    shiftElem_mul_unit_div_mem_dualIdeal0 P he hn hr_big a ha hdiv w⟩, 0)

theorem shiftLevelIndex_fst_ne_zero
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big) (hM₁_ge : 3 ≤ M₁)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : (𝓞 F)ˣ) :
    (shiftLevelIndex P he hn hr_big a ha hdiv w).1 ≠ 0 := by
  intro h0
  rw [shiftLevelIndex, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h0
  obtain ⟨acof, hacof⟩ := exists_cofactor_norm a
  have hM₁_ne : (M₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNa_ne : (Algebra.norm ℤ a : F) ≠ 0 := Int.cast_ne_zero.mpr (norm_pos_of_totPos ha).ne'
  have hr_ne : (r_big : F) ≠ 0 := Nat.cast_ne_zero.mpr hr_big.pos.ne'
  have hzw : ((w : 𝓞 F) : F) * (a : F) / ((M₁ : F) * (Algebra.norm ℤ a : F)) / (r_big : F) = (z : F) := by
    simpa [shiftElem, mul_div_assoc] using hz.symm
  have hacofF : (a : F) * (acof : F) = (Algebra.norm ℤ a : F) := by
    simpa [map_mul] using congrArg (algebraMap (𝓞 F) F) hacof
  have hwinv : ((w⁻¹ : (𝓞 F)ˣ) : F) * ((w : 𝓞 F) : F) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hmul : ((w : 𝓞 F) : F) * (a : F) = (z : F) * (r_big : F) * ((M₁ : F) * (Algebra.norm ℤ a : F)) := by
    field_simp [hM₁_ne, hNa_ne, hr_ne] at hzw; linear_combination hzw
  have h1F : (1 : F) = (M₁ : F) * (((r_big : 𝓞 F) * ((w⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * acof * z : 𝓞 F) : F) := by
    apply mul_left_cancel₀ hNa_ne
    simp only [map_mul, map_natCast, mul_one]
    calc (Algebra.norm ℤ a : F) = (((w⁻¹ : (𝓞 F)ˣ) : F) * ((w : 𝓞 F) : F)) * ((a : F) * (acof : F)) := by
          rw [hwinv, one_mul, hacofF]
      _ = ((w⁻¹ : (𝓞 F)ˣ) : F) * (acof : F) * (((w : 𝓞 F) : F) * (a : F)) := by ring
      _ = ((w⁻¹ : (𝓞 F)ˣ) : F) * (acof : F) * ((z : F) * (r_big : F) * ((M₁ : F) * (Algebra.norm ℤ a : F))) := by
          rw [hmul]
      _ = _ := by ring
  have h1O : (1 : 𝓞 F) = (M₁ : 𝓞 F) * ((r_big : 𝓞 F) * ((w⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * acof * z) :=
    NumberField.RingOfIntegers.ext (by simpa [map_mul, map_natCast] using h1F)
  have hnorm1 : (Algebra.norm ℤ (M₁ : 𝓞 F)) ^ 2 = 1 :=
    (isUnit_iff_norm_sq_eq_one _).mp (isUnit_iff_exists_inv.mpr ⟨_, h1O.symm⟩)
  rw [show (M₁ : 𝓞 F) = algebraMap ℤ (𝓞 F) M₁ by simp, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank] at hnorm1
  have hge3 : (3 : ℤ) ^ Module.finrank ℚ F ≤ (M₁ : ℤ) ^ Module.finrank ℚ F :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hM₁_ge) _
  have h3pow : (3 : ℤ) ≤ (3 : ℤ) ^ Module.finrank ℚ F :=
    le_self_pow₀ (by norm_num) Module.finrank_pos.ne'
  nlinarith

private lemma shiftLevelIndex_u0_shift
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big) (hM₁_ge : 3 ≤ M₁)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : (𝓞 F)ˣ) :
    ∃ d₀ : 𝓞 F, (r_big : F) * rmLevelU0 P e (r_big * r_big * n)
        (shiftLevelIndex P he hn hr_big a ha hdiv w) =
      ((w : 𝓞 F) : F) * shiftElem M₁ a + (r_big : F) * (d₀ : F) := by
  let s := shiftLevelIndex P he hn hr_big a ha hdiv w
  have hne : s.1 ≠ 0 := shiftLevelIndex_fst_ne_zero P he hn hr_big hM₁_ge a ha hdiv w
  have hsub : rmLevelU0 P e (r_big * r_big * n) s -
      ((w : 𝓞 F) : F) * shiftElem M₁ a / (r_big : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [rmLevelU0, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    let x_out : rmDualIdeal0 P e (r_big * r_big * n) := Quotient.out s.1
    let x_raw : rmDualIdeal0 P e (r_big * r_big * n) :=
      ⟨((w : 𝓞 F) : F) * shiftElem M₁ a / (r_big : F),
        shiftElem_mul_unit_div_mem_dualIdeal0 P he hn hr_big a ha hdiv w⟩
    have hq : Submodule.Quotient.mk (p := (rmLatIdeal0 (F := F)).submoduleOf
        (rmDualIdeal0 P e (r_big * r_big * n))) (x_out - x_raw) = 0 := by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]
      exact Quotient.out_eq s.1
    exact (Submodule.Quotient.mk_eq_zero
      ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e (r_big * r_big * n)))).mp hq
  obtain ⟨d₀, hd₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hsub
  refine ⟨d₀, ?_⟩
  have hr_ne : (r_big : F) ≠ 0 := Nat.cast_ne_zero.mpr hr_big.pos.ne'
  have hdF : (d₀ : F) = rmLevelU0 P e (r_big * r_big * n) s -
      ((w : 𝓞 F) : F) * shiftElem M₁ a / (r_big : F) := hd₀
  field_simp [hr_ne] at hdF ⊢; linear_combination -hdF

theorem finite_shiftQuadExp_fiber {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₁ : ℕ} (hn : n ≠ 0) (a : 𝓞 F) (w : (𝓞 F)ˣ) (ν : F) :
    {x : 𝓞 F | ((n : F) / 2) * e * ((x : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν}.Finite := by
  by_cases hne : ({x : 𝓞 F | ((n : F) / 2) * e *
      ((x : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hc : ((n : F) / 2) * e ≠ 0 :=
      mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero) (ne_zero_of_isTotallyPositive he)
    refine ((Set.toFinite ({(x₀ : F), -(x₀ : F) - 2 * (((w : 𝓞 F) : F) * shiftElem M₁ a)} : Set F)).preimage
      Subtype.val_injective.injOn).subset fun x hx ↦ ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (hx.trans hx₀.symm)) with h | h
    · exact Or.inl (show (x : F) = (x₀ : F) from by
        have h' : (x : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a =
            (x₀ : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a := h
        linear_combination h')
    · exact Or.inr (Set.mem_singleton_iff.mpr (show (x : F) =
        -(x₀ : F) - 2 * (((w : 𝓞 F) : F) * shiftElem M₁ a) from by
        have h' : (x : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a =
            -((x₀ : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) := h
        linear_combination h'))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Exact `q`-series coefficient of `rmLevelThetaNullQSeries` at `shiftLevelIndex ... w`:
counts `{x : 𝓞 F | (n/2) e (x + w s_a)² = ν}` independently of `ζ`. -/
theorem rmLevelThetaNullQSeries_shiftLevelIndex_coeff
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big M₁ : ℕ} (hn : Odd n) (hr_big : Odd r_big) (hM₁_ge : 3 ≤ M₁)
    (a : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hdiv : M₁ * (Algebra.norm ℤ a).natAbs ∣ r_big) (w : (𝓞 F)ˣ)
    {R : Type*} [CommRing R] (ζ : Rˣ)
    (ν : PosSupport (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') hn.pos.ne'))) :
    (rmLevelThetaNullQSeries P he hn hr_big (shiftLevelIndex P he hn hr_big a ha hdiv w) ζ).coeff ν =
      ((finite_shiftQuadExp_fiber he.2.1 hn.pos.ne' (M₁ := M₁) a w ν.1).toFinset.card : R) := by
  let s := shiftLevelIndex P he hn hr_big a ha hdiv w
  have hu1 : rmLevelU1 P e (r_big * r_big * n) s = 0 := by simp [s, shiftLevelIndex, rmLevelU1]
  have hph (x : 𝓞 F) : rmLevelPhaseInt P e n r_big s x = 0 := by simp [rmLevelPhaseInt, hu1]
  obtain ⟨d₀, hu⟩ := shiftLevelIndex_u0_shift P he hn hr_big hM₁_ge a ha hdiv w
  change ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset,
      ((ζ ^ rmLevelPhaseInt P e n r_big s x : Rˣ) : R) = _
  simp_rw [hph, zpow_zero, Units.val_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun x _ ↦ x + (r_big : 𝓞 F) * d₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    change ((n : F) / 2) * e * ((x : F) + (r_big : F) * rmLevelU0 P e (r_big * r_big * n) s) ^ 2 = ν.1 at hx
    rw [hu] at hx
    change ((n : F) / 2) * e * (((x + (r_big : 𝓞 F) * d₀ : 𝓞 F) : F) +
      ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1
    rw [show (((x + (r_big : 𝓞 F) * d₀ : 𝓞 F) : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) =
      (x : F) + (((w : 𝓞 F) : F) * shiftElem M₁ a + (r_big : F) * (d₀ : F)) by
        push_cast; ring]
    exact hx
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    refine ⟨y - (r_big : 𝓞 F) * d₀, (Set.Finite.mem_toFinset _).mpr ?_, sub_add_cancel _ _⟩
    have hy' : ((n : F) / 2) * e * ((y : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a) ^ 2 = ν.1 := hy
    change ((n : F) / 2) * e * (((y - (r_big : 𝓞 F) * d₀ : 𝓞 F) : F) +
      (r_big : F) * rmLevelU0 P e (r_big * r_big * n) s) ^ 2 = ν.1
    rw [hu, show (((y - (r_big : 𝓞 F) * d₀ : 𝓞 F) : F) +
        (((w : 𝓞 F) : F) * shiftElem M₁ a + (r_big : F) * (d₀ : F))) =
      (y : F) + ((w : 𝓞 F) : F) * shiftElem M₁ a by push_cast; ring]
    exact hy'

end ShiftIndex

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
