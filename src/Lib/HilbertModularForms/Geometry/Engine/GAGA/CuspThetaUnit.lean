module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Cusp Unit Property of the Rank-1-over-`𝓞_F` Theta Null `θ_0(0)`

Proves `CuspThetaUnitPkg`: for any totally real field `F`, odd polarization choice `e`, odd `n, r`,
base ring `R`, unit `ζ : Rˣ`, `ℤ`-lattice `L ≤ M_hi` containing `((n : F) / 2) * e * x^2` for all
`x ∈ 𝓞_F`, and unit subgroup `U ≤ (𝓞_F)ˣ_+` consisting of squares of units (`u = v^2`)
preserving `L`:
- lifts the `s = 0` formal theta null `θ_0(0)` directly into `FormalRingQ0Lat L M_hi hL_hi U hU hUL R`;
- proves `constCoeff = 1` and `IsUnit` for `θ_0(0)`, `θ_0(0)^2`, and `θ_0(0)^{4·2^g}`;
- proves coefficient-by-coefficient equality with `rmLevelThetaNullQSeries P he hn hr 0 ζ`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section CuspThetaUnit

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma rmLevelQuadExp_zero_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (x : 𝓞 F) :
    rmLevelQuadExp P e n r 0 x = ((n : F) / 2) * e * (x : F) ^ 2 := by
  simp [rmLevelQuadExp, rmLevelU0]

omit [NumberField.IsTotallyReal F] in
private lemma rmLevelPhaseInt_zero_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (x : 𝓞 F) :
    rmLevelPhaseInt P e n r 0 x = 0 := by
  simp [rmLevelPhaseInt, rmLevelU0, rmLevelU1]

/-- Raw formal `q`-series of `θ_0(0)` inside `FormalQSeries F M_hi R`. -/
def theta0RawSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n)
    (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F M_hi R where
  coeff ν :=
    ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset,
      ((ζ ^ rmLevelPhaseInt P e n r 0 x : Rˣ) : R)

theorem theta0RawSeries_coeff_eq_rmLevelThetaNullQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {R : Type*} [CommRing R] (ζ : Rˣ)
    (ν : PosSupport M_hi)
    (ν' : PosSupport (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')))
    (hν : ν.1 = ν'.1) :
    (theta0RawSeries P he hn M_hi ζ (r := r)).coeff ν =
      (rmLevelThetaNullQSeries P he hn hr 0 ζ).coeff ν' := by
  simp only [theta0RawSeries, rmLevelThetaNullQSeries, hν]

/-- `U`-invariance of `theta0RawSeries` whenever every `u ∈ U` is a square `u = v^2` in `(𝓞 F)ˣ`. -/
theorem theta0RawSeries_smulUnit (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n)
    (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {R : Type*} [CommRing R] (ζ : Rˣ)
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hsq : ∃ v : (𝓞 F)ˣ, u = v ^ 2) :
    FormalQSeries.smulUnit u hu (theta0RawSeries P he hn M_hi ζ (r := r)) =
      theta0RawSeries P he hn M_hi ζ (r := r) := by
  obtain ⟨v, rfl⟩ := hsq
  ext ν
  change (∑ y ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0
      (((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1)).toFinset,
        ((ζ ^ rmLevelPhaseInt P e n r 0 y : Rˣ) : R)) =
    ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset,
      ((ζ ^ rmLevelPhaseInt P e n r 0 x : Rˣ) : R)
  have hvv : (((v : 𝓞 F) : F)) * ((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) = 1 := by
    exact_mod_cast congrArg (algebraMap (𝓞 F) F) (show (v : 𝓞 F) * (v⁻¹ : (𝓞 F)ˣ) = 1 by simp)
  have hv_inv_sq : ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = ((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) ^ 2 := by
    rw [show ((v ^ 2)⁻¹ : (𝓞 F)ˣ) = v⁻¹ ^ 2 by rw [inv_pow]]
    simp
  refine Finset.sum_bij (fun y _ ↦ (v : 𝓞 F) * y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp_zero_eq] at hy ⊢
    have hmul : (((v : 𝓞 F) : F) ^ 2) * ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
      rw [hv_inv_sq, ← mul_pow, hvv, one_pow]
    calc ((n : F) / 2) * e * (((v : 𝓞 F) * y : 𝓞 F) : F) ^ 2
        = ((v : 𝓞 F) : F) ^ 2 * (((n : F) / 2) * e * (y : F) ^ 2) := by push_cast; ring
      _ = ((v : 𝓞 F) : F) ^ 2 * (((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1) := by rw [hy]
      _ = (((v : 𝓞 F) : F) ^ 2 * ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) * ν.1 := by ring
      _ = ν.1 := by rw [hmul, one_mul]
  · intro y₁ _ y₂ _ h
    exact v.isUnit.mul_left_cancel h
  · intro x hx
    refine ⟨((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * x, ?_, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp_zero_eq] at hx ⊢
    calc ((n : F) / 2) * e * ((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * x : 𝓞 F) : F) ^ 2
        = ((((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ^ 2) * (((n : F) / 2) * e * (x : F) ^ 2) := by push_cast; ring
      _ = ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 := by rw [← hv_inv_sq, hx]
  · intro y _
    simp [rmLevelPhaseInt_zero_eq]

/-- **Unconditional Pillar 2 (`S10`) instance:** lifts `θ_0(0)` into `FormalRingQ0Lat L M_hi ... R`
with constant term `1`, proving `IsUnit` for `θ_0(0)`, `θ_0(0)^2`, and `θ_0(0)^{4·2^g}`. -/
def cuspThetaUnitPkg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (hU_sq : ∀ u ∈ U, ∃ v : (𝓞 F)ˣ, u = v ^ 2)
    (hL_quad : ∀ x : 𝓞 F, ((n : F) / 2) * e * (x : F) ^ 2 ∈ L)
    (R : Type*) [CommRing R] (ζ : Rˣ) :
    CuspThetaUnitPkg P he hn hr L M_hi hL_hi U hU hUL R ζ :=
  let f0 : FormalRingQ0 M_hi U hU R :=
    ⟨theta0RawSeries P he hn M_hi ζ (r := r),
      fun u ↦ theta0RawSeries_smulUnit P he hn M_hi ζ (hU u.2) (hU_sq u.1 u.2)⟩
  let θ0 : FormalRingQ0Lat L M_hi hL_hi U hU hUL R :=
    ⟨f0, fun ν hν ↦ Finset.sum_eq_zero fun x hx ↦ False.elim <| hν <| by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmLevelQuadExp_zero_eq] at hx
      exact hx ▸ hL_quad x⟩
  have hconst : FormalRingQ0Lat.constCoeffHom R θ0 = 1 := by
    have hcoeff : ((n : F) / 2) * e ≠ 0 :=
      mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') two_ne_zero)
        (ne_zero_of_isTotallyPositive he.2.1)
    have hfin : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0
        (PosSupport.zero M_hi).1).toFinset = {(0 : 𝓞 F)} := by
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
        rmLevelQuadExp_zero_eq, PosSupport.zero]
      rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by simp [h]⟩
    change (∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0
        (PosSupport.zero M_hi).1).toFinset, ((ζ ^ rmLevelPhaseInt P e n r 0 x : Rˣ) : R)) = 1
    rw [hfin, Finset.sum_singleton, rmLevelPhaseInt_zero_eq, zpow_zero, Units.val_one]
  have hunit : IsUnit θ0 :=
    (isUnit_iff_constCoeff_formalRingQ0Lat θ0).mpr (by rw [show θ0.1.1.coeff (PosSupport.zero M_hi) =
      FormalRingQ0Lat.constCoeffHom R θ0 from rfl, hconst]; exact isUnit_one)
  { theta0 := θ0
    constCoeff_theta0 := hconst
    isUnit_theta0 := hunit
    constCoeff_theta0_sq := by rw [map_pow, hconst, one_pow]
    isUnit_theta0_sq := hunit.pow 2
    isUnit_theta0_augPow := hunit.pow _ }

end CuspThetaUnit

end Lib.HilbertModularForms.Geometry.Engine.GAGA
