module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaTori
import Lib.Shimura.ComplexTheta.DimensionFormula

/-!
# τ-Independent RM Dual-Torsion Model, Lagrangian Index `RMThetaIndex`, and Weil Pairing

Constructs the `τ`-independent coordinate lattices `rmDualIdeal0 = (ne)⁻¹ P`,
`rmDualIdeal1 = (ne)⁻¹ 𝔡⁻¹`, the finite Lagrangian index groups `RMThetaIndex P e n` and
`RMDualIndex1 P e n`, the nondegenerate symplectic Weil pairing `rmWeilPair`, and identifies
`rmDualTorsion P e n τ ≃+ RMThetaIndex P e n × RMDualIndex1 P e n`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F]

/-- First period lattice ideal `𝓞_F ⊆ F` viewed as a `ℤ`-submodule of `F`. -/
def rmLatIdeal0 : Submodule ℤ F :=
  ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

/-- Second period lattice ideal `P⁻¹ 𝔡⁻¹ ⊆ F` viewed as a `ℤ`-submodule of `F`. -/
def rmLatIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ F :=
  ((polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).restrictScalars ℤ

/-- First dual-lattice coordinate ideal `(n e)⁻¹ P ⊆ F` as a `ℤ`-submodule of `F`. -/
def rmDualIdeal0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) : Submodule ℤ F :=
  (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
    (P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).restrictScalars ℤ

/-- Second dual-lattice coordinate ideal `(n e)⁻¹ 𝔡⁻¹ ⊆ F` as a `ℤ`-submodule of `F`. -/
def rmDualIdeal1 (e : F) (n : ℕ) : Submodule ℤ F :=
  (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).restrictScalars ℤ

/-- First Lagrangian quotient `(n e)⁻¹ P / 𝓞_F` indexing the canonical RM theta basis. -/
abbrev RMThetaIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) : Type :=
  rmDualIdeal0 P e n ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e n)

/-- Second Lagrangian quotient `(n e)⁻¹ 𝔡⁻¹ / P⁻¹ 𝔡⁻¹` acting by diagonal characters. -/
abbrev RMDualIndex1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) : Type :=
  rmDualIdeal1 e n ⧸ (rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n)

/-- Chosen representative in `(n e)⁻¹ P ⊆ F` of `a : RMThetaIndex P e n`. -/
def rmThetaLift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (a : RMThetaIndex P e n) : F := (Quotient.out a : rmDualIdeal0 P e n).1

/-- Chosen representative in `(n e)⁻¹ 𝔡⁻¹ ⊆ F` of `b : RMDualIndex1 P e n`. -/
def rmDualLift1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (b : RMDualIndex1 P e n) : F := (Quotient.out b : rmDualIdeal1 e n).1

/-- Symplectic Weil pairing `⟨a, b⟩ = exp(2πi n · Tr_{F/ℚ}(e a b))`. -/
def rmWeilPair (e : F) (n : ℕ) (a b : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (Algebra.trace ℚ F (e * a * b) : ℂ))

private theorem spanSingleton_nsmul_le (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (n : ℕ) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) ≤ (P : FractionalIdeal (𝓞 F)⁰ F) :=
  FractionalIdeal.spanSingleton_le_iff_mem.mpr <| by
    simpa [Algebra.smul_def] using
      ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (n : 𝓞 F) he

private theorem mul_mem_dual_one_iff_mem_rmDualIdeal1 {e : F} (he0 : e ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (b : F) :
    b ∈ rmDualIdeal1 e n ↔
      ((n : F) * e) * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  exact ⟨fun ⟨y, hy, hyb⟩ ↦ by rw [hyb, mul_inv_cancel_left₀ hne]; exact hy,
    fun h ↦ ⟨((n : F) * e) * b, h, (inv_mul_cancel_left₀ hne b).symm⟩⟩

theorem rmLatIdeal0_le_rmDualIdeal0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    rmLatIdeal0 (F := F) ≤ rmDualIdeal0 P e n := by
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  have hle : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
    calc (1 : FractionalIdeal (𝓞 F)⁰ F)
        = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) := by
          rw [inv_mul_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hne)]
      _ ≤ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
            (P : FractionalIdeal (𝓞 F)⁰ F) := by
          gcongr; exact spanSingleton_nsmul_le P he n
  exact fun _ hx ↦ hle hx

theorem rmLatIdeal1_le_rmDualIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    rmLatIdeal1 P ≤ rmDualIdeal1 e n := by
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  have hinv : (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ := by
    calc (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹
        = (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
              (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹) := by
          rw [mul_inv_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hne), mul_one]
      _ ≤ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            ((P : FractionalIdeal (𝓞 F)⁰ F) *
              (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹) := by
          gcongr; exact spanSingleton_nsmul_le P he n
      _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ P.ne_zero, one_mul]
  have hle : (polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) ≤
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coe_polarizationCoordinateIdeal]; gcongr
  exact fun _ hx ↦ hle hx

theorem rmThetaLift_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (a : RMThetaIndex P e n) : rmThetaLift P e n a ∈ rmDualIdeal0 P e n :=
  (Quotient.out a : rmDualIdeal0 P e n).2

theorem rmThetaLift_zero_mem_lat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) :
    rmThetaLift P e n 0 ∈ rmLatIdeal0 (F := F) := by
  have hq : Submodule.Quotient.mk (Quotient.out (0 : RMThetaIndex P e n)) =
      (0 : RMThetaIndex P e n) := Quotient.out_eq (0 : RMThetaIndex P e n)
  exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e n))).mp hq

theorem rmThetaLift_notMem_lat_of_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    {a : RMThetaIndex P e n} (ha : a ≠ 0) :
    rmThetaLift P e n a ∉ rmLatIdeal0 (F := F) := by
  intro hmem
  apply ha
  rw [← Quotient.out_eq a]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem

theorem rmWeilPair_eq_of_sub_mem_left {e : F} {n : ℕ} {a₁ a₂ b : F}
    (ha : a₁ - a₂ ∈ rmLatIdeal0 (F := F)) (hb : b ∈ rmDualIdeal1 e n) (he0 : e ≠ 0) (hn : n ≠ 0) :
    rmWeilPair e n a₁ b = rmWeilPair e n a₂ b := by
  have hb' := (mul_mem_dual_one_iff_mem_rmDualIdeal1 he0 hn b).mp hb
  have hmem : (a₁ - a₂) * (((n : F) * e) * b) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [one_mul] using FractionalIdeal.mul_mem_mul (ha : a₁ - a₂ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) hb'
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hmem
    1 (FractionalIdeal.one_mem_one _)
  have htr : (n : ℚ) * Algebra.trace ℚ F (e * a₁ * b) =
      (n : ℚ) * Algebra.trace ℚ F (e * a₂ * b) + (k : ℚ) := by
    have hk' : Algebra.trace ℚ F ((a₁ - a₂) * (((n : F) * e) * b)) = (k : ℚ) := by
      simpa [Algebra.traceForm_apply] using hk.symm
    have hlin : (a₁ - a₂) * (((n : F) * e) * b) = (n : ℚ) • (e * a₁ * b - e * a₂ * b) := by
      rw [Rat.smul_def, Rat.cast_natCast]; ring
    rw [hlin, map_smul, map_sub, smul_eq_mul] at hk'
    linarith
  have htrC := congrArg (fun q : ℚ ↦ (q : ℂ)) htr
  push_cast at htrC
  have hexp : 2 * Real.pi * Complex.I * (n : ℂ) * (Algebra.trace ℚ F (e * a₁ * b) : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) * (Algebra.trace ℚ F (e * a₂ * b) : ℂ) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination (2 * Real.pi * Complex.I) * htrC
  rw [rmWeilPair, rmWeilPair, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem rmWeilPair_eq_one_forall_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he0 : e ≠ 0) {n : ℕ} (hn : n ≠ 0) {a : F} (_ha : a ∈ rmDualIdeal0 P e n) :
    (∀ b ∈ rmDualIdeal1 e n, rmWeilPair e n a b = 1) ↔ a ∈ rmLatIdeal0 (F := F) := by
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdual_iff : (∀ b ∈ rmDualIdeal1 e n, rmWeilPair e n a b = 1) ↔
      ∀ c ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        Algebra.traceForm ℚ F a c ∈ (algebraMap ℤ ℚ).range := by
    constructor
    · intro h c hc
      have hb : ((n : F) * e)⁻¹ * c ∈ rmDualIdeal1 e n :=
        (mul_mem_dual_one_iff_mem_rmDualIdeal1 he0 hn _).mpr (by rwa [mul_inv_cancel_left₀ hne])
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (h _ hb)
      have hmul_eq : (n : ℂ) * (Algebra.trace ℚ F (e * a * (((n : F) * e)⁻¹ * c)) : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ hpi (by linear_combination hk)
      have hq : (n : ℚ) * Algebra.trace ℚ F (e * a * (((n : F) * e)⁻¹ * c)) = (k : ℚ) :=
        Rat.cast_injective (α := ℂ) (by simpa using hmul_eq)
      have hac : (n : ℚ) • (e * a * (((n : F) * e)⁻¹ * c)) = a * c := by
        rw [Rat.smul_def, Rat.cast_natCast]; field_simp [hne]
      refine ⟨k, ?_⟩
      rw [Algebra.traceForm_apply, ← hac, map_smul, smul_eq_mul]
      exact hq.symm
    · intro h b hb
      obtain ⟨k, hk⟩ := h _ ((mul_mem_dual_one_iff_mem_rmDualIdeal1 he0 hn b).mp hb)
      have htr : (n : ℚ) * Algebra.trace ℚ F (e * a * b) = (k : ℚ) := by
        have hlin : (n : ℚ) • (e * a * b) = a * (((n : F) * e) * b) := by
          rw [Rat.smul_def, Rat.cast_natCast]; ring
        rw [← smul_eq_mul, ← map_smul, hlin]
        simpa [Algebra.traceForm_apply] using hk.symm
      have htrC := congrArg (fun q : ℚ ↦ (q : ℂ)) htr
      push_cast at htrC
      rw [rmWeilPair, show 2 * Real.pi * Complex.I * (n : ℂ) *
          (Algebra.trace ℚ F (e * a * b) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        linear_combination (2 * Real.pi * Complex.I) * htrC]
      exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hdual_iff, ← FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), FractionalIdeal.dual_dual]
  rfl

section TotallyReal
variable [NumberField.IsTotallyReal F]

theorem mem_rmDualLattice_periodMap_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he0 : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (x : Fin 2 → F) :
    rmPeriodMap τ x ∈ rmDualLattice P e n τ ↔
      x 0 ∈ rmDualIdeal0 P e n ∧ x 1 ∈ rmDualIdeal1 e n := by
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  have hmul (M : FractionalIdeal (𝓞 F)⁰ F) (z : F) :
      ((n : F) * e) * z ∈ M ↔ z ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e)⁻¹ * M := by
    rw [FractionalIdeal.mem_singleton_mul]
    exact ⟨fun h ↦ ⟨((n : F) * e) * z, h, by field_simp [hne]⟩,
      fun ⟨y, hy, hyz⟩ ↦ by rw [hyz, mul_inv_cancel_left₀ hne]; exact hy⟩
  simp only [rmDualIdeal0, rmDualIdeal1, Submodule.restrictScalars_mem,
    FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv]
  rw [← hmul (P : FractionalIdeal (𝓞 F)⁰ F) (x 0), ← hmul (FractionalIdeal.dual ℤ ℚ 1) (x 1)]
  change rmPeriodMap τ x ∈ rmDualLattice P e n τ ↔
    (((n : F) * e) • x) 0 ∈ (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      (((n : F) * e) • x) 1 ∈ FractionalIdeal.dual ℤ ℚ 1
  rw [← mem_dualSubmodule_polarizationLattice (c := (P : FractionalIdeal (𝓞 F)⁰ F)) P.ne_zero]
  simp only [RealComplexForm.dualLattice, Submodule.copy_eq, LinearMap.BilinForm.mem_dualSubmodule,
    Submodule.mem_one, rmLattice, Submodule.mem_map, Submodule.restrictScalars_mem,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, rmAutomorphyForm_riemannForm_periodMap]
  refine forall₂_congr fun y _ ↦ ?_
  have heq : (n : ℝ) * (Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) : ℝ) =
      -((TauCeti.traceWedgeForm ℚ 1 (((n : F) * e) • x) y : ℚ) : ℝ) := by
    have htr : (n : ℚ) * Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) =
        -TauCeti.traceWedgeForm ℚ 1 (((n : F) * e) • x) y := by
      rw [TauCeti.traceWedgeForm_apply, ← nsmul_eq_mul, ← map_nsmul, ← map_neg, nsmul_eq_mul]
      congr 1; simp only [Pi.smul_apply, smul_eq_mul, one_mul]; ring
    exact_mod_cast congrArg (algebraMap ℚ ℝ) htr
  rw [heq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, Rat.cast_injective (by simpa [map_neg] using congrArg Neg.neg hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by simp [map_neg, ← hk]⟩⟩

theorem nonempty_rmDualTorsion_addEquiv_prod (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    Nonempty (rmDualTorsion P e n τ ≃+ RMThetaIndex P e n × RMDualIndex1 P e n) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hAH := rmIsAppellHumbert P he.1 n τ
  have hpos := rmAutomorphyForm_isPosRiemann he.2.1 hn τ
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let L₀ : Submodule ℤ (Fin 2 → F) :=
    (polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ
  let D₀ : Submodule ℤ (Fin 2 → F) := (rmDualLattice P e n τ).comap (rmPeriodMap τ)
  have hD_map : Submodule.map (rmPeriodMap τ) D₀ = rmDualLattice P e n τ := by
    refine le_antisymm (Submodule.map_comap_le (rmPeriodMap τ) _) fun v hv ↦ ?_
    obtain ⟨N, hN, hNL⟩ := hAH.exists_nsmul_mem_of_mem_dualLattice
    obtain ⟨y, _, hy_eq⟩ := hNL v hv
    have hsmul : (N : ℝ) • rmPeriodMap τ ((N : F)⁻¹ • y) = (N : ℝ) • v := by
      rw [Nat.cast_smul_eq_nsmul ℝ N v, ← hy_eq, Nat.cast_smul_eq_nsmul ℝ N,
        ← map_nsmul, ← Nat.cast_smul_eq_nsmul F N, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]
    have heq := (smul_right_inj (Nat.cast_ne_zero.mpr hN)).mp hsmul
    exact ⟨(N : F)⁻¹ • y, by simpa [D₀, heq] using hv, heq⟩
  let eD : D₀ ≃ₗ[ℤ] rmDualLattice P e n τ :=
    (Submodule.equivMapOfInjective (rmPeriodMap τ) (rmPeriodMap_injective τ) D₀).trans
      (LinearEquiv.ofEq _ _ hD_map)
  have hmapL : (L₀.submoduleOf D₀).map (eD : D₀ →ₗ[ℤ] rmDualLattice P e n τ) =
      (rmLattice P τ).submoduleOf (rmDualLattice P e n τ) := by
    ext ⟨v, hv⟩
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    refine ⟨fun ⟨⟨x, _⟩, hxL, hx⟩ ↦ ?_,
      fun ⟨x, hxL, hxv⟩ ↦ ⟨⟨x, by simpa [D₀, hxv] using hv⟩, hxL, Subtype.ext hxv⟩⟩
    obtain ⟨rfl⟩ := (congrArg Subtype.val hx : rmPeriodMap τ x = v)
    exact Submodule.mem_map_of_mem hxL
  have hD_mem (x : Fin 2 → F) : x ∈ D₀ ↔ x 0 ∈ rmDualIdeal0 P e n ∧ x 1 ∈ rmDualIdeal1 e n :=
    mem_rmDualLattice_periodMap_iff P he0 hn τ x
  let ψ : D₀ →ₗ[ℤ] RMThetaIndex P e n × RMDualIndex1 P e n :=
    { toFun x := (Submodule.Quotient.mk ⟨x.1 0, (hD_mem x.1).mp x.2 |>.1⟩,
        Submodule.Quotient.mk ⟨x.1 1, (hD_mem x.1).mp x.2 |>.2⟩)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker : LinearMap.ker ψ = L₀.submoduleOf D₀ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    change Submodule.Quotient.mk (⟨x 0, (hD_mem x).mp hx |>.1⟩ : rmDualIdeal0 P e n) = 0 ∧
      Submodule.Quotient.mk (⟨x 1, (hD_mem x).mp hx |>.2⟩ : rmDualIdeal1 e n) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, L₀,
      Submodule.restrictScalars_mem, mem_polarizationLattice, rmLatIdeal0, rmLatIdeal1,
      FractionalIdeal.mem_coeToSubmodule, coe_polarizationCoordinateIdeal]
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q₀, q₁⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    exact ⟨⟨![a.1, b.1], (hD_mem ![a.1, b.1]).mpr ⟨a.2, b.2⟩⟩, rfl⟩
  let e1 := (Submodule.Quotient.equiv _ _ eD hmapL).symm
  let e2 := (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)
  exact ⟨(e1.trans e2).toAddEquiv⟩

omit [NumberField.IsTotallyReal F] in
private theorem relIndex_fractionalIdeal {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ I) :
    ((J : Submodule (𝓞 F) F).toAddSubgroup.relIndex (I : Submodule (𝓞 F) F).toAddSubgroup : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let e (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    (integralBasis F).indexEquiv (basisOfFractionalIdeal F L)
  let b (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := (basisOfFractionalIdeal F L).reindex (e L).symm
  have closure_eq (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      (L : Submodule (𝓞 F) F).toAddSubgroup = AddSubgroup.closure (Set.range (b L)) := by
    ext x; simp [b, ← Submodule.span_int_eq_addSubgroupClosure, mem_span_basisOfFractionalIdeal]
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hJI (b J) (b I) (closure_eq J) (closure_eq I),
    ← det_basisOfFractionalIdeal_eq_absNorm F I (e I),
    ← det_basisOfFractionalIdeal_eq_absNorm F J (e J), ← (integralBasis F).det_mul_det (b I) (b J),
    abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr ((integralBasis F).isUnit_det _).ne_zero)]

private theorem card_rmThetaIndex_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (RMThetaIndex P e n) = n ^ Module.finrank ℚ F * polDegree P e := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  let u : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hne)
  let I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := u⁻¹ * P
  let J₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1
  have hI₀_val : (I₀ : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simp [I₀, u, Units.val_mul, Units.val_inv_eq_inv_val]
  have hJI₀ : (J₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ I₀ := fun x hx ↦ by
    rw [hI₀_val]; exact rmLatIdeal0_le_rmDualIdeal0 P he.1 he0 hn hx
  have hI₀_eq : (I₀ : Submodule (𝓞 F) F).toAddSubgroup = (rmDualIdeal0 P e n).toAddSubgroup := by
    ext x; simp [I₀, u, rmDualIdeal0, Units.val_mul, Units.val_inv_eq_inv_val]
  have hJ₀_eq : (J₀ : Submodule (𝓞 F) F).toAddSubgroup = (rmLatIdeal0 (F := F)).toAddSubgroup := rfl
  have hcard : Nat.card (RMThetaIndex P e n) =
      (J₀ : Submodule (𝓞 F) F).toAddSubgroup.relIndex (I₀ : Submodule (𝓞 F) F).toAddSubgroup := by
    rw [hI₀_eq, hJ₀_eq]; rfl
  have hpol : (polDegree P e : ℚ) =
      |Algebra.norm ℚ e| / FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hcoe : ((polIndexIdeal P e : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
        calc FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
          _ ≤ (P : FractionalIdeal (𝓞 F)⁰ F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
              gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr he.1
          _ = 1 := mul_inv_cancel₀ P.ne_zero
      ext x
      simp only [FractionalIdeal.mem_coeIdeal, polIndexIdeal, Submodule.mem_comap,
        Algebra.linearMap_apply, FractionalIdeal.mem_coeToSubmodule]
      refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hle hx)
      exact ⟨a, ha.symm ▸ hx, ha⟩
    rw [polDegree, ← FractionalIdeal.coeIdeal_absNorm (K := F), hcoe, map_mul,
      FractionalIdeal.absNorm_span_singleton, map_inv₀, div_eq_mul_inv]
  have hn_norm : |Algebra.norm ℚ (n : F)| = (n : ℚ) ^ Module.finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F) n, Algebra.norm_algebraMap,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)]
  have hq : (Nat.card (RMThetaIndex P e n) : ℚ) =
      ((n ^ Module.finrank ℚ F * polDegree P e : ℕ) : ℚ) := by
    rw [hcard, relIndex_fractionalIdeal hJI₀]
    simp only [I₀, J₀, u, Units.val_mul, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, map_mul, map_inv₀, FractionalIdeal.absNorm_one,
      FractionalIdeal.absNorm_span_singleton, hn_norm]
    have hP0 : FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr P.ne_zero
    have heN0 : |Algebra.norm ℚ e| ≠ 0 :=
      abs_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr he0)
    rw [Nat.cast_mul, Nat.cast_pow, hpol]; field_simp [hP0, heN0, hn]
  exact Nat.cast_injective hq

theorem finite_rmThetaIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) :
    Finite (RMThetaIndex P e n) := by
  have hd0 : polDegree P e ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr
      (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 (ne_zero_of_isTotallyPositive he.2.1))
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_rmThetaIndex_eq P he hn]
  exact mul_ne_zero (pow_ne_zero _ hn) hd0

theorem card_rmThetaIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (RMThetaIndex P e n) = n ^ Module.finrank ℚ F * polDegree P e :=
  card_rmThetaIndex_eq P he hn

end TotallyReal

end Lib.HilbertModularForms.Geometry.Engine
