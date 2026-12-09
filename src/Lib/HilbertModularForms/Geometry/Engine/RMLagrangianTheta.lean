module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordParity
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMThetaBasis
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Exact RM Lagrangian Subgroup, Theta Bicharacter, and Parity on `rmLevelThetaCoord`

Defines the exact maximal isotropic (Lagrangian) subgroup `rmLagrangian P he hn r` of
`RMLevelIndex P e (r² n)` and the `τ`-independent odd-order bicharacter `rmLevelBicharacterVal`,
and proves all five complex theta-structure identities: additivity, symmetry `c s (-t) = c t s`,
Lagrangian invariance `θ_s = θ_0` for `s ∈ rmLagrangian`, exact parity `θ_s(-z) = θ_{-s}(z)`,
and character-sum orthogonality `∑_{l ∈ Lg} c(s, l)² = 0` for `s ∉ rmLagrangian`.
-/

@[expose] public section

noncomputable section

open Complex Finset NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Exact maximal isotropic (Lagrangian) subgroup of `RMLevelIndex P e (r² n)`: pairs `(a, b)`
with `r • a = 0` and `r * rmDualLift1 b ∈ rmDualIdeal1 e n`. -/
def rmLagrangian (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ) :
    AddSubgroup (RMLevelIndex P e (r * r * n)) where
  carrier := {s | r • s.1 = 0 ∧ (r : F) * rmDualLift1 P e (r * r * n) s.2 ∈ rmDualIdeal1 e n}
  zero_mem' := by
    refine ⟨smul_zero r, ?_⟩
    have h0 : rmDualLift1 P e (r * r * n) 0 ∈ rmLatIdeal1 P :=
      (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e (r * r * n)))).mp
        (Quotient.out_eq (0 : RMDualIndex1 P e (r * r * n)))
    simpa [zsmul_eq_mul] using (rmDualIdeal1 e n).smul_mem (r : ℤ)
      (rmLatIdeal1_le_rmDualIdeal1 P he.1 (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' h0)
  add_mem' := by
    intro a b ha hb
    refine ⟨by simp [smul_add, ha.1, hb.1], ?_⟩
    have hdiff : rmDualLift1 P e (r * r * n) (a + b).2 -
        (rmDualLift1 P e (r * r * n) a.2 + rmDualLift1 P e (r * r * n) b.2) ∈ rmLatIdeal1 P := by
      change (Quotient.out (a + b).2 - (Quotient.out a.2 + Quotient.out b.2)) ∈
        (rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e (r * r * n))
      rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_add]
      exact (Quotient.out_eq (a + b).2).trans
        (congrArg₂ (· + ·) (Quotient.out_eq a.2).symm (Quotient.out_eq b.2).symm)
    have hsm := (rmDualIdeal1 e n).smul_mem (r : ℤ)
      (rmLatIdeal1_le_rmDualIdeal1 P he.1 (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' hdiff)
    simpa [zsmul_eq_mul, mul_sub, mul_add] using add_mem hsm (add_mem ha.2 hb.2)
  neg_mem' := by
    intro a ha
    refine ⟨by simp [ha.1], ?_⟩
    have hdiff : rmDualLift1 P e (r * r * n) (-a).2 + rmDualLift1 P e (r * r * n) a.2 ∈
        rmLatIdeal1 P := by
      change (Quotient.out (-a).2 + Quotient.out a.2) ∈
        (rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e (r * r * n))
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add]
      have h1 : (Submodule.Quotient.mk (Quotient.out (-a).2) : RMDualIndex1 P e (r * r * n)) = (-a).2 :=
        Quotient.out_eq _
      have h2 : (Submodule.Quotient.mk (Quotient.out a.2) : RMDualIndex1 P e (r * r * n)) = a.2 :=
        Quotient.out_eq _
      rw [h1, h2]; exact neg_add_cancel a.2
    have hsm := (rmDualIdeal1 e n).smul_mem (r : ℤ)
      (rmLatIdeal1_le_rmDualIdeal1 P he.1 (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' hdiff)
    simpa [zsmul_eq_mul, mul_add] using sub_mem hsm ha.2

/-- `τ`-independent odd-order bicharacter on `RMLevelIndex P e (r² n)`. -/
def rmLevelBicharacterVal (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (s t : RMLevelIndex P e (r * r * n)) : ℂ :=
  let M := Nat.card (RMLevelIndex P e (r * r * n))
  let N := r * r * n
  Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
    (Algebra.trace ℚ F (((N : F) * e) *
      (rmDualLift1 P e N s.2 * rmThetaLift P e N t.1 -
       rmThetaLift P e N s.1 * rmDualLift1 P e N t.2)) : ℂ))

omit [NumberField.IsTotallyReal F] in private lemma mul_mem_P_of_rmDual0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he0 : e ≠ 0) {N : ℕ} (hN : N ≠ 0) {a : F} (ha : a ∈ rmDualIdeal0 P e N) : ((N : F) * e) * a ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
  simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ha
  obtain ⟨u, hu, rfl⟩ := ha; rwa [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN) he0), one_mul]
omit [NumberField.IsTotallyReal F] in private lemma mul_mem_dual1_iff {e : F} (he0 : e ≠ 0) {N : ℕ} (hN : N ≠ 0) (b : F) :
    b ∈ rmDualIdeal1 e N ↔ ((N : F) * e) * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hNe : (N : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN) he0
  simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [h, mul_inv_cancel_left₀ hNe], fun h ↦ ⟨_, h, (inv_mul_cancel_left₀ hNe b).symm⟩⟩
omit [NumberField.IsTotallyReal F] in private lemma rmDualLift1_zero_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) :
    rmDualLift1 P e N 0 ∈ rmLatIdeal1 P := (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp (Quotient.out_eq _)
omit [NumberField.IsTotallyReal F] in private lemma r_mul_rmThetaLift_mem_iff {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F} {N : ℕ}
    (r : ℕ) (a : RMThetaIndex P e N) : (r : F) * rmThetaLift P e N a ∈ rmLatIdeal0 (F := F) ↔ r • a = 0 := by
  let q : rmDualIdeal0 P e N := Quotient.out a
  have hq : Submodule.Quotient.mk ((r : ℤ) • q) = r • a := by rw [Submodule.Quotient.mk_smul, natCast_zsmul]; exact congrArg (r • ·) (Quotient.out_eq a)
  rw [← hq, Submodule.Quotient.mk_eq_zero]; change _ ↔ ((r : ℤ) • (q : F)) ∈ rmLatIdeal0 (F := F)
  rw [zsmul_eq_mul, Int.cast_natCast]; exact Iff.rfl
omit [NumberField.IsTotallyReal F] in private lemma trace_dual1_lat0 {x y : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) (hy : y ∈ rmLatIdeal0 (F := F)) : ∃ k : ℤ, (Algebra.trace ℚ F (x * y) : ℂ) = k := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx y hy; exact ⟨k, by rw [Algebra.traceForm_apply] at hk; exact_mod_cast hk.symm⟩
omit [NumberField.IsTotallyReal F] in private lemma trace_P_lat1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x y : F}
    (hx : x ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (hy : y ∈ rmLatIdeal1 P) : ∃ k : ℤ, (Algebra.trace ℚ F (x * y) : ℂ) = k := by
  have hmul : x * y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := FractionalIdeal.mul_mem_mul hx (TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ hy : y ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)
    rwa [← mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h
  simpa only [mul_one] using trace_dual1_lat0 hmul ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩)
private lemma rmLevelLift_sub_periodMap_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e N) :
    rmLevelLift P e N τ s - rmPeriodMap τ ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2] ∈ rmLattice P τ := by
  classical
  have h0 : (if s.1 = 0 then 0 else rmThetaLift P e N s.1) - rmThetaLift P e N s.1 ∈ rmLatIdeal0 (F := F) := by
    split_ifs with h; · rw [zero_sub, neg_mem_iff]; exact h ▸ rmThetaLift_zero_mem_lat P e N
    · simp
  have h1 : (if s.2 = 0 then 0 else rmDualLift1 P e N s.2) - rmDualLift1 P e N s.2 ∈ rmLatIdeal1 P := by
    split_ifs with h; · rw [zero_sub, neg_mem_iff]; exact h ▸ rmDualLift1_zero_mem P e N
    · simp
  rw [rmLevelLift, ← map_sub]; exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
omit [NumberField.IsTotallyReal F] in private lemma exp_halfCard_eq {M : ℕ} {x y : ℂ} (k : ℤ) (hxy : x - y = k) :
    Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * x) = Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * y) := by
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, show -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * x -
    -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * y = ((-((M / 2 : ℕ) : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; linear_combination -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * hxy, Complex.exp_int_mul_two_pi_mul_I]
omit [NumberField.IsTotallyReal F] in private lemma exp_2piI_eq {x y : ℂ} (k : ℤ) (hxy : x - y = k) :
    Complex.exp (2 * Real.pi * Complex.I * x) = Complex.exp (2 * Real.pi * Complex.I * y) := by
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, show 2 * Real.pi * Complex.I * x - 2 * Real.pi * Complex.I * y =
    (k : ℂ) * (2 * Real.pi * Complex.I) by linear_combination (2 * Real.pi * Complex.I) * hxy, Complex.exp_int_mul_two_pi_mul_I]
private lemma odd_card_rmLevelIndex' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
  rw [card_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
private lemma riemannForm_lift_sub_trace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (s t : RMLevelIndex P e (r * r * n)) :
    ∃ k : ℤ, ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmLevelLift P e (r * r * n) τ s) (rmLevelLift P e (r * r * n) τ t) : ℂ) -
      (Algebra.trace ℚ F (((r * r * n : ℕ) : F) * e * (rmDualLift1 P e (r * r * n) s.2 *
        rmThetaLift P e (r * r * n) t.1 - rmThetaLift P e (r * r * n) s.1 * rmDualLift1 P e (r * r * n) t.2)) : ℂ) = k := by
  let N := r * r * n; have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let xs : Fin 2 → F := ![rmThetaLift P e N s.1, rmDualLift1 P e N s.2]; let xt : Fin 2 → F := ![rmThetaLift P e N t.1, rmDualLift1 P e N t.2]
  obtain ⟨k₁, hk₁⟩ := rmLevelLift_mem_rmDualLattice P he hN0 τ s _ (rmLevelLift_sub_periodMap_mem P e N τ t)
  obtain ⟨k₂, hk₂⟩ := ((mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ xt).mpr
    ⟨rmThetaLift_mem P e N t.1, (Quotient.out t.2 : rmDualIdeal1 e N).2⟩) _ (rmLevelLift_sub_periodMap_mem P e N τ s)
  have htr : (rmAutomorphyForm e N τ).riemannForm (rmPeriodMap τ xs) (rmPeriodMap τ xt) =
      (Algebra.trace ℚ F (((N : F) * e) * (rmDualLift1 P e N s.2 * rmThetaLift P e N t.1 - rmThetaLift P e N s.1 * rmDualLift1 P e N t.2)) : ℝ) := by
    rw [rmAutomorphyForm_riemannForm_periodMap, ← show (N : ℚ) • (e * (xs 1 * xt 0 - xs 0 * xt 1)) = ((N : F) * e) *
        (rmDualLift1 P e N s.2 * rmThetaLift P e N t.1 - rmThetaLift P e N s.1 * rmDualLift1 P e N t.2) by
        rw [Rat.smul_def, Rat.cast_natCast]; simp [xs, xt]; ring, map_smul, smul_eq_mul]; push_cast; rfl
  have hlin : (rmAutomorphyForm e N τ).riemannForm (rmLevelLift P e N τ s) (rmLevelLift P e N τ t) -
      (rmAutomorphyForm e N τ).riemannForm (rmPeriodMap τ xs) (rmPeriodMap τ xt) = ((k₁ - k₂ : ℤ) : ℝ) := by
    rw [show (rmAutomorphyForm e N τ).riemannForm (rmLevelLift P e N τ s) (rmLevelLift P e N τ t) - (rmAutomorphyForm e N τ).riemannForm (rmPeriodMap τ xs) (rmPeriodMap τ xt) =
        (rmAutomorphyForm e N τ).riemannForm (rmLevelLift P e N τ s) (rmLevelLift P e N τ t - rmPeriodMap τ xt) -
        (rmAutomorphyForm e N τ).riemannForm (rmPeriodMap τ xt) (rmLevelLift P e N τ s - rmPeriodMap τ xs) by
      simp only [map_sub, riemannForm_swap (rmPeriodMap τ xt) (rmLevelLift P e N τ s), riemannForm_swap (rmPeriodMap τ xt) (rmPeriodMap τ xs)]; ring, hk₁, hk₂]; push_cast; ring
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) (by linarith [htr, hlin] :
    (rmAutomorphyForm e N τ).riemannForm (rmLevelLift P e N τ s) (rmLevelLift P e N τ t) -
      (Algebra.trace ℚ F (((N : F) * e) * (rmDualLift1 P e N s.2 * rmThetaLift P e N t.1 - rmThetaLift P e N s.1 * rmDualLift1 P e N t.2)) : ℝ) = ((k₁ - k₂ : ℤ) : ℝ))
  push_cast [N] at hC ⊢; rw [← Int.cast_sub] at hC; exact ⟨k₁ - k₂, hC⟩

theorem rmLevelBicharacterVal_eq_riemannForm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (s t : RMLevelIndex P e (r * r * n)) :
    rmLevelBicharacterVal P e n r s t = Complex.exp (-2 * Real.pi * Complex.I * ((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) *
      ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmLevelLift P e (r * r * n) τ s) (rmLevelLift P e (r * r * n) τ t) : ℂ)) := by
  obtain ⟨k, hk⟩ := riemannForm_lift_sub_trace P he hn hr τ s t; exact (exp_halfCard_eq k hk).symm

theorem rmLevelBicharacterVal_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) :
    rmLevelBicharacterVal P e n r s 0 = 1 := by
  rw [rmLevelBicharacterVal_eq_riemannForm P he hn hr (fun _ ↦ ⟨Complex.I, by simp⟩) s 0, rmLevelLift_zero, map_zero]; simp

theorem rmLevelBicharacterVal_add (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s t₁ t₂ : RMLevelIndex P e (r * r * n)) :
    rmLevelBicharacterVal P e n r s (t₁ + t₂) = rmLevelBicharacterVal P e n r s t₁ * rmLevelBicharacterVal P e n r s t₂ := by
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  simp_rw [rmLevelBicharacterVal_eq_riemannForm P he hn hr τ]; rw [← Complex.exp_add, ← mul_add]
  obtain ⟨k, hk⟩ := rmLevelLift_mem_rmDualLattice P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') τ s _ (rmLevelLift_add_sub_mem' P e (r * r * n) τ t₁ t₂)
  rw [map_sub, map_add] at hk; exact exp_halfCard_eq (-k) (by have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hk; push_cast at hC ⊢; linear_combination -hC)

theorem rmLevelBicharacterVal_neg_eq_swap (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s t : RMLevelIndex P e (r * r * n)) :
    rmLevelBicharacterVal P e n r s (-t) = rmLevelBicharacterVal P e n r t s := by
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  simp_rw [rmLevelBicharacterVal_eq_riemannForm P he hn hr τ]
  obtain ⟨k, hk⟩ := rmLevelLift_mem_rmDualLattice P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') τ s _ (rmLevelLift_neg_add_mem P e (r * r * n) τ t)
  rw [map_add, riemannForm_swap (rmLevelLift P e (r * r * n) τ t) (rmLevelLift P e (r * r * n) τ s)] at hk
  exact exp_halfCard_eq k (by have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hk; push_cast at hC ⊢; linear_combination hC)

theorem rmLevelThetaCoord_eq_zero_of_mem_rmLagrangian (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {s : RMLevelIndex P e (r * r * n)} (hs : s ∈ rmLagrangian P he hn r) :
    rmLevelThetaCoord P e n r τ s = rmLevelThetaCoord P e n r τ 0 := by
  classical
  let N := r * r * n; let M := Nat.card (RMLevelIndex P e N); have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let a : F := if s.1 = 0 then 0 else rmThetaLift P e N s.1; let b : F := if s.2 = 0 then 0 else rmDualLift1 P e N s.2
  let u : RMComplexSpace F := rmLevelLift P e N τ s
  have ha_lat : (r : F) * a ∈ rmLatIdeal0 (F := F) := by dsimp [a]; split_ifs; exacts [by simp, (r_mul_rmThetaLift_mem_iff r s.1).mpr hs.1]
  have hb_dual1 : (r : F) * b ∈ rmDualIdeal1 e n := by dsimp [b]; split_ifs; exacts [by simp, hs.2]
  let l₁ := rmPeriodMap τ ![(r : F) * a, 0]; let d₂ := rmPeriodMap τ ![0, (r : F) * b]
  have hru : (r : ℂ) • u = d₂ + l₁ := by
    change (r : ℂ) • rmPeriodMap τ ![a, b] = _; rw [Nat.cast_smul_eq_nsmul ℂ r, ← map_nsmul, ← map_add]; congr 1; ext i; fin_cases i <;> simp [nsmul_eq_mul]
  have hl₁ : l₁ ∈ rmLattice P τ := ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨ha_lat, FractionalIdeal.zero_mem _⟩, rfl⟩
  have hmult_l₁ : rmMultiplier e n τ l₁ = 1 := by simp [rmMultiplier, l₁, (rmCoord_rmPeriodMap τ ![(r : F) * a, 0] _).2]
  have hwp : rmWeilPair e n (rmThetaLift P e n 0) ((r : F) * b) = 1 := by
    rw [rmWeilPair_eq_of_sub_mem_left (sub_zero (rmThetaLift P e n 0) ▸ rmThetaLift_zero_mem_lat P e n) hb_dual1 he0 hn.pos.ne']; simp [rmWeilPair]
  have hdual_ab : (((N : F) * e) * (a * b)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((N : F) * e) * (a * b) = (((n : F) * e) * ((r : F) * b)) * ((r : F) * a) by simp only [N, Nat.cast_mul]; ring]
    simpa only [mul_one] using FractionalIdeal.mul_mem_mul ((mul_mem_dual1_iff he0 hn.pos.ne' _).mp hb_dual1) ha_lat
  obtain ⟨k, hk⟩ := trace_dual1_lat0 hdual_ab ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩)
  have hk' : (N : ℂ) * (Algebra.trace ℚ F (e * (a * b)) : ℂ) = k := by
    rw [← hk, ← show (N : ℚ) • (e * (a * b)) = (((N : F) * e) * (a * b)) * 1 by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]; push_cast; rfl
  have hE : ((rmAutomorphyForm e n τ).riemannForm d₂ l₁ : ℂ) = k := by
    rw [rmAutomorphyForm_riemannForm_periodMap]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    rw [show e * ((r : F) * b * ((r : F) * a)) = (r * r : ℚ) • (e * (a * b)) by rw [Rat.smul_def, Rat.cast_mul, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
    push_cast; rw [← hk']; push_cast [N]; ring
  have hmult_u : rmMultiplier e N τ u = Complex.exp (Real.pi * Complex.I * (k : ℂ)) := by
    rw [rmMultiplier, show ∑ w : InfinitePlace F, (((N : ℝ) * realEmb w e * rmCoordX τ w u * rmCoordY τ w u : ℝ) : ℂ) = k from by
      rw [← hk', ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      change _ = (N : ℂ) * _; rw [show u = rmPeriodMap τ ![a, b] from rfl, (rmCoord_rmPeriodMap τ ![a, b] w).1, (rmCoord_rmPeriodMap τ ![a, b] w).2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
  obtain ⟨j, hj⟩ := odd_card_rmLevelIndex' P he hn hr
  have hcoeff : (rmRescaledMult P e n r τ u)⁻¹ * Complex.exp (-(Real.pi * Complex.I * ((rmAutomorphyForm e n τ).riemannForm d₂ l₁ : ℂ))) = 1 := by
    rw [rmRescaledMult, hmult_u, ← Complex.exp_natCast_mul, ← Complex.exp_neg, hE, ← Complex.exp_add]
    have hM1 : (M : ℂ) + 1 = 2 * ((j + 1 : ℕ) : ℂ) := by change Nat.card (RMLevelIndex P e N) = 2 * j + 1 at hj; exact_mod_cast (by omega : M + 1 = 2 * (j + 1))
    rw [show -(↑M * (Real.pi * Complex.I * (k : ℂ))) + -(Real.pi * Complex.I * (k : ℂ)) = ((-((j + 1 : ℕ) : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; linear_combination -(Real.pi * Complex.I * (k : ℂ)) * hM1, Complex.exp_int_mul_two_pi_mul_I]
  ext z
  have hB_smul (x y : RMComplexSpace F) : rmAutomorphyForm e N τ x y = rmAutomorphyForm e n τ ((r : ℂ) • x) ((r : ℂ) • y) := by
    simp only [rmAutomorphyForm_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_natCast]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast [N]; ring
  have hsh := (rmIsAppellHumbert P he.1 n τ).thetaShift_add_eq_smul_of_mem (rmThetaCoord_mem_rmThetaSpace P he.1 he.2.1 hn.pos.ne' τ 0) d₂ hl₁
  rw [rmThetaCoord_thetaShift_dual1 P he.2.1 hn.pos.ne' τ 0 hb_dual1, hmult_l₁, mul_one, hwp, one_smul] at hsh
  have hshz := congrFun hsh ((r : ℂ) • z); simp only [Pi.smul_apply, smul_eq_mul] at hshz
  rw [rmLevelThetaCoord, Pi.smul_apply, smul_eq_mul, show (rmAutomorphyForm e N τ).thetaShift u (rmLagTheta0 P e n r τ) z =
      ((rmAutomorphyForm e n τ).thetaShift (d₂ + l₁) (rmThetaCoord P e n τ 0)) ((r : ℂ) • z) by
      simp only [thetaShift_apply_apply, rmLagTheta0, hB_smul, ← hru, smul_add], hshz, ← mul_assoc, hcoeff, one_mul, rmLevelThetaCoord_zero, rmLagTheta0]

private lemma rmMultiplier_add_lattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {N : ℕ} (hN : N ≠ 0) (τ : HilbertHalfSpace F) {x : Fin 2 → F}
    (hx0 : x 0 ∈ rmDualIdeal0 P e N) (hx1 : x 1 ∈ rmDualIdeal1 e N) {l : RMComplexSpace F} (hl : l ∈ rmLattice P τ) :
    rmMultiplier e N τ (rmPeriodMap τ x + l) = rmMultiplier e N τ (rmPeriodMap τ x) * rmMultiplier e N τ l *
      Complex.exp (Real.pi * Complex.I * ((rmAutomorphyForm e N τ).riemannForm (rmPeriodMap τ x) l : ℂ)) := by
  rcases hl with ⟨y, hy, rfl⟩; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1; have hy' := TauCeti.HilbertModular.mem_polarizationLattice.mp hy
  obtain ⟨m₀, hm₀⟩ := trace_P_lat1 P (mul_mem_P_of_rmDual0 P he0 hN hx0) (TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ hy'.2)
  obtain ⟨m₁, hm₁⟩ := trace_dual1_lat0 ((mul_mem_dual1_iff he0 hN _).mp hx1) hy'.1
  have htr0 : (N : ℝ) * Algebra.trace ℚ F (e * (x 0 * y 1)) = m₀ := by exact_mod_cast (by rw [← hm₀, ← show (N : ℚ) • (e * (x 0 * y 1)) = (((N : F) * e) * x 0) * y 1 by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]; push_cast; rfl : (N : ℂ) * (Algebra.trace ℚ F (e * (x 0 * y 1)) : ℂ) = m₀)
  have htr1 : (N : ℝ) * Algebra.trace ℚ F (e * (x 1 * y 0)) = m₁ := by exact_mod_cast (by rw [← hm₁, ← show (N : ℚ) • (e * (x 1 * y 0)) = (((N : F) * e) * x 1) * y 0 by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]; push_cast; rfl : (N : ℂ) * (Algebra.trace ℚ F (e * (x 1 * y 0)) : ℂ) = m₁)
  rw [← map_add, rmAutomorphyForm_riemannForm_periodMap]; simp only [rmMultiplier, ← Complex.exp_add]; rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
  have hsum : (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ (x + y)) * rmCoordY τ w (rmPeriodMap τ (x + y))) -
      (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ x) * rmCoordY τ w (rmPeriodMap τ x)) -
      (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ y) * rmCoordY τ w (rmPeriodMap τ y)) -
      (N : ℝ) * Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) = 2 * m₀ := by
    have hsum01 : (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * (realEmb w (x 0) * realEmb w (y 1) + realEmb w (y 0) * realEmb w (x 1))) = m₀ + m₁ := by
      rw [← htr0, ← htr1, ← sum_realEmb_eq_trace, ← sum_realEmb_eq_trace, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul]; ring
    simp_rw [(rmCoord_rmPeriodMap τ (x + y) _).1, (rmCoord_rmPeriodMap τ (x + y) _).2, (rmCoord_rmPeriodMap τ x _).1,
      (rmCoord_rmPeriodMap τ x _).2, (rmCoord_rmPeriodMap τ y _).1, (rmCoord_rmPeriodMap τ y _).2, Pi.add_apply, map_add]
    rw [show (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * (realEmb w (x 0) + realEmb w (y 0)) * (realEmb w (x 1) + realEmb w (y 1))) -
        (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * realEmb w (x 0) * realEmb w (x 1)) -
        (∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * realEmb w (y 0) * realEmb w (y 1)) =
        ∑ w : InfinitePlace F, (N : ℝ) * realEmb w e * (realEmb w (x 0) * realEmb w (y 1) + realEmb w (y 0) * realEmb w (x 1)) by
      simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by ring,
      hsum01, show (N : ℝ) * Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) = m₁ - m₀ by rw [mul_sub, map_sub, Rat.cast_sub, mul_sub, htr1, htr0]]; ring
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsum
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ratCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] at hsumC ⊢
  rw [show Real.pi * Complex.I * ∑ w : InfinitePlace F, ((N : ℂ) * (realEmb w e : ℂ) * (rmCoordX τ w (rmPeriodMap τ (x + y)) : ℂ) * (rmCoordY τ w (rmPeriodMap τ (x + y)) : ℂ)) -
      (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((N : ℂ) * (realEmb w e : ℂ) * (rmCoordX τ w (rmPeriodMap τ x) : ℂ) * (rmCoordY τ w (rmPeriodMap τ x) : ℂ)) +
       Real.pi * Complex.I * ∑ w : InfinitePlace F, ((N : ℂ) * (realEmb w e : ℂ) * (rmCoordX τ w (rmPeriodMap τ y) : ℂ) * (rmCoordY τ w (rmPeriodMap τ y) : ℂ)) +
       Real.pi * Complex.I * ((N : ℂ) * (Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) : ℂ))) = (m₀ : ℂ) * (2 * Real.pi * Complex.I) by
      linear_combination Real.pi * Complex.I * hsumC, Complex.exp_int_mul_two_pi_mul_I]

theorem rmLevelThetaCoord_neg_arg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (z : RMComplexSpace F) :
    rmLevelThetaCoord P e n r τ s (-z) = rmLevelThetaCoord P e n r τ (-s) z := by
  classical
  let N := r * r * n; let M := Nat.card (RMLevelIndex P e N); have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let B := rmAutomorphyForm e N τ; let u := rmLevelLift P e N τ s; let v := rmLevelLift P e N τ (-s); let l := -u - v
  have hl : l ∈ rmLattice P τ := (show l = -(v + u) by dsimp [l]; abel) ▸ neg_mem (rmLevelLift_neg_add_mem P e N τ s)
  have hneg_mult : rmRescaledMult P e n r τ (-u) = rmRescaledMult P e n r τ u := by
    simp only [rmRescaledMult, rmMultiplier, rmCoordX, rmCoordY, Pi.neg_apply, Complex.neg_im, Complex.neg_re]; congr 3; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hleft : rmLevelThetaCoord P e n r τ s (-z) = (rmRescaledMult P e n r τ (-u))⁻¹ * B.thetaShift (-u) (rmLagTheta0 P e n r τ) z := by
    rw [rmLevelThetaCoord, Pi.smul_apply, smul_eq_mul, hneg_mult, thetaShift_apply_apply, thetaShift_apply_apply,
      show B u (-z) = -B u z from map_neg _ z, show B (-u) = -B u from map_neg B u, neg_apply, neg_apply, map_neg, neg_neg, show -z + u = -(z + -u) by abel, rmLagTheta0_neg P he hn.pos.ne' r τ (z + -u)]
  let xv : Fin 2 → F := ![if (-s).1 = 0 then 0 else rmThetaLift P e N (-s).1, if (-s).2 = 0 then 0 else rmDualLift1 P e N (-s).2]
  have hv_add : rmRescaledMult P e n r τ (v + l) = rmRescaledMult P e n r τ v * (Complex.exp (-(Real.pi * Complex.I * (B.riemannForm v l : ℂ))) * rmMultiplier e N τ l) := by
    have hm_add := rmMultiplier_add_lattice P he hN0 τ (x := xv) (by dsimp [xv]; split_ifs; exacts [zero_mem _, rmThetaLift_mem P e N (-s).1])
      (by dsimp [xv]; split_ifs; exacts [zero_mem _, (Quotient.out (-s).2 : rmDualIdeal1 e N).2]) hl
    rw [show rmPeriodMap τ xv = v from rfl] at hm_add; rw [rmRescaledMult, rmRescaledMult, hm_add, mul_pow, mul_pow]
    obtain ⟨j, hj⟩ := odd_card_rmLevelIndex' P he hn hr; change M = 2 * j + 1 at hj
    have hml : rmMultiplier e N τ l ^ M = rmMultiplier e N τ l := by rw [hj, pow_add, pow_mul, pow_one, rmMultiplier_sq_eq_one P he.1 N τ l hl, one_pow, one_mul]
    obtain ⟨k, hk⟩ := rmLevelLift_mem_rmDualLattice P he hN0 τ (-s) l hl
    have hexp : Complex.exp (Real.pi * Complex.I * (B.riemannForm v l : ℂ)) ^ M = Complex.exp (-(Real.pi * Complex.I * (B.riemannForm v l : ℂ))) := by
      rw [← Complex.exp_natCast_mul, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
      have hM1 : (M : ℂ) + 1 = 2 * ((j + 1 : ℕ) : ℂ) := by exact_mod_cast (by omega : M + 1 = 2 * (j + 1))
      rw [show (M : ℂ) * (Real.pi * Complex.I * (B.riemannForm v l : ℂ)) - -(Real.pi * Complex.I * (B.riemannForm v l : ℂ)) = (((j + 1 : ℕ) : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) by
        dsimp only [B, v] at hk ⊢; rw [hk]; simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_intCast]; linear_combination (Real.pi * Complex.I * (k : ℂ)) * hM1, Complex.exp_int_mul_two_pi_mul_I]
    rw [hml, hexp]; ring
  have hshz := congrFun ((rmIsAppellHumbert P he.1 N τ).thetaShift_add_eq_smul_of_mem (rmLagTheta0_mem_rmThetaSpace P he hn hr τ) v hl) z
  simp only [Pi.smul_apply, smul_eq_mul] at hshz
  rw [hleft, show -u = v + l by dsimp [l]; abel, hv_add, hshz, mul_inv, ← mul_assoc, mul_assoc _ _ (Complex.exp _ * _),
    inv_mul_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) ((rmIsAppellHumbert P he.1 N τ).ne_zero hl)), mul_one]; rfl

private lemma rmLevelBicharacterVal_sq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s l : RMLevelIndex P e (r * r * n)) :
    rmLevelBicharacterVal P e n r s l ^ 2 = Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (((r * r * n : ℕ) : F) * e *
      (rmDualLift1 P e (r * r * n) s.2 * rmThetaLift P e (r * r * n) l.1 - rmThetaLift P e (r * r * n) s.1 * rmDualLift1 P e (r * r * n) l.2)) : ℂ)) := by
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩; let M := Nat.card (RMLevelIndex P e (r * r * n))
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  rw [rmLevelBicharacterVal_eq_riemannForm P he hn hr τ, ← Complex.exp_natCast_mul]
  obtain ⟨j, hj⟩ := odd_card_rmLevelIndex' P he hn hr; change M = 2 * j + 1 at hj
  have hM2C : (2 : ℂ) * ((M / 2 : ℕ) : ℂ) + 1 = (M : ℂ) := by exact_mod_cast (by omega : 2 * (M / 2) + 1 = M)
  obtain ⟨k₁, hk₁⟩ := rmLevelLift_mem_rmDualLattice P he hN0 τ s _ (card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ (rmLevelLift_mem_rmDualLattice P he hN0 τ l))
  rw [map_nsmul, nsmul_eq_mul] at hk₁
  have hk₁C : (M : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmLevelLift P e (r * r * n) τ s) (rmLevelLift P e (r * r * n) τ l) : ℂ) = (k₁ : ℂ) := by exact_mod_cast hk₁
  obtain ⟨k₂, hk₂⟩ := riemannForm_lift_sub_trace P he hn hr τ s l
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, show ((2 : ℕ) : ℂ) * (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
      ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmLevelLift P e (r * r * n) τ s) (rmLevelLift P e (r * r * n) τ l) : ℂ)) -
      2 * Real.pi * Complex.I * (Algebra.trace ℚ F (((r * r * n : ℕ) : F) * e * (rmDualLift1 P e (r * r * n) s.2 *
        rmThetaLift P e (r * r * n) l.1 - rmThetaLift P e (r * r * n) s.1 * rmDualLift1 P e (r * r * n) l.2)) : ℂ) = ((-k₁ + k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [Nat.cast_ofNat, Int.cast_add, Int.cast_neg]; linear_combination -(2 * Real.pi * Complex.I) *
        (((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmLevelLift P e (r * r * n) τ s) (rmLevelLift P e (r * r * n) τ l) : ℂ) * hM2C + hk₁C - hk₂), Complex.exp_int_mul_two_pi_mul_I]

theorem sum_rmLevelBicharacterVal_sq_eq_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) [Fintype (rmLagrangian P he hn r)]
    {s : RMLevelIndex P e (r * r * n)} (hs : s ∉ rmLagrangian P he hn r) :
    ∑ l : rmLagrangian P he hn r, rmLevelBicharacterVal P e n r s l ^ 2 = 0 := by
  let N := r * r * n; have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hr0 := hr.pos.ne'; have hn0 := hn.pos.ne'; have hrn0 := mul_ne_zero hr0 hn0; have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hex : ∃ l₀ : rmLagrangian P he hn r, rmLevelBicharacterVal P e n r s l₀.1 ^ 2 ≠ 1 := by
    rcases not_and_or.mp (hs : ¬ (r • s.1 = 0 ∧ (r : F) * rmDualLift1 P e N s.2 ∈ rmDualIdeal1 e n)) with h1 | h2
    · let s₁ := rmThetaLift P e N s.1
      have hs₁_mem : (r : F) * s₁ ∈ rmDualIdeal0 P e (r * n) := by
        simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
        exact ⟨((N : F) * e) * s₁, mul_mem_P_of_rmDual0 P he0 hN0 (rmThetaLift_mem P e N s.1), by push_cast [N]; field_simp [mul_ne_zero (Nat.cast_ne_zero.mpr hrn0) he0, hr0]⟩
      obtain ⟨y, hy, hwy⟩ : ∃ y ∈ rmDualIdeal1 e (r * n), rmWeilPair e (r * n) ((r : F) * s₁) y ≠ 1 := by
        by_contra hcon; push Not at hcon; exact h1 ((r_mul_rmThetaLift_mem_iff r s.1).mp ((rmWeilPair_eq_one_forall_iff P he0 hrn0 hs₁_mem).mp hcon))
      let b : RMDualIndex1 P e N := Submodule.Quotient.mk ⟨y, (rmDualIdeal_le_of_dvd P e ⟨r, by ring⟩ hN0).2 hy⟩
      have hby : rmDualLift1 P e N b - y ∈ rmLatIdeal1 P := (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp (Quotient.out_eq b)
      have hrb : (r : F) * rmDualLift1 P e N b ∈ rmDualIdeal1 e n := by
        have hy_n : (r : F) * y ∈ rmDualIdeal1 e n := (mul_mem_dual1_iff he0 hn0 _).mpr <| by
          rw [show ((n : F) * e) * ((r : F) * y) = (((r * n : ℕ) : F) * e) * y by push_cast; ring]; exact (mul_mem_dual1_iff he0 hrn0 y).mp hy
        simpa [zsmul_eq_mul, mul_sub] using add_mem ((rmDualIdeal1 e n).smul_mem (r : ℤ) (rmLatIdeal1_le_rmDualIdeal1 P he.1 he0 hn0 hby)) hy_n
      refine ⟨⟨(0, b), smul_zero r, hrb⟩, ?_⟩; rw [rmLevelBicharacterVal_sq P he hn hr]
      obtain ⟨k₁, hk₁⟩ := trace_dual1_lat0 ((mul_mem_dual1_iff he0 hN0 _).mp (Quotient.out s.2 : rmDualIdeal1 e N).2) (rmThetaLift_zero_mem_lat P e N)
      obtain ⟨k₂, hk₂⟩ := trace_P_lat1 P (mul_mem_P_of_rmDual0 P he0 hN0 (rmThetaLift_mem P e N s.1)) hby
      have hsub : (Algebra.trace ℚ F (((N : F) * e) * (rmDualLift1 P e N s.2 * rmThetaLift P e N 0 - s₁ * rmDualLift1 P e N b)) : ℂ) -
          (-(((r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * ((r : F) * s₁) * y) : ℂ))) = ((k₁ - k₂ : ℤ) : ℂ) := by
        have htr : ((r * n : ℕ) : ℚ) • (e * ((r : F) * s₁) * y) = ((N : F) * e) * (s₁ * y) := by rw [Rat.smul_def, Rat.cast_natCast]; push_cast [N]; ring
        rw [show ((r * n : ℕ) : ℂ) * (Algebra.trace ℚ F (e * ((r : F) * s₁) * y) : ℂ) = (Algebra.trace ℚ F (((N : F) * e) * (s₁ * y)) : ℂ) by
          rw [← htr, map_smul, smul_eq_mul]; push_cast; rfl, sub_neg_eq_add]
        simp_rw [← Complex.ofReal_ratCast]; rw [← Complex.ofReal_add, ← Rat.cast_add, ← map_add,
          show ((N : F) * e) * (rmDualLift1 P e N s.2 * rmThetaLift P e N 0 - s₁ * rmDualLift1 P e N b) + ((N : F) * e) * (s₁ * y) =
            ((N : F) * e) * (rmDualLift1 P e N s.2 * rmThetaLift P e N 0) - ((N : F) * e) * (s₁ * (rmDualLift1 P e N b - y)) by ring,
          map_sub, Rat.cast_sub, Complex.ofReal_sub, Complex.ofReal_ratCast, Complex.ofReal_ratCast,
          show (Algebra.trace ℚ F (((N : F) * e) * (rmDualLift1 P e N s.2 * rmThetaLift P e N 0)) : ℂ) = k₁ from by simpa only [mul_assoc, rmDualLift1] using hk₁,
          show (Algebra.trace ℚ F (((N : F) * e) * (s₁ * (rmDualLift1 P e N b - y))) : ℂ) = k₂ from by simpa only [mul_assoc, s₁] using hk₂, Int.cast_sub]
      rw [exp_2piI_eq (k₁ - k₂) hsub, mul_neg, Complex.exp_neg, ← mul_assoc, ← rmWeilPair]; exact inv_ne_one.mpr hwy
    · let s₂ := rmDualLift1 P e N s.2
      have hnot : ((n : F) * e) * ((r : F) * s₂) ∉ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := fun hmem ↦ h2 ((mul_mem_dual1_iff he0 hn0 _).mpr hmem)
      rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero] at hnot; push Not at hnot; obtain ⟨u, hu, hu_not⟩ := hnot; let x : F := (r : F)⁻¹ * u
      have hxN : x ∈ rmDualIdeal0 P e N := by
        obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu
        have hP : ((N : F) * e) * x ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [show ((N : F) * e) * x = (((r * n : ℕ) : 𝓞 F) * u₀) • e by rw [Algebra.smul_def, map_mul, map_natCast, hu₀]; push_cast [N, x]; field_simp [hr0]]
          exact ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ he.1
        simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
        exact ⟨((N : F) * e) * x, hP, (inv_mul_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0) x).symm⟩
      let a : RMThetaIndex P e N := Submodule.Quotient.mk ⟨x, hxN⟩
      have hax : rmThetaLift P e N a - x ∈ rmLatIdeal0 (F := F) := (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N))).mp (Quotient.out_eq a)
      have hra : r • a = 0 := (r_mul_rmThetaLift_mem_iff r a).mp <| by
        have hrx : (r : F) * x ∈ rmLatIdeal0 (F := F) := by rw [show (r : F) * x = u by simp [x, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hr0 : (r : F) ≠ 0)]]; exact hu
        simpa [zsmul_eq_mul, mul_sub] using add_mem ((rmLatIdeal0 (F := F)).smul_mem (r : ℤ) hax) hrx
      have hr0_dual : (r : F) * rmDualLift1 P e N 0 ∈ rmDualIdeal1 e n := by
        simpa [zsmul_eq_mul] using (rmDualIdeal1 e n).smul_mem (r : ℤ) (rmLatIdeal1_le_rmDualIdeal1 P he.1 he0 hn0 (rmDualLift1_zero_mem P e N))
      refine ⟨⟨(a, 0), hra, hr0_dual⟩, ?_⟩; rw [rmLevelBicharacterVal_sq P he hn hr]
      obtain ⟨k₁, hk₁⟩ := trace_P_lat1 P (mul_mem_P_of_rmDual0 P he0 hN0 (rmThetaLift_mem P e N s.1)) (rmDualLift1_zero_mem P e N)
      obtain ⟨k₂, hk₂⟩ := trace_dual1_lat0 ((mul_mem_dual1_iff he0 hN0 _).mp (Quotient.out s.2 : rmDualIdeal1 e N).2) hax
      have hsub : (Algebra.trace ℚ F (((N : F) * e) * (s₂ * rmThetaLift P e N a - rmThetaLift P e N s.1 * rmDualLift1 P e N 0)) : ℂ) -
          (Algebra.traceForm ℚ F (((n : F) * e) * ((r : F) * s₂)) u : ℂ) = ((k₂ - k₁ : ℤ) : ℂ) := by
        rw [show (Algebra.traceForm ℚ F (((n : F) * e) * ((r : F) * s₂)) u : ℂ) = (Algebra.trace ℚ F (((N : F) * e) * (s₂ * x)) : ℂ) by
          rw [Algebra.traceForm_apply]; congr 2; push_cast [N, x]; field_simp [hr0]]
        simp_rw [← Complex.ofReal_ratCast]; rw [← Complex.ofReal_sub, ← Rat.cast_sub, ← map_sub,
          show ((N : F) * e) * (s₂ * rmThetaLift P e N a - rmThetaLift P e N s.1 * rmDualLift1 P e N 0) - ((N : F) * e) * (s₂ * x) =
            ((N : F) * e) * (s₂ * (rmThetaLift P e N a - x)) - ((N : F) * e) * (rmThetaLift P e N s.1 * rmDualLift1 P e N 0) by ring,
          map_sub, Rat.cast_sub, Complex.ofReal_sub, Complex.ofReal_ratCast, Complex.ofReal_ratCast,
          show (Algebra.trace ℚ F (((N : F) * e) * (s₂ * (rmThetaLift P e N a - x))) : ℂ) = k₂ from by simpa only [mul_assoc, s₂, rmDualLift1] using hk₂,
          show (Algebra.trace ℚ F (((N : F) * e) * (rmThetaLift P e N s.1 * rmDualLift1 P e N 0)) : ℂ) = k₁ from by simpa only [mul_assoc] using hk₁, Int.cast_sub]
      rw [exp_2piI_eq (k₂ - k₁) hsub]; intro h1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1; rw [mul_comm (k : ℂ)] at hk
      exact hu_not ⟨k, Rat.cast_injective (α := ℂ) (by simpa using (mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) hk).symm)⟩
  obtain ⟨l₀, hl₀⟩ := hex
  have hshift : (∑ l : rmLagrangian P he hn r, rmLevelBicharacterVal P e n r s l.1 ^ 2) =
      (∑ l : rmLagrangian P he hn r, rmLevelBicharacterVal P e n r s l.1 ^ 2) * rmLevelBicharacterVal P e n r s l₀.1 ^ 2 := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight l₀) (fun l : rmLagrangian P he hn r ↦ rmLevelBicharacterVal P e n r s l.1 ^ 2)]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by change rmLevelBicharacterVal P e n r s (l.1 + l₀.1) ^ 2 = _; rw [rmLevelBicharacterVal_add P he hn hr, mul_pow]
  exact (mul_eq_zero.mp (by linear_combination hshift : (∑ l : rmLagrangian P he hn r, rmLevelBicharacterVal P e n r s l.1 ^ 2) *
    (1 - rmLevelBicharacterVal P e n r s l₀.1 ^ 2) = 0)).resolve_right (sub_ne_zero.mpr hl₀.symm)

end Lib.HilbertModularForms.Geometry.Engine
