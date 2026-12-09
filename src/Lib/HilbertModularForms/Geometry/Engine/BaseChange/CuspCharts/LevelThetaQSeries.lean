module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.TypeStar

/-!
# Formal `q`-Series of Level-`r^i · r² n` Torsion Theta Coordinates (`M2b`)

Generalizes `RMTateLevelQSeries` from `ω = 0` to arbitrary `ω : RMLevelIndex P e (r ^ i * (r * r * n))`:
1. `rmLevelTorsionQLattice`: ambient fractional ideal containing `rmAugQLattice` and all torsion
   quadratic exponents `((n : F) / 2) * e * (x + r * (v₀(ω) + u₀(s)))²`.
2. `rmLevelTorsionQSeries`: formal `q`-series over ANY `R` with a unit `ζ₁ : Rˣ` (`ζ₁ ^ M₁ = 1`,
   `M₁ = |RMLevelIndex P e (r^i r² n)|`).
3. `isConvergentQSeries_rmLevelTorsionQSeries`: absolute convergence on `ℍ^F` to the `s`-independent
   nonvanishing rescale `rmLevelTorsionThetaCoord` of `rmLevelThetaCoord ... s (rmLevelLift ... ω)`.
4. `sqCongUnitSubgroup` and `rmLevelTorsionQSeries_mem_formalRingQ0`: exact invariance under
   `U_i := sqCongUnitSubgroup (4 * r * r ^ i * M₁) ≤ rmAugCuspUnitSubgroup P e n r`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section TorsionQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Congruence subgroup of squared integer units `{v² | v ≡ 1 (mod C)}`. -/
def sqCongUnitSubgroup (C : ℕ) : Subgroup (𝓞 F)ˣ :=
  let I : Ideal (𝓞 F) := Ideal.span {(C : 𝓞 F)}
  Subgroup.map (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ)
    ({ carrier := {v : (𝓞 F)ˣ | (v : 𝓞 F) - 1 ∈ I}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb ↦ by
         show (a : 𝓞 F) * b - 1 ∈ I
         rw [show (a : 𝓞 F) * b - 1 = a * ((b : 𝓞 F) - 1) + ((a : 𝓞 F) - 1) by ring]
         exact I.add_mem (I.mul_mem_left _ hb) ha
       inv_mem' := fun {a} ha ↦ by
         show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ I
         rw [show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -(((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((a : 𝓞 F) - 1)) by
           rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring]
         exact I.neg_mem (I.mul_mem_left _ ha) } : Subgroup (𝓞 F)ˣ)

omit [NumberField.IsTotallyReal F] in
theorem sqCongUnitSubgroup_le_totPos (C : ℕ) :
    sqCongUnitSubgroup (F := F) C ≤ NumberField.totallyPositiveIntegerUnits (K := F) := by
  rintro u ⟨v, _, rfl⟩
  rw [NumberField.mem_totallyPositiveIntegerUnits, powMonoidHom_apply, Units.val_pow_eq_pow_val,
    map_pow]
  exact NumberField.isTotallyPositive_sq
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero v))

omit [NumberField F] [NumberField.IsTotallyReal F] in
theorem sqCongUnitSubgroup_anti {C₁ C₂ : ℕ} (h : C₁ ∣ C₂) :
    sqCongUnitSubgroup (F := F) C₂ ≤ sqCongUnitSubgroup (F := F) C₁ := by
  rintro u ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  obtain ⟨k, rfl⟩ := h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
  exact Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 F) * w, by rw [hw]; push_cast; ring⟩

/-- Ambient fractional ideal containing `rmAugQLattice` and all level-`r^i r² n` torsion
`q`-exponents. -/
def rmLevelTorsionQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    ((rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (FractionalIdeal.spanSingleton (𝓞 F)⁰
        ((2 * (r ^ i * (r ^ i * (r * r * n)) : ℕ) : F) * e))⁻¹ *
        ((P : FractionalIdeal (𝓞 F)⁰ F) ^ 2))
    (fun h ↦ (rmAugQLattice P he hn hr).ne_zero (le_bot_iff.mp (le_sup_left.trans h.le)))

theorem rmAugQLattice_le_rmLevelTorsionQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) ≤
      rmLevelTorsionQLattice P he hn hr i :=
  le_sup_left

/-- Quadratic `q`-exponent `((n : F) / 2) * e * (x + r * (u₀(ω) + u₀(s)))²`. -/
def rmLevelTorsionQuadExp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    (x : 𝓞 F) : F :=
  ((n : F) / 2) * e *
    ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ^ 2

omit [NumberField.IsTotallyReal F] in
theorem rmLevelU0_mem_dualIdeal0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (s : RMLevelIndex P e N) : rmLevelU0 P e N s ∈ rmDualIdeal0 P e N := by
  by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]

omit [NumberField.IsTotallyReal F] in
theorem rmLevelU1_mem_dualIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (s : RMLevelIndex P e N) : rmLevelU1 P e N s ∈ rmDualIdeal1 e N := by
  by_cases h : s.2 = 0 <;> simp [rmLevelU1, h]; exact (Quotient.out s.2 : rmDualIdeal1 e N).2

theorem rmLevelTorsionQuadExp_mem_posSupport (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    (x : 𝓞 F) :
    rmLevelTorsionQuadExp P e n r i ω s x ∈
        (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) ∧
      (rmLevelTorsionQuadExp P e n r i ω s x = 0 ∨
        NumberField.IsTotallyPositive (rmLevelTorsionQuadExp P e n r i ω s x)) := by
  let N := r * r * n; let N₁ := r ^ i * N
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hri0 : r ^ i ≠ 0 := pow_ne_zero i hr.pos.ne'
  have hN₁0 : N₁ ≠ 0 := mul_ne_zero hri0 hN0
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hv0 : ((N₁ : F) * e) * rmLevelU0 P e N₁ ω ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU0_mem_dualIdeal0 P e N₁ ω
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hy⟩ := h
    rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN₁0) he0), one_mul]
  have hu0 : ((N : F) * e) * rmLevelU0 P e N s ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU0_mem_dualIdeal0 P e N s
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hy⟩ := h
    rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0), one_mul]
  have hxP : ((r ^ i * r * n : ℕ) : F) * e *
      ((x : F) + (r : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s)) ∈
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((r ^ i * r * n : ℕ) : F) * e *
        ((x : F) + (r : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s)) =
        (((r ^ i * r * n : ℕ) : 𝓞 F) * x : 𝓞 F) • e +
        ((N₁ : F) * e) * rmLevelU0 P e N₁ ω +
        ((r ^ i : ℕ) : 𝓞 F) • (((N : F) * e) * rmLevelU0 P e N s) by
      simp only [N, N₁, Algebra.smul_def, map_mul, map_natCast]; push_cast; ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he.1) hv0)
      (Submodule.smul_mem _ _ hu0)
  have hinv : ((2 * (r ^ i * N₁ : ℕ) : F) * e)⁻¹ ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * N₁ : ℕ) : F) * e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem : rmLevelTorsionQuadExp P e n r i ω s x ∈
      (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) := by
    refine (le_sup_right : _ ≤ (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F)) ?_
    have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
    have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
    have hriF : (r : F) ^ i ≠ 0 := pow_ne_zero i hr0
    rw [show rmLevelTorsionQuadExp P e n r i ω s x =
        ((2 * (r ^ i * N₁ : ℕ) : F) * e)⁻¹ *
          (((r ^ i * r * n : ℕ) : F) * e *
            ((x : F) + (r : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s))) ^ 2 by
      dsimp only [rmLevelTorsionQuadExp, N, N₁]; push_cast; field_simp [hn0, hr0, hriF, he0]]
    exact FractionalIdeal.mul_mem_mul hinv (by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hxP hxP)
  refine ⟨hmem, ?_⟩
  by_cases h0 : (x : F) + (r : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s) = 0
  · exact Or.inl (by simp [rmLevelTorsionQuadExp, N, N₁, h0])
  · have hn2 : NumberField.IsTotallyPositive ((n : F) / 2) := by
      rw [show (n : F) / 2 = (((n : ℚ) / 2 : ℚ) : F) by push_cast; rfl]
      exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr hn.pos))
    exact Or.inr ((hn2.mul he.2.1).mul (NumberField.isTotallyPositive_sq h0))

theorem finite_rmLevelTorsionQuadExp_fiber (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {n r : ℕ} (hn : n ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) (ν : F) :
    {x : 𝓞 F | rmLevelTorsionQuadExp P e n r i ω s x = ν}.Finite := by
  by_cases hne : ({x : 𝓞 F | rmLevelTorsionQuadExp P e n r i ω s x = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hc : ((n : F) / 2) * e ≠ 0 :=
      mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero) (ne_zero_of_isTotallyPositive he)
    let a := (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)
    have hsub : {x : 𝓞 F | rmLevelTorsionQuadExp P e n r i ω s x = ν} ⊆
        Subtype.val ⁻¹' ({(x₀ : F), -(x₀ : F) - 2 * a} : Set F) := fun x hx ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (hx.trans hx₀.symm)) with h | h
      · exact Or.inl (show (x : F) = (x₀ : F) by linear_combination h)
      · exact Or.inr (Set.mem_singleton_iff.mpr
          (show (x : F) = -(x₀ : F) - 2 * a by linear_combination h))
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Root-of-unity exponent for `ζ_{M₁}` (`M₁ = |RMLevelIndex P e (r^i r² n)|`). -/
def rmLevelTorsionPhaseInt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    (x : 𝓞 F) : ℤ :=
  let N := r * r * n
  let N₁ := r ^ i * N
  let M := Nat.card (RMLevelIndex P e N)
  let M₁ := Nat.card (RMLevelIndex P e N₁)
  let u₀ := rmLevelU0 P e N s
  let u₁ := rmLevelU1 P e N s
  let v₁ := rmLevelU1 P e N₁ ω
  (-((M / 2 * (M₁ / M) : ℕ) : ℤ) * (Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * e) * u₁))).num) +
    ((M₁ / (M * r ^ i) : ℕ) : ℤ) * (Algebra.trace ℚ F (((M : F) * u₀) * (((N₁ : F) * e) * v₁))).num +
    ((M₁ / (r * r ^ i) : ℕ) : ℤ) * (Algebra.trace ℚ F ((x : F) * (((N₁ : F) * e) * v₁))).num +
    ((M₁ / r : ℕ) : ℤ) * (Algebra.trace ℚ F ((x : F) * (((N : F) * e) * u₁))).num

/-- Formal `q`-series of `rmLevelTorsionThetaCoord P e n r i τ ω s` over any `R` with `ζ₁ : Rˣ`. -/
def rmLevelTorsionQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ₁ : Rˣ) :
    FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R where
  coeff ν := ∑ x ∈ (finite_rmLevelTorsionQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset,
    ((ζ₁ ^ rmLevelTorsionPhaseInt P e n r i ω s x : Rˣ) : R)

/-- Primitive complex `M₁`-th root of unity `exp(2πi / |RMLevelIndex P e (r^i r² n)|)`. -/
def zetaLevelTorsionComplex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ) : ℂˣ :=
  Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I /
      (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ)))
    (Complex.exp_ne_zero _)

/-- `s`-independent nonvanishing scale factor making `rmLevelThetaCoord ... s (rmLevelLift ... ω)`
a holomorphic `q`-series on `ℍ^F` with totally positive exponents. -/
def rmLevelTorsionScale (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((r * r * n : ℕ) : ℂ) *
      ∑ w : InfinitePlace F, (realEmb w e : ℂ) *
        (realEmb w (rmLevelU0 P e (r ^ i * (r * r * n)) ω) : ℂ) ^ 2 * (τ w : ℂ)) *
    (rmGaussFactor e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹

theorem rmLevelTorsionScale_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    rmLevelTorsionScale P e n r i τ ω ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (Complex.exp_ne_zero _))

/-- Scaled level-`r^i r² n` torsion theta coordinate on `ℍ^F`. -/
def rmLevelTorsionThetaCoord (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r ^ i * (r * r * n)))
    (s : RMLevelIndex P e (r * r * n)) : ℂ :=
  rmLevelTorsionScale P e n r i τ ω *
    rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)

theorem rmLevelTorsionQSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ₁ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmLevelTorsionQSeries P he hn hr i ω s ζ₁) =
      rmLevelTorsionQSeries P he hn hr i ω s (Units.map φ.toMonoidHom ζ₁) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

theorem card_rmLevelIndex_divisibilities (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    let N := r * r * n
    let N₁ := r ^ i * N
    let M := Nat.card (RMLevelIndex P e N)
    let M₁ := Nat.card (RMLevelIndex P e N₁)
    M ∣ M₁ ∧ M * r ^ i ∣ M₁ ∧ r * r ^ i ∣ M₁ ∧ r ∣ M₁ := by
  intro N N₁ M M₁
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN₁0 : N₁ ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have hM : M = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN0
  have hM₁ : M₁ = (N₁ ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN₁0
  have hrel : M₁ = M * (r ^ i) ^ (2 * Module.finrank ℚ F) := by
    rw [hM, hM₁]; dsimp only [N₁]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (Module.finrank ℚ F) 2]; ring
  have hg : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hri_dvd : r ^ i ∣ (r ^ i) ^ (2 * Module.finrank ℚ F) :=
    dvd_pow_self _ (by omega)
  have hM_dvd : M ∣ M₁ := ⟨(r ^ i) ^ (2 * Module.finrank ℚ F), hrel⟩
  have hMri_dvd : M * r ^ i ∣ M₁ := hrel ▸ mul_dvd_mul_left M hri_dvd
  have hN₁_dvd : N₁ ∣ M₁ := by
    rw [hM₁]
    exact dvd_trans (dvd_pow_self N₁ (by omega))
      (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero))
  have hrri_dvd : r * r ^ i ∣ M₁ := dvd_trans ⟨r * n, by dsimp [N₁, N]; ring⟩ hN₁_dvd
  exact ⟨hM_dvd, hMri_dvd, hrri_dvd, dvd_trans (dvd_mul_right r (r ^ i)) hrri_dvd⟩

/-- Exact unit-invariance subgroup `U_i := sqCongUnitSubgroup (4 * r * r^i * M₁)` for level `N₁`. -/
def rmLevelTorsionUnitSubgroup (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ) :
    Subgroup (𝓞 F)ˣ :=
  sqCongUnitSubgroup (4 * r * r ^ i * Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))))

omit [NumberField.IsTotallyReal F] in
theorem rmLevelTorsionUnitSubgroup_le_totPos (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F)
    (n r i : ℕ) :
    rmLevelTorsionUnitSubgroup (F := F) P e n r i ≤
      NumberField.totallyPositiveIntegerUnits (K := F) :=
  sqCongUnitSubgroup_le_totPos _

theorem rmLevelTorsionUnitSubgroup_le_aug (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    rmLevelTorsionUnitSubgroup P e n r i ≤ rmAugCuspUnitSubgroup P e n r := by
  obtain ⟨k, hk⟩ := (card_rmLevelIndex_divisibilities P he hn hr i).1
  rintro u ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
  refine Ideal.mem_span_singleton.mpr ⟨((r ^ i * k : ℕ) : 𝓞 F) * w, ?_⟩
  rw [hw, hk]; push_cast; ring

end TorsionQSeries

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
