module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Local `SL₂` Congruence Lifting over Local Rings (`CuspAdelicSL2`)

Proves `adelicCusp_eq_of_row_congr`: if two cusps `g₁, g₂ ∈ GL2Plus F` on component `c₀` satisfy
`lam * 𝔟₂ = 𝔟₁` and `lam * (-y₂, x₂) ≡ (-y₁, x₁) * γ (mod (t 𝔡)⁻¹ 𝔫 𝔟₁ × 𝔫 𝔟₁)` for some
`γ ∈ Gamma P 𝔫 c₀` and `lam ∈ Fˣ`, then `diagEmb g₁⁻¹ * componentRep P c₀` and
`diagEmb g₂⁻¹ * componentRep P c₀` define the same `AdelicCusp F 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing NumberField
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CuspAdelicSL2

private lemma isUnit_of_sub_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {x y : R} (hx : IsUnit x) (hsub : y - x ∈ maximalIdeal R) : IsUnit y := by
  by_contra hy
  have hy' : y ∈ maximalIdeal R := (mem_maximalIdeal y).mpr hy
  have hx' : x ∈ maximalIdeal R := by
    have := Ideal.sub_mem (maximalIdeal R) hy' hsub
    rwa [sub_sub_cancel] at this
  exact ((mem_maximalIdeal x).mp hx') hx

/-- In any local commutative ring `R`, given unimodular vectors `(α, β)` and `(α', β')` congruent
mod `n`, there exists `[[a, b], [c, d]] ∈ SL₂(R)` with `c ∈ (n)`, `d - 1 ∈ (n)`, and
`(α, β) * [[a, b], [c, d]] = (α', β')`. -/
theorem exists_sl2_local_congr {R : Type*} [CommRing R] [IsLocalRing R]
    {n α β α' β' : R} (h1 : IsUnit α ∨ IsUnit β) (h2 : IsUnit α' ∨ IsUnit β')
    (hα : n ∣ α' - α) (hβ : n ∣ β' - β) :
    ∃ a b c d : R, a * d - b * c = 1 ∧ n ∣ c ∧ n ∣ d - 1 ∧
      α * a + β * c = α' ∧ α * b + β * d = β' := by
  by_cases hn : IsUnit n
  · -- `n` is a unit: any `SL₂(R)` matrix sending `(α, β)` to `(α', β')` suffices.
    have hex_sl (x y : R) (hxy : IsUnit x ∨ IsUnit y) :
        ∃ p q r s : R, p * s - q * r = 1 ∧ p = x ∧ q = y := by
      rcases hxy with hx | hy
      · exact ⟨x, y, 0, ↑hx.unit⁻¹, by rw [mul_zero, sub_zero]; exact hx.mul_val_inv, rfl, rfl⟩
      · exact ⟨x, y, -↑hy.unit⁻¹, 0, by rw [mul_zero, zero_sub, mul_neg, neg_neg]; exact hy.mul_val_inv, rfl, rfl⟩
    obtain ⟨p₁, q₁, r₁, s₁, hd₁, rfl, rfl⟩ := hex_sl α β h1
    obtain ⟨p₂, q₂, r₂, s₂, hd₂, rfl, rfl⟩ := hex_sl α' β' h2
    -- `B = M₁⁻¹ * M₂` where `M₁⁻¹ = [[s₁, -q₁], [-r₁, p₁]]`.
    let a := s₁ * p₂ - q₁ * r₂
    let b := s₁ * q₂ - q₁ * s₂
    let c := -r₁ * p₂ + p₁ * r₂
    let d := -r₁ * q₂ + p₁ * s₂
    refine ⟨a, b, c, d, ?_, hn.dvd, hn.dvd, ?_, ?_⟩
    · dsimp only [a, b, c, d]
      calc (s₁ * p₂ - q₁ * r₂) * (-r₁ * q₂ + p₁ * s₂) - (s₁ * q₂ - q₁ * s₂) * (-r₁ * p₂ + p₁ * r₂)
          = (p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) := by ring
        _ = 1 := by rw [hd₁, hd₂, mul_one]
    · dsimp only [a, c]
      calc p₁ * (s₁ * p₂ - q₁ * r₂) + q₁ * (-r₁ * p₂ + p₁ * r₂)
          = (p₁ * s₁ - q₁ * r₁) * p₂ := by ring
        _ = p₂ := by rw [hd₁, one_mul]
    · dsimp only [b, d]
      calc p₁ * (s₁ * q₂ - q₁ * s₂) + q₁ * (-r₁ * q₂ + p₁ * s₂)
          = (p₁ * s₁ - q₁ * r₁) * q₂ := by ring
        _ = q₂ := by rw [hd₁, one_mul]
  · have hn_max : n ∈ maximalIdeal R := (mem_maximalIdeal n).mpr hn
    rcases h1 with hαu | hβu
    · have hα'u : IsUnit α' := isUnit_of_sub_mem_maximalIdeal hαu (by
        obtain ⟨k, hk⟩ := hα; rw [hk]; exact Ideal.mul_mem_right k _ hn_max)
      let u := hαu.unit; let u' := hα'u.unit
      let a := α' * ↑u⁻¹; let d := α * ↑u'⁻¹; let b := (β' - β * d) * ↑u⁻¹
      refine ⟨a, b, 0, d, ?_, dvd_zero n, ?_, ?_, ?_⟩
      · dsimp only [a, d]
        rw [mul_zero, sub_zero, show α' * ↑u⁻¹ * (α * ↑u'⁻¹) = (α * ↑u⁻¹) * (α' * ↑u'⁻¹) by ring,
          hαu.mul_val_inv, hα'u.mul_val_inv, mul_one]
      · obtain ⟨k, hk⟩ := hα
        refine ⟨-k * ↑u'⁻¹, ?_⟩
        dsimp only [d]
        have h1 : α * ↑u'⁻¹ - 1 = -(α' - α) * ↑u'⁻¹ := by
          have hu' : α' * (↑u'⁻¹ : R) = 1 := hα'u.mul_val_inv
          linear_combination hu'
        rw [h1, hk]; ring
      · dsimp only [a]; rw [mul_zero, add_zero, ← mul_assoc, mul_comm α α', mul_assoc,
          hαu.mul_val_inv, mul_one]
      · dsimp only [b]; rw [← mul_assoc, mul_comm α (β' - β * d), mul_assoc, hαu.mul_val_inv,
          mul_one, sub_add_cancel]
    · have hβ'u : IsUnit β' := isUnit_of_sub_mem_maximalIdeal hβu (by
        obtain ⟨k, hk⟩ := hβ; rw [hk]; exact Ideal.mul_mem_right k _ hn_max)
      let u := hβu.unit; let u' := hβ'u.unit
      let d := β' * ↑u⁻¹; let a := β * ↑u'⁻¹; let c := (α' - α * a) * ↑u⁻¹
      refine ⟨a, 0, c, d, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [a, d]
        rw [zero_mul, sub_zero, show β * ↑u'⁻¹ * (β' * ↑u⁻¹) = (β * ↑u⁻¹) * (β' * ↑u'⁻¹) by ring,
          hβu.mul_val_inv, hβ'u.mul_val_inv, mul_one]
      · obtain ⟨k₁, hk₁⟩ := hα; obtain ⟨k₂, hk₂⟩ := hβ
        refine ⟨(k₁ + α * k₂ * ↑u'⁻¹) * ↑u⁻¹, ?_⟩
        dsimp only [c, a]
        have hu' : β' * (↑u'⁻¹ : R) = 1 := hβ'u.mul_val_inv
        have hnum : α' - α * (β * ↑u'⁻¹) = (α' - α) + α * (β' - β) * ↑u'⁻¹ := by
          linear_combination -α * hu'
        rw [hnum, hk₁, hk₂]; ring
      · obtain ⟨k, hk⟩ := hβ
        refine ⟨k * ↑u⁻¹, ?_⟩
        dsimp only [d]
        have hu : β * (↑u⁻¹ : R) = 1 := hβu.mul_val_inv
        have h1 : β' * ↑u⁻¹ - 1 = (β' - β) * ↑u⁻¹ := by linear_combination hu
        rw [h1, hk]; ring
      · dsimp only [c]
        have h1 : β * ((α' - α * a) * ↑u⁻¹) = α' - α * a := by
          rw [mul_comm β, mul_assoc, mul_comm (↑u⁻¹ : R) β, hβu.mul_val_inv, mul_one]
        rw [h1, add_sub_cancel]
      · dsimp only [d]; rw [mul_zero, zero_add, ← mul_assoc, mul_comm β β', mul_assoc,
          hβu.mul_val_inv, mul_one]


end CuspAdelicSL2

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
