module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Concrete Dirichlet character and weight definitions for the theta kernel

Definitions:

* `ratModulusEq`: `narrowRayModulus 𝔫 = ratModulus (Ideal.absNorm 𝔫.1) _`.
* `ratDirichletChar`: `NarrowRayClassGroup 𝔫 →* ℂˣ` converted to `DirichletCharacter ℂ N`.
* `kernelUnramRad`: squarefree product `P₀ = ∏_{p ∣ N, p ∤ f_ψ} p` of primes dividing `N` where `ψ`
  is unramified.
* `kernelModulus`: `f' = f_ψ · P₀ = lcm(f_ψ, rad N)`.
* `kernelCofactor`: `N₁' = N / f'`.
* `kernelLevelWeight`: `w_N(c₀) = ψ̄*(c₀) · ∏_{p ∣ P₀} (p · 1_{p ∣ c₀} - 1)` (Fourier-dual weight at
  unramified split primes `p ∣ N` ensuring exact level-`N` Poincaré projection and `ε(p) = 0`).
* `kernelBCChar`: `ε(n) = (n / d) · χ_ψ(n)` (imprimitive mod `N d`, vanishing at `d` and all `p ∣ N`).
* `kernelGaussSum`: `G_tot(n) = ∑_{s : ZMod (f' d)} w_N(s) (s / d) exp(2πi n s / (f' d))`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

/-- `Ideal.absNorm 𝔫.1 ≠ 0` for any nonzero integral ideal `𝔫` of `𝓞 ℚ`. -/
theorem absNorm_ne_zero_of_mem (𝔫 : (Ideal (𝓞 ℚ))⁰) : Ideal.absNorm 𝔫.1 ≠ 0 :=
  Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)

/-- Identification `narrowRayModulus 𝔫 = ratModulus (Ideal.absNorm 𝔫.1) _`. -/
theorem narrowRayModulus_eq_ratModulus (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    narrowRayModulus 𝔫 = ratModulus (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫) := by
  refine Modulus.ext ?_ ?_
  · rw [narrowRayModulus_finitePart, ratModulus_finitePart]
    exact (Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔫.1).symm
  · ext ⟨w, hw⟩
    simp only [narrowRayModulus, mem_narrowModulus_infinitePart, ratModulus_infinitePart,
      Finset.mem_singleton, true_iff]
    exact Subtype.ext (Subsingleton.elim _ _)

/-- Canonical isomorphism `NarrowRayClassGroup 𝔫 ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ`. -/
def ratNarrowRayEquivZMod (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    NarrowRayClassGroup 𝔫 ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ :=
  (narrowRayModulus_eq_ratModulus 𝔫).symm.rec
    (motive := fun 𝔪 _ ↦ RayClassGroup 𝔪 ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ)
    (ratModulusEquivZMod (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))

/-- Convert `ψ : NarrowRayClassGroup 𝔫 →* ℂˣ` to a `DirichletCharacter ℂ (Ideal.absNorm 𝔫.1)`. -/
def ratDirichletChar (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    DirichletCharacter ℂ (Ideal.absNorm 𝔫.1) :=
  MulChar.ofUnitHom (ψ.comp (ratNarrowRayEquivZMod 𝔫).symm.toMonoidHom)

/-- Squarefree product `P₀ = ∏_{p ∣ N, p ∤ f_ψ} p` of primes dividing `N` where `ψ` is unramified. -/
def kernelUnramRad (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) : ℕ :=
  ((Ideal.absNorm 𝔫.1).primeFactors.filter
    fun p ↦ ¬ p ∣ (ratDirichletChar 𝔫 ψ).conductor).prod id

/-- Effective weight modulus `f' = f_ψ · P₀ = lcm(f_ψ, rad N)`. -/
def kernelModulus (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) : ℕ :=
  (ratDirichletChar 𝔫 ψ).conductor * kernelUnramRad 𝔫 ψ

/-- Cofactor `N₁' = N / f'` entering the quadratic form `q_lat(a, y, c) = -(N₁' a c + N(y))`. -/
def kernelCofactor (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) : ℕ :=
  Ideal.absNorm 𝔫.1 / kernelModulus 𝔫 ψ

/-- Level weight `w_N(c₀) = ψ̄*(c₀) · ∏_{p ∣ P₀} (p · 1_{p ∣ c₀} - 1)` on `ℤ`. -/
def kernelLevelWeight (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (c₀ : ℤ) : ℂ :=
  let χ := ratDirichletChar 𝔫 ψ
  starRingEnd ℂ (χ.primitiveCharacter (c₀ : ZMod χ.conductor)) *
    ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter (fun p ↦ ¬ p ∣ χ.conductor),
      if (p : ℤ) ∣ c₀ then ((p : ℂ) - 1) else -1

/-- Base-change character `ε(n) = (n / d) · χ_ψ(n)` (imprimitive mod `N d`, zero at `d` and `p ∣ N`). -/
def kernelBCChar (d : ℕ) [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ) : ℂ :=
  (legendreSym d (n : ℤ) : ℂ) * ratDirichletChar 𝔫 ψ (n : ZMod (Ideal.absNorm 𝔫.1))

/-- Finite Gauss sum `G_tot(n) = ∑_{s < f' d} w_N(s) (s / d) exp(2πi n s / (f' d))`. -/
def kernelGaussSum (d : ℕ) [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ) : ℂ :=
  let M := kernelModulus 𝔫 ψ * d
  ∑ s ∈ Finset.range M,
    kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s : ℂ) / (M : ℂ)))

end Lib.HilbertGalois.Rational
