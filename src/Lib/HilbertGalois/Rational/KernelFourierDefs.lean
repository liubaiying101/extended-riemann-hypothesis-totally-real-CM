module

public import Lib.HilbertGalois.Rational.KernelLatticeDefs
import Mathlib.Algebra.Order.Star.Int

/-!
# Concrete definitions for the Zagier–Kudla Fourier expansion and Poincaré series

Definitions:
`kernelLevelGaussSum`, `normGaussSum`, `realQuadSymp`, `kloostermanSum`, `kernelKloosterman`,
`besselIntegralAt`, `besselIntegral`, `kernelArchIntegral`, `PoincareRow`, `poincareMatrix`,
`poincareTerm`, `poincareSeries`, `poincareFourierCoeff`, `kernelDivisors`, and
`kernelFourierConst`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Level-`f'` finite Gauss sum `G_{f'}(n) = ∑_{s < f'} w_N(s) exp(2πi n s / f')`. -/
def kernelLevelGaussSum (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (n : ℕ) : ℂ :=
  let M := kernelModulus 𝔫 ψ
  ∑ s ∈ Finset.range M,
    kernelLevelWeight 𝔫 ψ (s : ℤ) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (s : ℂ) / (M : ℂ)))

/-- Quadratic norm Gauss sum `∑_{p, q < B} exp(2πi s (p² + p q - ((d-1)/4) q²) / B)`. -/
def normGaussSum (d B : ℕ) (s : ℤ) : ℂ :=
  let k₀ : ℤ := ((d : ℤ) - 1) / 4
  ∑ p ∈ Finset.range B, ∑ q ∈ Finset.range B,
    Complex.exp (2 * Real.pi * Complex.I *
      (((s * ((p : ℤ) ^ 2 + (p : ℤ) * (q : ℤ) - k₀ * (q : ℤ) ^ 2)) : ℤ) : ℂ) / (B : ℂ))

/-- Symplectic pairing `T(ν, y) = Tr_{K/ℚ}(ν' y √d) / d = p₁ q₂ - p₂ q₁` on `𝓞 K_d`. -/
def realQuadSymp (d : ℕ) (ν y : 𝓞 (realQuadField d)) : ℤ :=
  realQuadTrace d (realQuadConj d ν * y * realQuadSqrtInt d) / (d : ℤ)

/-- Twisted Kloosterman sum `K_{N, χ}(m, n; c) = ∑_{x ∈ (ℤ/cℤ)ˣ} χ(x) e((m x⁻¹ + n x) / c)`. -/
def kloostermanSum (N : ℕ) (χ : ZMod N → ℂ) (m n : ℤ) (c : ℕ) : ℂ :=
  if hc : c = 0 then 0
  else if c = 1 then χ 1
  else
    let _ : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ,
      χ ((x.1.val : ℕ) : ZMod N) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((m * ((x⁻¹ : (ZMod c)ˣ).1.val : ℤ) + n * (x.1.val : ℤ)) : ℤ) : ℂ) / (c : ℂ))

/-- Finite Kloosterman-type sum over `y ∈ 𝓞_K / N a₁ 𝓞_K` in the `a₁`-th Fourier unfolding. -/
def kernelKloosterman (d : ℕ) [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (m a₁ : ℕ) (ν : 𝓞 (realQuadField d)) : ℂ :=
  open Classical in
  let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let M := N * a₁
  ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
    let y : 𝓞 (realQuadField d) := (p : 𝓞 (realQuadField d)) +
      (q : 𝓞 (realQuadField d)) * realQuadOmega d hd8
    if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) then
      kernelWeight d 𝔫 ψ
        ⟨(a₁ : ℤ), y, -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
        Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν y : ℂ) / (M : ℂ)))
    else 0

/-- Bessel-free contour integral `∫_ℝ (x + i y)^{-k} exp(-2πi (α (x + i y) + β / (x + i y))) dx`. -/
def besselIntegralAt (k : ℕ) (α β y : ℝ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-(k : ℤ)) *
    Complex.exp (-2 * Real.pi * Complex.I *
      ((α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (β : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I)))

/-- Canonical Bessel-free integral at height `y = 1`. -/
def besselIntegral (k : ℕ) (α β : ℝ) : ℂ := besselIntegralAt k α β 1

/-- 2D archimedean Fourier integral for the `a₁ ≥ 1` unfolding of `ω_m^{(+)}`. -/
def kernelArchIntegral (k : ℕ) (A R ν₁ ν₂ : ℝ) : ℂ :=
  ∫ x₁ : ℝ, ∫ x₂ : ℝ,
    ((A : ℂ) * ((x₁ : ℂ) + Complex.I) * ((x₂ : ℂ) + Complex.I) - (A * R : ℂ)) ^ (-(k : ℤ)) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((ν₁ : ℂ) * ((x₁ : ℂ) + Complex.I) + (ν₂ : ℂ) * ((x₂ : ℂ) + Complex.I)))

/-- Bottom-row representatives `(c, d)` of `Γ_∞ \ Γ₀(N)` (modulo `±I`). -/
abbrev PoincareRow (N : ℕ) : Type :=
  { p : ℕ × ℤ // (p.1 = 0 ∧ p.2 = 1) ∨ (0 < p.1 ∧ N ∣ p.1 ∧ IsCoprime (p.1 : ℤ) p.2) }

/-- Explicit lift of a bottom row `p : PoincareRow N` to `SL(2, ℤ)`. -/
def poincareMatrix {N : ℕ} (p : PoincareRow N) : SL(2, ℤ) :=
  if h : p.1.1 = 0 then 1
  else
    ⟨!![Int.gcdA p.1.2 (p.1.1 : ℤ), -Int.gcdB p.1.2 (p.1.1 : ℤ); (p.1.1 : ℤ), p.1.2], by
      have hcop : IsCoprime (p.1.1 : ℤ) p.1.2 := (p.2.resolve_left fun h0 ↦ h h0.1).2.2
      have hgcd : Int.gcd p.1.2 (p.1.1 : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
      have hab := Int.gcd_eq_gcd_ab p.1.2 (p.1.1 : ℤ)
      rw [hgcd, Nat.cast_one] at hab; simp only [Matrix.det_fin_two_of]; linarith⟩

/-- Individual coset summand of the weight-`k` level-`N` Poincaré series `P_{n, N, χ}(τ)`. -/
def poincareTerm (k N : ℕ) (χ : ZMod N → ℂ) (n : ℕ) (p : PoincareRow N) (τ : UpperHalfPlane) : ℂ :=
  starRingEnd ℂ (χ (p.1.2 : ZMod N)) * ((p.1.1 : ℂ) * (τ : ℂ) + (p.1.2 : ℂ)) ^ (-(k : ℤ)) *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((poincareMatrix p • τ : UpperHalfPlane) : ℂ))

/-- Weight-`k` level-`N` Poincaré series `P_{n, N, χ}(τ)` with nebentypus `χ`. -/
def poincareSeries (k N : ℕ) (χ : ZMod N → ℂ) (n : ℕ) (τ : UpperHalfPlane) : ℂ :=
  ∑' p : PoincareRow N, poincareTerm k N χ n p τ

/-- Exact `m`-th Fourier coefficient of `P_{n, N, χ}(τ)` (`m ≥ 1`). -/
def poincareFourierCoeff (k N : ℕ) (χ : ZMod N → ℂ) (n m : ℕ) : ℂ :=
  (if m = n then (1 : ℂ) else 0) +
    ∑' a : ℕ, ((N * (a + 1) : ℕ) : ℂ) ^ (-(k : ℤ)) *
      kloostermanSum N χ (m : ℤ) (n : ℤ) (N * (a + 1)) *
      besselIntegral k (m : ℝ) ((n : ℝ) / ((N * (a + 1) : ℕ) : ℝ) ^ 2)

/-- Positive rational integer divisors `r ∣ ν` in `𝓞 K_d` (matching `bcCoeff`). -/
def kernelDivisors (d : ℕ) (ν : 𝓞 (realQuadField d)) : Finset ℕ :=
  open Classical in
  (Nat.divisors (realQuadNorm d ν).natAbs).filter fun r : ℕ ↦ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν

/-- Global nonzero Fourier constant `C₀ = 2 (f' d)^{-k} ((-2πi)^k / (k-1)!) G_tot(1)`. -/
def kernelFourierConst (d k : ℕ) [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) : ℂ :=
  2 * (((kernelModulus 𝔫 ψ * d : ℕ) : ℂ) ^ (-(k : ℤ))) *
    ((-2 * Real.pi * Complex.I) ^ k / (Nat.factorial (k - 1) : ℂ)) * kernelGaussSum d 𝔫 ψ 1

end Lib.HilbertGalois.Rational
