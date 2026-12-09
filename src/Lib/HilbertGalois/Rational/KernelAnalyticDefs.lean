module

public import Lib.HilbertGalois.Rational.KernelLatticeDefs

/-!
# Analytic definitions for the Zagier–Kudla theta kernel `ω_m(z)` and `Ω(z; τ)`

Defines `kernelFiber`, `kernelNormSq`, `kernelShell`, `kernelBox`,
`kernelPolyOnC`, `kernelTermOnC`, `kernelTermDeriv`, `kernelOmegaM`, `kernelOmegaMOnC`,
`kernelOmegaMZero`, `kernelOmegaMPos`, `kernelOmega`, `kernelOmegaOnC`, `kernelOmegaConj`, and
`kernelOmegaConjOnC`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Quadric fiber `{ X : KernelVec d // q_lat(X) = d * m }` at `m : ℕ`. -/
abbrev kernelFiber (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (m : ℕ) : Type :=
  { X : KernelVec d // kernelQuadLat d (kernelCofactor 𝔫 ψ) X = (d : ℤ) * (m : ℤ) }

/-- Euclidean squared norm `a² + y₁² + y₂² + c²` on `KernelVec d`. -/
def kernelNormSq (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)] (X : KernelVec d) : ℝ :=
  (X.a : ℝ) ^ 2 + (realEmb (realQuadPosPlace d) (X.y : realQuadField d)) ^ 2 +
    (realEmb (realQuadNegPlace d) (X.y : realQuadField d)) ^ 2 + (X.c : ℝ) ^ 2

/-- Lattice shell `{ X ∈ kernelFiber d 𝔫 ψ m | kernelNormSq d X ≤ T² }`. -/
def kernelShell (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m : ℕ) (T : ℝ) :
    Set (kernelFiber d 𝔫 ψ m) :=
  { X | kernelNormSq d X.1 ≤ T ^ 2 }

/-- Compact box `|Re z_w| ≤ R`, `δ ≤ Im z_w ≤ R` inside `InfinitePlace (realQuadField d) → ℂ`. -/
def kernelBox (d : ℕ) (R δ : ℝ) : Set (InfinitePlace (realQuadField d) → ℂ) :=
  { z | ∀ w : InfinitePlace (realQuadField d), |(z w).re| ≤ R ∧ δ ≤ (z w).im ∧ (z w).im ≤ R }

/-- `kernelPoly` viewed directly on `InfinitePlace (realQuadField d) → ℂ`. -/
def kernelPolyOnC (d N f' : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (X : KernelVec d) (z : InfinitePlace (realQuadField d) → ℂ) : ℂ :=
  let w₁ := realQuadPosPlace d; let w₂ := realQuadNegPlace d; let M := kernelMatrix d N f' X
  (realEmb w₁ (M 0 0) : ℂ) * z w₁ * z w₂ + (realEmb w₁ (M 0 1) : ℂ) * z w₁ +
    (realEmb w₁ (M 1 0) : ℂ) * z w₂ + (realEmb w₁ (M 1 1) : ℂ)

/-- `kernelTerm` viewed directly on `InfinitePlace (realQuadField d) → ℂ`. -/
def kernelTermOnC (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (X : KernelVec d) (z : InfinitePlace (realQuadField d) → ℂ) : ℂ :=
  kernelWeight d 𝔫 ψ X * (kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X z) ^ (-(k : ℤ))

/-- Explicit Fréchet derivative of `z ↦ kernelTermOnC d k 𝔫 ψ X z` at `z`. -/
def kernelTermDeriv (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (X : KernelVec d) (z : InfinitePlace (realQuadField d) → ℂ) :
    (InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ :=
  let w₁ := realQuadPosPlace d; let w₂ := realQuadNegPlace d
  let N := Ideal.absNorm 𝔫.1; let f' := kernelModulus 𝔫 ψ; let M := kernelMatrix d N f' X
  let A : ℂ := (realEmb w₁ (M 0 0) : ℂ)
  let B₁ : ℂ := (realEmb w₁ (M 0 1) : ℂ)
  let B₂ : ℂ := (realEmb w₁ (M 1 0) : ℂ)
  (-(k : ℂ) * kernelWeight d 𝔫 ψ X * (kernelPolyOnC d N f' X z) ^ (-(k : ℤ) - 1)) •
    ((A * z w₂ + B₁) • ContinuousLinearMap.proj (R := ℂ) w₁ +
     (A * z w₁ + B₂) • ContinuousLinearMap.proj (R := ℂ) w₂)

/-- The `m`-th Zagier–Kudla kernel `ω_m(z) = ∑_{q_lat(X) = d m} Φ(X) Q_X(z)^{-k}` on `ℂ^{∞}`. -/
def kernelOmegaMOnC (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m : ℕ)
    (z : InfinitePlace (realQuadField d) → ℂ) : ℂ :=
  ∑' X : kernelFiber d 𝔫 ψ m, kernelTermOnC d k 𝔫 ψ X.1 z

/-- The `m`-th Zagier–Kudla kernel `ω_m(z)` on `HilbertHalfSpace (realQuadField d)`. -/
def kernelOmegaM (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m : ℕ)
    (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∑' X : kernelFiber d 𝔫 ψ m, kernelTerm d k 𝔫 ψ X.1 z

/-- The `a = 0` sub-sum `ω_m^{(0)}(z)` of `ω_m(z)`. -/
def kernelOmegaMZero (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m : ℕ)
    (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∑' X : { X : kernelFiber d 𝔫 ψ m // X.1.a = 0 }, kernelTerm d k 𝔫 ψ X.1.1 z

/-- The `a > 0` sub-sum `ω_m^{(+)}(z)` of `ω_m(z)`. -/
def kernelOmegaMPos (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m : ℕ)
    (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∑' X : { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a }, kernelTerm d k 𝔫 ψ X.1.1 z

/-- Full two-variable kernel `Ω(z; τ) = ∑_{m ≥ 1} m^{k-1} ω_m(z) e(m τ)` on `ℂ^{∞} × ℂ`. -/
def kernelOmegaOnC (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : InfinitePlace (realQuadField d) → ℂ) (τ : ℂ) : ℂ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaMOnC d k 𝔫 ψ (m + 1) z *
    Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)

/-- Full two-variable kernel `Ω(z; τ)` on `ℍ² × ℍ`. -/
def kernelOmega (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) : ℂ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) z *
    Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))

/-- Conjugate-coefficient companion `Ω^c(z; τ)` on `ℍ² × ℂ`. -/
def kernelOmegaConjOnC (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) (τ : ℂ) : ℂ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * starRingEnd ℂ (kernelOmegaM d k 𝔫 ψ (m + 1) z) *
    Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)

/-- Conjugate-coefficient companion `Ω^c(z; τ) = ∑_{m ≥ 1} m^{k-1} conj(ω_m(z)) e(m τ)` on `ℍ² × ℍ`
(holomorphic in `τ` of nebentypus `ψ`, paired with `g ∈ S_k(N, ψ)`). -/
def kernelOmegaConj (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) : ℂ :=
  kernelOmegaConjOnC d k 𝔫 ψ z (τ : ℂ)

end Lib.HilbertGalois.Rational
