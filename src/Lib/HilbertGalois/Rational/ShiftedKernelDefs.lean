module

public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Concrete shifted-lattice theta-kernel definitions for non-principal classes

Definitions:
`conjIdeal`, `shiftedIdeal`, `shiftedPeriod`, `shiftedSqConjIdeal`, `scaleByAbsNormInv`,
`shiftedMatrix`, `shiftedQuadLat`, `shiftedFiber`, `shiftedTerm`, `shiftedOmegaM`,
`shiftedOmegaMZero`, `shiftedOmegaMPos`, `shiftedOmega`, `shiftedOmegaConj`, `shiftedLiftFun`,
`shiftedBasisElem`, and `shiftedKernelKloosterman`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField Lib.HilbertModularForms TauCeti.HilbertModular
  UpperHalfPlane
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Galois-conjugate nonzero integral ideal `𝔟' = σ(𝔟)` in `𝓞 (realQuadField d)`. -/
def conjIdeal (d : ℕ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) : (Ideal (𝓞 (realQuadField d)))⁰ :=
  ⟨Ideal.map (realQuadConj d) 𝔟.1, by
    rw [mem_nonZeroDivisors_iff_ne_zero]; intro h
    have h0 : 𝔟.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔟.2
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hmem := Ideal.mem_map_of_mem (realQuadConj d) hx
    rw [show Ideal.map (realQuadConj d) 𝔟.1 = ⊥ from h, Ideal.mem_bot] at hmem
    have hcoe : quadGalAut d (x : realQuadField d) = 0 := by
      simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) hmem
    exact hx0 (Subtype.ext ((map_eq_zero (quadGalAut d)).mp hcoe))⟩

/-- Nonvanishing of `Ideal.absNorm 𝔟.1` for a nonzero integral ideal `𝔟` of `𝓞 K_d`. -/
theorem absNorm_quadIdeal_ne_zero {d : ℕ} (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    Ideal.absNorm 𝔟.1 ≠ 0 :=
  Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔟.2)

/-- Invertible fractional ideal `𝔟⁻¹ 𝔟'` of norm `1`. -/
def shiftedIdeal (d : ℕ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ :=
  (FractionalIdeal.mk0 (realQuadField d) 𝔟)⁻¹ *
    FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟)

/-- Shifted period ideal `𝔟 (𝔟')⁻¹ 𝔡⁻¹ = (N 𝔟)⁻¹ · 𝔟² 𝔡⁻¹`, dual to `𝔟⁻¹ 𝔟'`. -/
def shiftedPeriod (d : ℕ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ :=
  (shiftedIdeal d 𝔟)⁻¹ *
    polarizationCoordinateIdeal
      (1 : (FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))ˣ)

/-- Integral ideal `(𝔟')² = N(𝔟) · (𝔟⁻¹ 𝔟') ⊆ 𝓞 K_d`. -/
def shiftedSqConjIdeal (d : ℕ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    Ideal (𝓞 (realQuadField d)) :=
  (conjIdeal d 𝔟).1 ^ 2

/-- Positive scaling `z ↦ (N 𝔟)⁻¹ • z` on `ℍ²`. -/
def scaleByAbsNormInv (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (z : HilbertHalfSpace (realQuadField d)) :
    HilbertHalfSpace (realQuadField d) :=
  diagGLF (Units.mk0 (Ideal.absNorm 𝔟.1 : realQuadField d)
    (Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)))⁻¹ 1 • z

/-- Shifted `σ`-Hermitian matrix `[[N f' d a, f' √d (Y / B)], [-f' √d (Y' / B), c]]`. -/
def shiftedMatrix (d N f' B : ℕ) (X : KernelVec d) :
    Matrix (Fin 2) (Fin 2) (realQuadField d) :=
  !![((N : realQuadField d) * (f' : realQuadField d) * (d : realQuadField d)) *
        (X.a : realQuadField d),
      (f' : realQuadField d) * realQuadSqrtMem d * ((X.y : realQuadField d) / (B : realQuadField d));
     (f' : realQuadField d) * (-realQuadSqrtMem d) *
        (quadGalAut d (X.y : realQuadField d) / (B : realQuadField d)),
      (X.c : realQuadField d)]

/-- Shifted integer quadratic form `-(N₁' a c + N(Y) / B²)`. -/
def shiftedQuadLat (d N₁' B : ℕ) (X : KernelVec d) : ℤ :=
  -((N₁' : ℤ) * X.a * X.c + realQuadNorm d X.y / ((B : ℤ) ^ 2))

/-- Shifted fiber `{X : Y ∈ (𝔟')², shiftedQuadLat X = d · m}`. -/
def shiftedFiber (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m : ℕ) : Type :=
  { X : KernelVec d // X.y ∈ shiftedSqConjIdeal d 𝔟 ∧
      shiftedQuadLat d (kernelCofactor 𝔫 ψ) (Ideal.absNorm 𝔟.1) X = (d : ℤ) * (m : ℤ) }

/-- Individual summand `Φ(X) · Q_{shiftedMatrix X}(w)^{-k}` of `ω_{m, 𝔟}(w)`. -/
def shiftedTerm (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (X : KernelVec d)
    (w : HilbertHalfSpace (realQuadField d)) : ℂ :=
  kernelWeight d 𝔫 ψ X *
    (kernelPolyMatrix d
      (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X) w) ^
      (-(k : ℤ))

/-- Shifted Zagier–Kudla kernel `ω_{m, 𝔟}(w)` on `ℍ²`. -/
def shiftedOmegaM (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m : ℕ)
    (w : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∑' X : shiftedFiber d 𝔫 ψ 𝔟 m, shiftedTerm d k 𝔫 ψ 𝔟 X.1 w

/-- The `a = 0` sub-sum `ω_{m, 𝔟}^{(0)}(w)`. -/
def shiftedOmegaMZero (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m : ℕ)
    (w : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∑' X : { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a = 0 }, shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 w

/-- The `a > 0` sub-sum `ω_{m, 𝔟}^{(+)}(w)`. -/
def shiftedOmegaMPos (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m : ℕ)
    (w : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∑' X : { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a }, shiftedTerm d k 𝔫 ψ 𝔟 X.1.1 w

/-- Shifted two-variable theta kernel `Ω_𝔟(w; τ) = ∑_{m ≥ 1} m^{k-1} ω_{m, 𝔟}(w) e(m τ)`. -/
def shiftedOmega (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (w : HilbertHalfSpace (realQuadField d))
    (τ : UpperHalfPlane) : ℂ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) w *
    Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))

/-- Conjugate shifted kernel `Ω_𝔟^c(w; τ) = conj(Ω_𝔟(w; -conj(τ)))`. -/
def shiftedOmegaConj (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (w : HilbertHalfSpace (realQuadField d))
    (τ : UpperHalfPlane) : ℂ :=
  starRingEnd ℂ (shiftedOmega d k 𝔫 ψ 𝔟 w ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩)

/-- Shifted Petersson lift `w ↦ ⟨Ω_𝔟^c(w; ·), g_cl⟩_{Γ₀(N)}`. -/
def shiftedLiftFun (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (g : AdelicFn ℚ)
    (w : HilbertHalfSpace (realQuadField d)) : ℂ :=
  peterssonGamma0 k (Ideal.absNorm 𝔫.1) (shiftedOmegaConj d k 𝔫 ψ 𝔟 w) (ratClassical g)

/-- Integral basis vector `B · √d · β_j' ∈ (𝔟')²` corresponding to the `j`-th basis vector `β_j`
of `shiftedPeriod d 𝔟`. -/
def shiftedBasisElem (d : ℕ) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (j : Free.ChooseBasisIndex ℤ
      (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) :
    𝓞 (realQuadField d) :=
  Classical.epsilon fun y : 𝓞 (realQuadField d) ↦
    (y : realQuadField d) =
      (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d *
        quadGalAut d (basisOfFractionalIdeal (realQuadField d) (shiftedPeriod d 𝔟) j)

/-- Finite shifted Kloosterman sum over `(𝔟')² / (N a₁ · (𝔟')²)` indexed by `shiftedBasisElem`. -/
def shiftedKernelKloosterman (d : ℕ) [Fact d.Prime]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (m a₁ : ℕ) (νB : 𝓞 (realQuadField d)) : ℂ :=
  let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let B := Ideal.absNorm 𝔟.1
  let M := N * a₁
  ∑ f : Free.ChooseBasisIndex ℤ
      (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin M,
    let Y : 𝓞 (realQuadField d) := ∑ j, ((f j : ℕ) : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j
    let normY : ℤ := realQuadNorm d Y / ((B : ℤ) ^ 2)
    if ((N₁' * a₁ : ℕ) : ℤ) ∣ normY + (d : ℤ) * (m : ℤ) then
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y, -((normY + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
        Complex.exp (2 * Real.pi * Complex.I *
          (((realQuadSymp d νB Y / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ)))
    else 0

end Lib.HilbertGalois.Rational
