module

public import Lib.HilbertGalois.Rational.KernelCharDefs
public import Lib.HilbertGalois.Rational.RealQuadIntegers
public import Lib.HilbertGalois.Rational.RealQuadPlaces
import Mathlib.Tactic.TypeStar

/-!
# Concrete theta-kernel lattice, quadratic form, polynomial, and weights

Definitions:

* `KernelVec d`: lattice vector `X = (a, y, c) ∈ ℤ × 𝓞 K_d × ℤ`.
* `kernelMatrix d N f' X`: `σ`-Hermitian matrix `[[N f' d a, f' √d y], [-f' √d y', c]]`.
* `kernelQuadLat d N₁' X`: integer quadratic form `q_lat(X) = -(N₁' a c + N(y))`.
* `kernelPolyMatrix` / `kernelPoly`: bilinear form `Q_X(z₁, z₂) = A z₁ z₂ + B₁ z₁ + B₂ z₂ + C` on `ℍ²`.
* `kernelGenusChar`: ramified `d`-genus character `χ_d(X) ∈ {-1, 0, 1}`.
* `kernelWeight`: combined weight `Φ(X) = w_N(X.c) · χ_d(X)`.
* `Gamma0`: congruence subgroup `Γ₀(𝔫)_c = GL₂⁺(F) ∩ g_c K₀(𝔫) g_c⁻¹`.
* `kernelTerm`: individual summand `z ↦ Φ(X) · Q_X(z)^{-k}` of `ω_m(z)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- A vector `X = (a, y, c) ∈ ℤ × 𝓞 (realQuadField d) × ℤ` in the theta-kernel lattice. -/
@[ext]
structure KernelVec (d : ℕ) where
  /-- Leading integer coordinate (`A = N f' d a`). -/
  a : ℤ
  /-- Middle algebraic-integer coordinate (`B = f' √d y`). -/
  y : 𝓞 (realQuadField d)
  /-- Constant integer coordinate (`C = c`). -/
  c : ℤ

instance (d : ℕ) : Inhabited (KernelVec d) := ⟨⟨0, 0, 0⟩⟩

instance (d : ℕ) : Neg (KernelVec d) := ⟨fun X ↦ ⟨-X.a, -X.y, -X.c⟩⟩

@[simp] theorem KernelVec.neg_a {d : ℕ} (X : KernelVec d) : (-X).a = -X.a := rfl
@[simp] theorem KernelVec.neg_y {d : ℕ} (X : KernelVec d) : (-X).y = -X.y := rfl
@[simp] theorem KernelVec.neg_c {d : ℕ} (X : KernelVec d) : (-X).c = -X.c := rfl

/-- The `σ`-Hermitian matrix `M(X) = [[N f' d a, f' √d y], [-f' √d y', c]]` over `K_d`. -/
def kernelMatrix (d N f' : ℕ) (X : KernelVec d) :
    Matrix (Fin 2) (Fin 2) (realQuadField d) :=
  !![((N : realQuadField d) * (f' : realQuadField d) * (d : realQuadField d)) *
        (X.a : realQuadField d),
      (f' : realQuadField d) * realQuadSqrtMem d * (X.y : realQuadField d);
     (f' : realQuadField d) * (-realQuadSqrtMem d) * quadGalAut d (X.y : realQuadField d),
      (X.c : realQuadField d)]

/-- The integer quadratic form `q_lat(a, y, c) = -(N₁' a c + N_{K_d / ℚ}(y))`. -/
def kernelQuadLat (d N₁' : ℕ) (X : KernelVec d) : ℤ :=
  -((N₁' : ℤ) * X.a * X.c + realQuadNorm d X.y)

/-- Bilinear polynomial `Q_M(z₁, z₂) = M₀₀ z₁ z₂ + M₀₁ z₁ + M₁₀ z₂ + M₁₁` evaluated at `w₊`. -/
def kernelPolyMatrix (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (M : Matrix (Fin 2) (Fin 2) (realQuadField d))
    (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  let w₁ := realQuadPosPlace d
  let w₂ := realQuadNegPlace d
  let z₁ : ℂ := (z w₁ : ℂ)
  let z₂ : ℂ := (z w₂ : ℂ)
  (realEmb w₁ (M 0 0) : ℂ) * z₁ * z₂ +
    (realEmb w₁ (M 0 1) : ℂ) * z₁ +
    (realEmb w₁ (M 1 0) : ℂ) * z₂ +
    (realEmb w₁ (M 1 1) : ℂ)

/-- Bilinear polynomial `Q_X(z₁, z₂) = kernelPolyMatrix d (kernelMatrix d N f' X) z`. -/
def kernelPoly (d N f' : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (X : KernelVec d) (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  kernelPolyMatrix d (kernelMatrix d N f' X) z

/-- Ramified `d`-genus character `χ_d(a, y, c) ∈ {-1, 0, 1}`: `(N₁' a / d)` if `d ∤ a`, else
`(c / d)` if `√d ∣ y` and `d ∤ c`, else `0`. -/
def kernelGenusChar (d N₁' : ℕ) [Fact d.Prime] (X : KernelVec d) : ℤ :=
  open Classical in
  if ¬ (d : ℤ) ∣ X.a then legendreSym d ((N₁' : ℤ) * X.a)
  else if realQuadSqrtInt d ∣ X.y ∧ ¬ (d : ℤ) ∣ X.c then legendreSym d X.c
  else 0

/-- Combined lattice weight `Φ(X) = w_N(X.c) · χ_d(X)`. -/
def kernelWeight (d : ℕ) [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (X : KernelVec d) : ℂ :=
  kernelLevelWeight 𝔫 ψ X.c * (kernelGenusChar d (kernelCofactor 𝔫 ψ) X : ℂ)

/-- Dasgupta–Kakde's arithmetic subgroup `Γ₀(𝔫)_c = GL₂⁺(F) ∩ g_c K₀(𝔫) g_c⁻¹`. -/
def Gamma0 {F : Type*} [Field F] [NumberField F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  GL2Plus F ⊓ ((K0 𝔫).map (MulAut.conj (componentRep P c)).toMonoidHom).comap diagEmb

/-- Individual summand `z ↦ Φ(X) · Q_X(z)^{-k}` of the Zagier–Kudla kernel `ω_m(z)`. -/
def kernelTerm (d k : ℕ) [Fact d.Prime] [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (X : KernelVec d) (z : HilbertHalfSpace (realQuadField d)) : ℂ :=
  kernelWeight d 𝔫 ψ X *
    (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X z) ^ (-(k : ℤ))

end Lib.HilbertGalois.Rational
