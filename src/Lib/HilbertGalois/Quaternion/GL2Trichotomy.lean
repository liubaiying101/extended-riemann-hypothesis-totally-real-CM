module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.HyperbolicVanishing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Trichotomy of `GL₂⁺(F)` and predicate-restricted Poincaré Bergman kernel

* `gl2Plus_trichotomy`: every `γ ∈ GL₂⁺(F)` is central/parabolic, hyperbolic at some real place,
  or totally imaginary elliptic.
* `IsMixedOrIrredHyp`: hyperbolic at some real place, but not `F`-split hyperbolic.
* `bergmanPoincareKernelOn`: diagonal Poincaré Bergman kernel restricted to a predicate on `GL₂(F)`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every `γ ∈ GL₂⁺(F)` is either central/parabolic (`OddDetVanishing`), hyperbolic at some real
place (`HyperbolicVanishing`), or totally imaginary elliptic (`IsTotallyImaginaryElliptic`). -/
theorem gl2Plus_trichotomy {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    IsCentralOrParabolic γ ∨ (∃ τ : InfinitePlace F, IsHyperbolicAtPlace γ τ) ∨
      IsTotallyImaginaryElliptic γ := by
  let _ := hγ
  let A : Matrix (Fin 2) (Fin 2) F := γ
  let t : F := Matrix.trace A
  let d : F := (γ.det : F)
  by_cases hΔ : t ^ 2 - 4 * d = 0
  · refine Or.inl ⟨t / 2, ?_⟩
    have hdet : A.det = (t / 2) ^ 2 := by
      change d = (t / 2) ^ 2
      have h2 : (2 : F) ≠ 0 := two_ne_zero
      linear_combination -hΔ / 4
    have h2t : 2 * Polynomial.C (t / 2) = Polynomial.C t := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [Matrix.charpoly_fin_two, sub_sq, hdet, Polynomial.C_pow]
    change Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C (t / 2) ^ 2 =
      Polynomial.X ^ 2 - 2 * Polynomial.X * Polynomial.C (t / 2) + Polynomial.C (t / 2) ^ 2
    rw [mul_comm (2 * Polynomial.X) (Polynomial.C (t / 2)), ← mul_assoc,
      mul_comm (Polynomial.C (t / 2)) 2, h2t, mul_comm (Polynomial.C t) Polynomial.X]
  · right
    by_cases hhyp : ∃ τ : InfinitePlace F, IsHyperbolicAtPlace γ τ
    · exact Or.inl hhyp
    · right
      intro τ
      push Not at hhyp
      have hne : realEmb τ (t ^ 2 - 4 * d) ≠ 0 := by
        simpa [map_zero] using (realEmb τ).injective.ne hΔ
      simp only [map_sub, map_pow, map_mul, map_ofNat] at hne
      exact lt_of_le_of_ne (not_lt.mp (hhyp τ)) (sub_ne_zero.mp hne)

/-- Elements of `GL₂(F)` that are hyperbolic at some real place, but not `F`-split hyperbolic
(i.e. irreducible real-quadratic or mixed real-complex quadratic orbits). -/
def IsMixedOrIrredHyp (γ : GL (Fin 2) F) : Prop :=
  (∃ τ : InfinitePlace F, IsHyperbolicAtPlace γ τ) ∧ ¬ IsHyperbolicGL2 γ

/-- Diagonal Poincaré Bergman kernel restricted to elements `γ ∈ GL₂⁺(F)` satisfying `pred`. -/
def bergmanPoincareKernelOn (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (pred : GL (Fin 2) F → Prop)
    (c : NarrowClassGroup F) (z : HilbertHalfSpace F) : ℂ :=
  ∑' γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F),
    if pred γ.out.1 then
      φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
        bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z)
    else 0

end Lib.HilbertGalois
