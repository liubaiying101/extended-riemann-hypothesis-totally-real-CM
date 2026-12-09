module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.RingTheory.Grassmannian.Isotropic
public import TauCeti.RingTheory.Grassmannian.StableLocus
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Grassmannian.Proper

/-!
# Deligne–Pappas Local Model Definition

Defines the Deligne–Pappas local model `DPLocalModel F p` (Deligne–Pappas, *Compositio Math.*
**90**, 1994, §§2–3) for an arbitrary totally real number field `F` of degree `g = [F : ℚ]` and an
arbitrary prime `p` (including `p = 2` and `p ∣ d_F`), inside Tau Ceti's Grassmannian scheme
`Module.Grassmannian.scheme R (A × Module.Dual R A) g`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct NumberField
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- Canonical `R`-bilinear alternating form on `A × A∨`: `((a₁, f₁), (a₂, f₂)) ↦ f₂ a₁ - f₁ a₂`. -/
def canonicalSymplecticForm (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    LinearMap.BilinForm R (A × Module.Dual R A) :=
  LinearMap.mk₂ R (fun x y ↦ y.2 x.1 - x.2 y.1)
    (fun x₁ x₂ y ↦ by simp [sub_add_sub_comm]) (fun r x y ↦ by simp [mul_sub])
    (fun x y₁ y₂ ↦ by simp [sub_add_sub_comm]) (fun r x y ↦ by simp [mul_sub])

/-- Canonical `A`-action on `A × A∨`: `a • (x, f) = (a * x, f ∘ (a * ·))`. -/
def algActionEnd (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    Module.End R (A × Module.Dual R A) where
  toFun x := (a * x.1, x.2.comp (Algebra.lmul R A a))
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by ext <;> simp [Algebra.mul_smul_comm]

/-- Defining ideal of the Deligne–Pappas condition at a Grassmannian point `N`. -/
def dpPointIdeal {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {B : Type u} [CommRing B] [Algebra R B]
    (N : Module.Grassmannian B (B ⊗[R] (A × Module.Dual R A)) g) : Ideal B :=
  N.isotropicLocus (canonicalSymplecticForm R A) ⊔ ⨆ a : A, N.stableLocus (algActionEnd R A a)

/-- Formation of `dpPointIdeal` commutes with arbitrary base change `B →ₐ[R] C`. -/
theorem dpPointIdeal_map {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {g : ℕ}
    {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : B →ₐ[R] C) (N : Module.Grassmannian B (B ⊗[R] (A × Module.Dual R A)) g) :
    dpPointIdeal (Module.Grassmannian.map f N) = Ideal.map f (dpPointIdeal N) := by
  simp only [dpPointIdeal, Ideal.map_sup, Ideal.map_iSup,
    Module.Grassmannian.isotropicLocus_map, Module.Grassmannian.stableLocus_map]

/-- Ideal sheaf on `Gr_g(A × A∨)` cutting out the abstract Deligne–Pappas local model. -/
def dpLocalModelIdeal (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (g : ℕ) :
    (Module.Grassmannian.scheme R (A × Module.Dual R A) g).IdealSheafData :=
  Module.Grassmannian.schemeIdealLocus (dpPointIdeal (R := R) (A := A) (g := g)) dpPointIdeal_map

/-- The abstract Deligne–Pappas local model `dpLocalModel R A g` over `Spec R`. -/
def dpLocalModel (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (g : ℕ) : Scheme.{u} :=
  (dpLocalModelIdeal R A g).subscheme

/-- Structure morphism `dpLocalModel R A g ⟶ Spec R`. -/
def dpLocalModelToSpec (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (g : ℕ) :
    dpLocalModel R A g ⟶ Spec (.of R) :=
  (dpLocalModelIdeal R A g).subschemeι ≫ Module.Grassmannian.toSpec R (A × Module.Dual R A) g

/-- Over a Noetherian base `R`, `dpLocalModelToSpec R A g` is locally of finite presentation. -/
instance locallyOfFinitePresentation_dpLocalModelToSpec (R A : Type u) [CommRing R]
    [IsNoetherianRing R] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Free R A] (g : ℕ) :
    LocallyOfFinitePresentation (dpLocalModelToSpec R A g) := by
  have : Module.Finite R (A × Module.Dual R A) := inferInstance
  have : IsProper (dpLocalModelIdeal R A g).subschemeι := inferInstance
  have : IsProper (Module.Grassmannian.toSpec R (A × Module.Dual R A) g) := inferInstance
  have : LocallyOfFiniteType (dpLocalModelToSpec R A g) :=
    (inferInstance : IsProper ((dpLocalModelIdeal R A g).subschemeι ≫
      Module.Grassmannian.toSpec R (A × Module.Dual R A) g)).toLocallyOfFiniteType
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

abbrev DPLocalModel (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  dpLocalModel ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
abbrev DPLocalModelToSpec (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    DPLocalModel F p ⟶ Spec (.of ℤ_[p]) :=
  dpLocalModelToSpec ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
abbrev DPLocalModelSpecialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  dpLocalModel (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
abbrev DPLocalModelSpecialFiberToSpec (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] : DPLocalModelSpecialFiber F p ⟶ Spec (.of (ZMod p)) :=
  dpLocalModelToSpec (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)

/-- Universal property: a Grassmannian point `N` over `B` factors through `dpLocalModel R A g`
iff `N` is isotropic for `canonicalSymplecticForm R A` and stable under every `a : A`. -/
theorem dpLocalModelIdeal_le_ker_iff {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {g : ℕ} {B : Type u} [CommRing B] [Algebra R B]
    (N : Module.Grassmannian B (B ⊗[R] (A × Module.Dual R A)) g) :
    dpLocalModelIdeal R A g ≤ (Module.Grassmannian.toSchemeHom N).ker ↔
      N.toSubmodule ≤ ((canonicalSymplecticForm R A).baseChange B).orthogonal N.toSubmodule ∧
      ∀ a : A, N.toSubmodule ∈ Module.End.invtSubmodule ((algActionEnd R A a).baseChange B) := by
  rw [dpLocalModelIdeal, Module.Grassmannian.schemeIdealLocus_le_ker_toSchemeHom_iff,
    dpPointIdeal, sup_eq_bot_iff, iSup_eq_bot,
    Module.Grassmannian.isotropicLocus_eq_bot_iff]
  simp_rw [Module.Grassmannian.stableLocus_eq_bot_iff]

/-- For `A` finite and free over `R`, `dpLocalModel R A g` is proper over `Spec R`. -/
theorem isProper_dpLocalModelToSpec (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (g : ℕ) :
    IsProper (dpLocalModelToSpec R A g) := by
  have : Module.Finite R (A × Module.Dual R A) := inferInstance
  have : IsProper (dpLocalModelIdeal R A g).subschemeι := inferInstance
  have : IsProper (Module.Grassmannian.toSpec R (A × Module.Dual R A) g) := inferInstance
  exact inferInstanceAs (IsProper ((dpLocalModelIdeal R A g).subschemeι ≫
    Module.Grassmannian.toSpec R (A × Module.Dual R A) g))

end Lib.HilbertModularForms.Geometry.DelignePappas
