module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# `H⁰(A, 𝒪_A)` for an Abelian Scheme over a Field

Proves `dim_K H⁰(A, 𝒪_A) = 1` for any abelian scheme `A` over `Spec K` via
`Smooth.geometricallyIntegral` and `baseRingToGlobalSections_bijective_of_geometricallyIntegral`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private abbrev unitSheaf (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- For an abelian scheme `A` over `Spec K`, `H⁰(A, 𝒪_A)` is 1-dimensional over `K`. -/
theorem finrank_cohomology_zero_abelian_field (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
      cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
    Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) = 1 := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : Module K (Cohomology (unitSheaf A.toScheme) 0) :=
    cohomologyBaseModule K A.toScheme (unitSheaf A.toScheme) 0
  have : Smooth (A.toScheme ↘ Spec (.of K)) := A.smooth
  have : GeometricallyConnected (A.toScheme ↘ Spec (.of K)) := A.geometricallyConnected
  have : UniversallyClosed (A.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (UniversallyClosed A.toOver.hom)
  have : GeometricallyIntegral (A.toScheme ↘ Spec (.of K)) := Smooth.geometricallyIntegral _
  have hbij := A.toScheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral K
  let _ : Algebra K Γ(A.toScheme, ⊤) :=
    ((A.toScheme.baseRingToStructurePresheaf K).app (Opposite.op ⊤)).hom.toAlgebra
  have htop : ∀ r : K, algebraMap K Γ(A.toScheme, ⊤) r = baseRingToGlobalSections K A.toScheme r :=
    fun r ↦ congrArg (fun φ : CommRingCat.of K ⟶ _ ↦ φ.hom r)
      (Scheme.baseRingToStructurePresheaf_app_top K A.toScheme)
  let eΓ : K ≃ₗ[K] Γ(A.toScheme, ⊤) :=
    LinearEquiv.ofBijective (Algebra.linearMap K Γ(A.toScheme, ⊤))
      (by convert hbij using 1; ext r; exact htop r)
  let e0 : Cohomology (unitSheaf A.toScheme) 0 ≃ₗ[K] Γ(A.toScheme, ⊤) :=
    (cohomologyZeroBaseLinearEquiv K A.toScheme (unitSheaf A.toScheme)).trans
      (structureSheafSectionsBaseLinearEquiv K A.toScheme)
  exact (e0.trans eΓ.symm).finrank_eq.trans (Module.finrank_self K)

end Lib.HilbertModularForms.Geometry.Crystalline
