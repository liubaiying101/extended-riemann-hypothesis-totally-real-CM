module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolChernPullback

/-!
# The Exposed Chern Contraction `exposedPolChern` (Link 7b)

The Chern-class contraction `D ↦ D ⌟ c₁(M) ∈ H¹(X, 𝒪_X)` read through the exposed
Čech-to-cohomology identification `exposedCechEquiv`:

1. `exposedPolChern R X M := cohTwist R X 1 ∘ polChern R X M`.
2. `exposedPolChern_eq`: it is `exposedCechEquiv` of the class of the `dlog` cocycle in any atlas.
3. `exposedPolChern_eq_zero_iff`: it vanishes iff the `dlog` cocycle is a Čech coboundary.
4. `exposedCechPullbackHom_exposedPolChern`: pullback compatibility along affine morphisms.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.SheafOfModules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

attribute [local instance] unitCohModule

section Exposed

variable (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))] (M : X.Modules) [isInvertible X M]

/-- The Chern-class contraction `D ↦ D ⌟ c₁(M) ∈ H¹(X, 𝒪_X)` through the exposed
Čech-to-cohomology identification. -/
def exposedPolChern :
    PolDer R X →ₗ[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 :=
  (cohTwist R X 1).toLinearMap ∘ₗ polChern R X M

variable {X M}

/-- `exposedPolChern` is `exposedCechEquiv` of the `dlog` class in any frame atlas. -/
theorem exposedPolChern_eq (𝔄 : PolAtlas M) (D : PolDer R X) :
    exposedPolChern R X M D =
      exposedCechEquiv R X 𝔄.U 𝔄.hU 𝔄.hcov 1 (dlogClass R 𝔄.F.cocycle D) := by
  rw [exposedCechEquiv_eq_cohTwist]
  change cohTwist R X 1 (polChern R X M D) = _
  rw [polChern_eq_chernMap R 𝔄]
  rfl

/-- `exposedPolChern R X M D = 0` iff the cocycle `(D(g_{ij}) / g_{ij})` of any frame atlas is a
Čech coboundary. -/
theorem exposedPolChern_eq_zero_iff (𝔄 : PolAtlas M) (D : PolDer R X) :
    exposedPolChern R X M D = 0 ↔
      ∃ b : (cechAlgebraComplex 𝔄.U (structureAlgPresheaf R X)).X 0,
        ((cechAlgebraComplex 𝔄.U (structureAlgPresheaf R X)).d 0 1).hom b =
          dlogCochain D 𝔄.F.cocycle := by
  rw [exposedPolChern_eq R 𝔄, LinearEquiv.map_eq_zero_iff, dlogClass_eq_zero_iff]

end Exposed

section Pullback

variable (R : Type) [CommRing R] {X Y : Scheme.{0}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
  [IsSeparated (Y ↘ Spec (.of R))]

/-- Pullback compatibility of the exposed Chern contraction along an affine morphism. -/
theorem exposedCechPullbackHom_exposedPolChern (f : Y ⟶ X) [f.IsOver (Spec (.of R))]
    [IsAffineHom f] (M : X.Modules) [isInvertible X M] (D : PolDer R X) (D' : PolDer R Y)
    (hD : PolDer.IsRelated f D D') :
    exposedCechPullbackHom R f 1 (exposedPolChern R X M D) =
      exposedPolChern R Y ((Scheme.Modules.pullback f).obj M) D' := by
  change cohTwist R Y 1 (cechPullbackHom R f 1 ((cohTwist R X 1).symm
    (cohTwist R X 1 (polChern R X M D)))) = cohTwist R Y 1 (polChern R Y _ D')
  rw [LinearEquiv.symm_apply_apply, cechPullbackHom_polChern R f M D D' hD]

end Pullback

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
