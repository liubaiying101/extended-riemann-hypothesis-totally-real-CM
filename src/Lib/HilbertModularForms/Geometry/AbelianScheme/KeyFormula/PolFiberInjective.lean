module

public import Mathlib.Algebra.DualNumber
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-!
# Field-Fiber Polarization Injectivity `PolFiberInjective` (Link 7b hypothesis)

For an abelian scheme `A → S` and an invertible sheaf `M` on `A`:

1. `translateBySection G y`: translation `G ⟶ G` by a section `y : 𝟙 ⟶ G` of a group object
   `G` in `Over B`.
2. `dualNumberPoint K x`: the composite `Spec K[ε] ⟶ Spec K ⟶ S` for a field point `x`.
3. `PolFiberInjective A M`: for every field point `x : Spec K ⟶ S`, every section `y` of
   `A ×_S Spec K[ε] → Spec K[ε]` which reduces to the zero section modulo `ε` and whose
   translation fixes the isomorphism class of the pullback of `M` to `A ×_S Spec K[ε]` is the
   zero section. Equivalently: the differential of the polarization `φ_M : A_x → A_x^∨` is
   injective on `Lie(A_x)` for every field fiber.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open scoped DualNumber

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Translation `G ⟶ G`, `a ↦ a * y`, by a section `y : 𝟙 ⟶ G` of a group object `G` of
`Over B`, as a morphism of the underlying schemes. -/
def translateBySection {B : Scheme.{0}} (G : Over B) [GrpObj G] (y : 𝟙_ (Over B) ⟶ G) :
    G.left ⟶ G.left :=
  (lift (𝟙 G) (toUnit G ≫ y) ≫ μ[G]).left

/-- The dual-number thickening `Spec K[ε] ⟶ Spec K ⟶ S` of a field point `x : Spec K ⟶ S`. -/
def dualNumberPoint {S : Scheme.{0}} (K : Type) [Field K] (x : Spec (.of K) ⟶ S) :
    Spec (.of K[ε]) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[ε])) ≫ x

/-- **Field-fiber polarization injectivity.** For every field point `x : Spec K ⟶ S` and every
section `y` of `A_ε := A ×_S Spec K[ε]` over `Spec K[ε]` such that

* `y` reduces to the zero section modulo `ε`, and
* the translation `t_y : A_ε ⟶ A_ε` fixes the isomorphism class of the pullback `M_ε` of `M`,

`y` is the zero section of `A_ε`. -/
def PolFiberInjective {S : Scheme.{0}} (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme) :
    Prop :=
  ∀ (K : Type) [Field K] (x : Spec (.of K) ⟶ S)
    (y : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ (A.baseChange (dualNumberPoint K x)).toOver),
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ y.left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
        (A.baseChange (dualNumberPoint K x)).zeroSection →
    Nonempty
      ((Scheme.Modules.pullback
          (translateBySection (A.baseChange (dualNumberPoint K x)).toOver y)).obj
          ((Scheme.Modules.pullback
            (pullback.fst A.toOver.hom (dualNumberPoint K x))).obj M.obj) ≅
        (Scheme.Modules.pullback (pullback.fst A.toOver.hom (dualNumberPoint K x))).obj M.obj) →
    y = η[(A.baseChange (dualNumberPoint K x)).toOver]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
