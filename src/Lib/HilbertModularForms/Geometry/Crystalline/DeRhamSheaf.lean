module

public import Mathlib.Algebra.Homology.Additive
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.RingTheory.DeRham.BaseChange

/-!
# Affine-Open Algebraic de Rham Complex on Schemes over `Spec R`

Connects TauCeti's affine de Rham complex `TauCeti.DeRham.complex R Γ(X, U)` on affine opens
`U` of a scheme `X` over `Spec R` with concrete restriction maps `affineDeRhamRestriction`,
concrete pullback maps `affineDeRhamPullback` along morphisms `f : X ⟶ Y` over `Spec R`,
and arbitrary base change `nonempty_affineDeRham_baseChange_iso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.DeRham

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Canonical `R`-algebra structure on sections `Γ(X, U)` of `U : X.Opens` over `Spec (.of R)`. -/
@[instance_reducible]
def sectionsAlgebraOver (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.Opens) : Algebra R Γ(X, U) :=
  ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra

/-- The algebraic de Rham complex `Ω•_{Γ(X, U)/R}` on an open `U` of `X` over `Spec R`. -/
def affineDeRhamComplex (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (U : X.Opens) : CochainComplex (ModuleCat.{u} R) ℕ :=
  letI := sectionsAlgebraOver R X U
  TauCeti.DeRham.complex R Γ(X, U)

/-- Restriction `Γ(X, U) →ₐ[R] Γ(X, V)` for `V ≤ U` as an `R`-algebra homomorphism. -/
def sectionsResAlgHom (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {U V : X.Opens} (h : V ≤ U) :
    letI := sectionsAlgebraOver R X U
    letI := sectionsAlgebraOver R X V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  letI := sectionsAlgebraOver R X U
  letI := sectionsAlgebraOver R X V
  { toRingHom := (X.presheaf.map (homOfLE h).op).hom
    commutes' := fun r ↦ congrArg (fun φ : CommRingCat.of R ⟶ _ ↦ φ.hom r)
      ((X.baseRingToStructurePresheaf R).naturality (homOfLE h).op).symm }

/-- Pullback `Γ(Y, V) →ₐ[R] Γ(X, U)` along `f : X ⟶ Y` over `Spec R` for `U ≤ f ⁻¹ᵁ V`. -/
def sectionsPullbackAlgHom (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {V : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V) :
    letI := sectionsAlgebraOver R Y V
    letI := sectionsAlgebraOver R X U
    Γ(Y, V) →ₐ[R] Γ(X, U) :=
  letI := sectionsAlgebraOver R Y V
  letI := sectionsAlgebraOver R X U
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U h).hom.toAlgebra
  have hst := AlgebraicGeometry.Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE
    R f V U h
  { toRingHom := (f.appLE V U h).hom
    commutes' := fun r ↦ by
      change (f.appLE V U h).hom (algebraMap R Γ(Y, V) r) = algebraMap R Γ(X, U) r
      exact (hst.algebraMap_apply R Γ(Y, V) Γ(X, U) r).symm }

/-- Functorial restriction morphism on affine de Rham complexes for `V ≤ U`. -/
def affineDeRhamRestriction (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {U V : X.Opens} (h : V ≤ U) :
    affineDeRhamComplex R X U ⟶ affineDeRhamComplex R X V :=
  letI := sectionsAlgebraOver R X U
  letI := sectionsAlgebraOver R X V
  TauCeti.DeRham.complexMap (sectionsResAlgHom R X h)

/-- Concrete pullback morphism on affine de Rham complexes along `f : X ⟶ Y` over `Spec R`. -/
def affineDeRhamPullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {V : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V) :
    affineDeRhamComplex R Y V ⟶ affineDeRhamComplex R X U :=
  letI := sectionsAlgebraOver R Y V
  letI := sectionsAlgebraOver R X U
  TauCeti.DeRham.complexMap (sectionsPullbackAlgHom R f h)

@[simp]
theorem affineDeRhamRestriction_id (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (U : X.Opens) :
    affineDeRhamRestriction R X (le_refl U) = 𝟙 (affineDeRhamComplex R X U) := by
  let := sectionsAlgebraOver R X U
  have h : sectionsResAlgHom R X (le_refl U) = AlgHom.id R Γ(X, U) := by
    ext x
    change (X.presheaf.map (homOfLE (le_refl U)).op).hom x = x
    rw [show (homOfLE (le_refl U)).op = 𝟙 _ from rfl, X.presheaf.map_id]
    rfl
  simp [affineDeRhamRestriction, affineDeRhamComplex, h]

theorem affineDeRhamRestriction_comp (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) :
    affineDeRhamRestriction R X (h₂.trans h₁) =
      affineDeRhamRestriction R X h₁ ≫ affineDeRhamRestriction R X h₂ := by
  let := sectionsAlgebraOver R X U
  let := sectionsAlgebraOver R X V
  let := sectionsAlgebraOver R X W
  have h : sectionsResAlgHom R X (h₂.trans h₁) =
      (sectionsResAlgHom R X h₂).comp (sectionsResAlgHom R X h₁) := by
    ext x
    change (X.presheaf.map (homOfLE (h₂.trans h₁)).op).hom x =
      (X.presheaf.map (homOfLE h₁).op ≫ X.presheaf.map (homOfLE h₂).op).hom x
    rw [← Functor.map_comp]
    rfl
  simp [affineDeRhamRestriction, h]
  rfl

theorem affineDeRhamPullback_id (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (U : X.Opens) :
    affineDeRhamPullback R (𝟙 X) (le_refl U) = 𝟙 (affineDeRhamComplex R X U) := by
  let := sectionsAlgebraOver R X U
  have h : sectionsPullbackAlgHom R (𝟙 X) (le_refl U) = AlgHom.id R Γ(X, U) := by
    ext x
    change (𝟙 Γ(X, U) ≫ X.presheaf.map (𝟙 (op U))).hom x = x
    rw [X.presheaf.map_id, Category.comp_id]
    rfl
  simp [affineDeRhamPullback, affineDeRhamComplex, h]

theorem affineDeRhamPullback_comp (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (g : Y ⟶ Z) [g.IsOver (Spec (.of R))]
    {W : Z.Opens} {V : Y.Opens} {U : X.Opens} (h₁ : V ≤ g ⁻¹ᵁ W) (h₂ : U ≤ f ⁻¹ᵁ V)
    (h₁₂ : U ≤ (f ≫ g) ⁻¹ᵁ W) :
    affineDeRhamPullback R (f ≫ g) h₁₂ =
      affineDeRhamPullback R g h₁ ≫ affineDeRhamPullback R f h₂ := by
  let := sectionsAlgebraOver R Z W
  let := sectionsAlgebraOver R Y V
  let := sectionsAlgebraOver R X U
  have h : sectionsPullbackAlgHom R (f ≫ g) h₁₂ =
      (sectionsPullbackAlgHom R f h₂).comp (sectionsPullbackAlgHom R g h₁) := by
    ext x
    change (Scheme.Hom.appLE (f ≫ g) W U h₁₂).hom x = (g.appLE W V h₁ ≫ f.appLE V U h₂).hom x
    rw [Scheme.Hom.appLE_comp_appLE]
  simp [affineDeRhamPullback, h]
  rfl

/-- Arbitrary base change of the affine de Rham complex on an affine open `U`:
`R' ⊗[R] Ω•_{Γ(X, U)/R} ≅ Ω•_{Γ(Y, g⁻¹ U)/R'}` for `Y = X ×_{Spec R} Spec R'`. -/
theorem nonempty_affineDeRham_baseChange_iso (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (U : X.Opens) (hU : IsAffineOpen U) :
    Nonempty (((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        _).obj (affineDeRhamComplex R X U) ≅
      affineDeRhamComplex R' Y (g ⁻¹ᵁ U)) := by
  let : Algebra R Γ(X, U) := sectionsAlgebraOver R X U
  let : Algebra R' Γ(Y, g ⁻¹ᵁ U) := sectionsAlgebraOver R' Y (g ⁻¹ᵁ U)
  let : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let : Algebra R Γ(Y, g ⁻¹ᵁ U) := ((g.app U).hom.comp (algebraMap R Γ(X, U))).toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' Γ(Y, g ⁻¹ᵁ U) :=
    AlgebraicGeometry.Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U H.toCommSq
  have : Algebra.IsPushout R R' Γ(X, U) Γ(Y, g ⁻¹ᵁ U) :=
    AlgebraicGeometry.Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU
  exact ⟨TauCeti.DeRham.complexBaseChangeIso R R' Γ(X, U) Γ(Y, g ⁻¹ᵁ U)⟩

end Lib.HilbertModularForms.Geometry.Crystalline
