module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
import Mathlib.Tactic.Lemma

/-!
# Čech Pullback Base Change

For a base-change pullback square `H` of `X ↘ Spec R` along any ring homomorphism `R → R'` with
projection `g : Y ⟶ X`:
`cechPullbackBaseChange` is the canonical `R'`-linear map
`R' ⊗[R] H^n(X, 𝒪_X) →ₗ[R'] H^n(Y, 𝒪_Y)` sending `r' ⊗ u` to `r' • exposedCechPullbackHom R g n u`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section Defs

variable (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
  {X Y : Scheme.{0}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
  [CompactSpace X] [CompactSpace Y]
  [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R'))]
  (g : Y ⟶ X)
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

abbrev overOfBaseChange : Y.Over (Spec (.of R)) :=
  ⟨(Y ↘ Spec (.of R')) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))⟩

include H in
omit [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
    [IsSeparated (Y ↘ Spec (.of R'))] in
lemma isOverOfBaseChange :
    @Scheme.Hom.IsOver Y X g (Spec (.of R)) (overOfBaseChange R R' (Y := Y)) ‹_› :=
  let _ : Y.Over (Spec (.of R)) := overOfBaseChange R R' (Y := Y)
  ⟨by change g ≫ (X ↘ Spec (.of R)) = (Y ↘ Spec (.of R')) ≫ _; exact H.w⟩

omit [CompactSpace Y] in
lemma isSeparatedOfBaseChange :
    @IsSeparated Y (Spec (.of R)) (overOfBaseChange R R' (Y := Y)).hom := by
  change IsSeparated ((Y ↘ Spec (.of R')) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
  infer_instance

omit [CompactSpace Y] [IsSeparated (Y ↘ Spec (.of R'))] in
lemma baseRingToGlobalSections_baseChange (r : R) :
    @baseRingToGlobalSections R _ Y (overOfBaseChange R R' (Y := Y)) r =
      baseRingToGlobalSections R' Y (algebraMap R R' r) := by
  have hL : @baseRingToGlobalSections R _ Y (overOfBaseChange R R' (Y := Y)) r =
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        ((Y ↘ Spec (.of R')) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))).appTop).hom r :=
    @baseRingToGlobalSections_apply R _ Y (overOfBaseChange R R' (Y := Y)) r
  have hR : baseRingToGlobalSections R' Y (algebraMap R R' r) =
      ((Scheme.ΓSpecIso (.of R')).inv ≫ (Y ↘ Spec (.of R')).appTop).hom (algebraMap R R' r) :=
    baseRingToGlobalSections_apply R' Y (algebraMap R R' r)
  rw [hL, hR, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

omit [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
    [IsSeparated (Y ↘ Spec (.of R'))] in
lemma exposedCechPullbackHom_baseChange_smul_aux (n : ℕ) (r : R)
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R'))]
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
      cohomologyBaseModule R X _ n
    letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
      cohomologyBaseModule R' Y _ n
    (@exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
        (isSeparatedOfBaseChange R R') _ g (isOverOfBaseChange R R' g H) n) (r • u) =
      (algebraMap R R' r) •
        (@exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
          (isSeparatedOfBaseChange R R') _ g (isOverOfBaseChange R R' g H) n) u := by
  let _ : Y.Over (Spec (.of R)) := overOfBaseChange R R' (Y := Y)
  have _ : IsSeparated (Y ↘ Spec (.of R)) := isSeparatedOfBaseChange R R'
  have _ : g.IsOver (Spec (.of R)) := isOverOfBaseChange R R' g H
  let _ : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
    cohomologyBaseModule R X _ n
  let _ : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    cohomologyBaseModule R Y _ n
  have h1 := (exposedCechPullbackHom R g n).map_smul r u
  have hL := @base_smul_cohomology R _ Y (overOfBaseChange R R' (Y := Y))
    (SheafOfModules.unit Y.ringCatSheaf) n r (exposedCechPullbackHom R g n u)
  let _ : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    cohomologyBaseModule R' Y _ n
  have hR := base_smul_cohomology R' Y (SheafOfModules.unit Y.ringCatSheaf) n
    (algebraMap R R' r) (exposedCechPullbackHom R g n u)
  rw [h1, hL, baseRingToGlobalSections_baseChange R R' r, ← hR]

/-- The `R`-linear Čech pullback `H^n(X, 𝒪_X) →ₗ[R] H^n(Y, 𝒪_Y)` for a base change `R → R'`. -/
def cechPullbackToBaseChange (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
      cohomologyBaseModule R X _ n
    letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
      cohomologyBaseModule R' Y _ n
    letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
      Module.compHom _ (algebraMap R R')
    Cohomology (SheafOfModules.unit X.ringCatSheaf) n →ₗ[R]
      Cohomology (SheafOfModules.unit Y.ringCatSheaf) n :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
    cohomologyBaseModule R X _ n
  letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    cohomologyBaseModule R' Y _ n
  letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    Module.compHom _ (algebraMap R R')
  { toFun := fun u ↦ @exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
      (isSeparatedOfBaseChange R R') _ g (isOverOfBaseChange R R' g H) n u
    map_add' := (@exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
      (isSeparatedOfBaseChange R R') _ g (isOverOfBaseChange R R' g H) n).map_add'
    map_smul' := fun r u ↦ exposedCechPullbackHom_baseChange_smul_aux R R' g H n r u }

/-- The canonical `R'`-linear base-change map
`R' ⊗[R] H^n(X, 𝒪_X) →ₗ[R'] H^n(Y, 𝒪_Y)` sending `r' ⊗ u ↦ r' • exposedCechPullbackHom R g n u`. -/
def cechPullbackBaseChange (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
      cohomologyBaseModule R X _ n
    letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
      cohomologyBaseModule R' Y _ n
    R' ⊗[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) n →ₗ[R']
      Cohomology (SheafOfModules.unit Y.ringCatSheaf) n :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
    cohomologyBaseModule R X _ n
  letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    cohomologyBaseModule R' Y _ n
  letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    Module.compHom _ (algebraMap R R')
  haveI : IsScalarTower R R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange R' (cechPullbackToBaseChange R R' g H n)

@[simp]
lemma cechPullbackBaseChange_tmul (n : ℕ) (r' : R')
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
      cohomologyBaseModule R X _ n
    letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) :=
      cohomologyBaseModule R' Y _ n
    cechPullbackBaseChange R R' g H n (r' ⊗ₜ[R] u) =
      r' • (@exposedCechPullbackHom R _ Y X (overOfBaseChange R R') _ _ _
        (isSeparatedOfBaseChange R R') _ g (isOverOfBaseChange R R' g H) n u) :=
  rfl

end Defs

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
