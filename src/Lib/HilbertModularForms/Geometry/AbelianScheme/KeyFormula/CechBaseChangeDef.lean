module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechCupChangeBase
import Mathlib.Tactic.Lemma

/-!
# Čech Pullback Base Change and Compatibility with Iterated Cup Product

For a base-change pullback square `H` of `X ↘ Spec R` along any ring homomorphism `R → R'` with
projection `g : Y ⟶ X`:
1. `cechPullbackBaseChange`: the canonical `R'`-linear map
   `R' ⊗[R] H^n(X, 𝒪_X) →ₗ[R'] H^n(Y, 𝒪_Y)` sending `r' ⊗ u` to `r' • exposedCechPullbackHom R g n u`.
2. `cechPullbackBaseChange_iterCupExt`: compatibility of `cechPullbackBaseChange` with the
   iterated exterior cup product `exposedIterCupExt`.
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

/-- `cechPullbackBaseChange` intertwines the base change of `exposedIterCupExt R X` with
`exposedIterCupExt R' Y`. -/
theorem cechPullbackBaseChange_iterCupExt (h2 : IsUnit (2 : R)) (d : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X _ 1
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :=
      cohomologyBaseModule R' Y _ 1
    letI : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) d) :=
      cohomologyBaseModule R' Y _ d
    (cechPullbackBaseChange R R' g H d).comp ((exposedIterCupExt R X h2 d).baseChange R') =
      ((exposedIterCupExt R' Y (by simpa only [map_ofNat] using h2.map (algebraMap R R')) d).comp
        (exteriorPower.map d (cechPullbackBaseChange R R' g H 1))).comp
          (TauCeti.exteriorPower.equivBaseChange R' d).symm.toLinearMap := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X _ 1
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
    cohomologyBaseModule R X _ d
  let : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :=
    cohomologyBaseModule R' Y _ 1
  let : Module R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) d) :=
    cohomologyBaseModule R' Y _ d
  let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) d) :=
    Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (Cohomology (SheafOfModules.unit Y.ringCatSheaf) d) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let L₁ := (cechPullbackBaseChange R R' g H d).comp ((exposedIterCupExt R X h2 d).baseChange R')
  let L₂ := ((exposedIterCupExt R' Y (by simpa only [map_ofNat] using h2.map (algebraMap R R')) d).comp
    (exteriorPower.map d (cechPullbackBaseChange R R' g H 1))).comp
      (TauCeti.exteriorPower.equivBaseChange R' d).symm.toLinearMap
  have h1 : ∀ ω : ⋀[R]^d (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1),
      L₁ (1 ⊗ₜ[R] ω) = L₂ (1 ⊗ₜ[R] ω) := by
    intro ω
    have hmem : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R d
        (M := Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, rfl⟩
      dsimp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearMap.baseChange_tmul, exposedIterCupExt_ιMulti, cechPullbackBaseChange_tmul,
        one_smul, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
        exteriorPower.map_apply_ιMulti, exposedIterCupExt_ιMulti]
      have hpull : @exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
            (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) d
            (exposedIterCupRing R X d x) =
          @exposedIterCupRing R _ Y (overOfBaseChange R R' (Y := Y)) _
            (isSeparatedOfBaseChange R R' (Y := Y)) d
            (fun i ↦ @exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
              (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) 1 (x i)) :=
        @exposedCechPullbackHom_iterCupRing R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
          (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) d x
      rw [hpull, exposedIterCupRing_changeBase (X := Y) R R' (overOfBaseChange R R') inferInstance
        (isSeparatedOfBaseChange R R') inferInstance d]
      congr 1; ext i
      rw [Function.comp_apply, cechPullbackBaseChange_tmul, one_smul]
    · simp only [TensorProduct.tmul_zero, map_zero]
    · intro a b _ _ ha hb
      simp only [TensorProduct.tmul_add, map_add, ha, hb]
    · intro r a _ ha
      rw [TensorProduct.tmul_smul, ← algebraMap_smul R' r ((1 : R') ⊗ₜ[R] a),
        _root_.map_smul, _root_.map_smul, ha]
  apply LinearMap.ext; intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | tmul r' ω =>
    rw [show r' ⊗ₜ[R] ω = r' • ((1 : R') ⊗ₜ[R] ω) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      _root_.map_smul, _root_.map_smul, h1 ω]

end Defs

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
