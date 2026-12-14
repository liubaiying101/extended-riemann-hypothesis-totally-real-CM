module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechCup
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupRing
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import Mathlib.Tactic.Lemma

/-!
# Exposed Cup Products and Čech Pullbacks on `H^*(X, 𝒪_X)`

The committed operations `cohomologyCup`, `iterCupRing`, `cechPullbackHom` transport Čech-level
structure through `cechCohomologyLinearEquiv` (built on a non-exposed TauCeti identification).
This file transports the same Čech-level structure through `exposedCechEquiv`:

1. `cohTwist R X n`: the `R`-linear automorphism `exposedCechEquiv ∘ cechCohomologyLinearEquiv⁻¹`
   of `Hⁿ(X, 𝒪_X)`, and `exposedCechEquiv_eq_cohTwist` (valid for every affine cover).
2. `exposedCohomologyOne`, `exposedCohomologyCup`, `exposedIterCupRing`, `exposedCechPullbackHom`,
   with their explicit Čech-level formulas.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- The `R`-module structure on `Hⁿ(X, 𝒪_X)` for `X` over `Spec R`. -/
abbrev unitCohModule (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))] (n : ℕ) :
    Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
  cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) n

attribute [local instance] unitCohModule

section Twist

variable (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))]

/-- The `R`-linear automorphism of `Hⁿ(X, 𝒪_X)` comparing the committed and the exposed
Čech-to-cohomology identifications on the canonical cover. -/
def cohTwist (n : ℕ) :
    Cohomology (SheafOfModules.unit X.ringCatSheaf) n ≃ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  (cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) n).symm ≪≫ₗ
    exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) n

/-- On every affine cover, the exposed identification is the committed one followed by
`cohTwist`. -/
theorem exposedCechEquiv_eq_cohTwist {ι : Type} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ)
    (x : (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n) :
    exposedCechEquiv R X U hU hcover n x =
      cohTwist R X n (cechCohomologyLinearEquiv R X U hU hcover n x) := by
  let P := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let V := canonCover X
  let W : ι × canonCoverIdx X → X.Opens := fun p ↦ U p.1 ⊓ V p.2
  have hW := inf_affine_cover R X U V hU (canonCover_affine R X)
  have hWcov := iSup_inf_cover X U V hcover (canonCover_iSup X)
  let φ₁ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U := ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let φ₂ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ V := ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let LV := cechCohomologyLinearEquiv R X V (canonCover_affine R X) (canonCover_iSup X) n
  let z := LV.symm (cechCohomologyLinearEquiv R X U hU hcover n x)
  have hz : (HomologicalComplex.homologyMap (cechComplexMap P φ₁) n).hom x =
      (HomologicalComplex.homologyMap (cechComplexMap P φ₂) n).hom z := by
    apply (cechCohomologyLinearEquiv R X W hW hWcov n).injective
    rw [cechCohomologyLinearEquiv_refinement R X U W hU hW hcover hWcov φ₁ n x,
      cechCohomologyLinearEquiv_refinement R X V W (canonCover_affine R X) hW
        (canonCover_iSup X) hWcov φ₂ n z]
    exact (LV.apply_symm_apply _).symm
  rw [← exposedCechEquiv_refinement R X U W hU hW hcover hWcov φ₁ n x, hz,
    exposedCechEquiv_refinement R X V W (canonCover_affine R X) hW (canonCover_iSup X) hWcov φ₂ n z]
  rfl

/-- The exposed unit class `1 ∈ H⁰(X, 𝒪_X)`. -/
def exposedCohomologyOne : Cohomology (SheafOfModules.unit X.ringCatSheaf) 0 :=
  cohTwist R X 0 (cohomologyOne R X)

lemma exposedCohomologyOne_eq :
    exposedCohomologyOne R X =
      exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) 0
        (cechOneHomology (canonCover X) (structureAlgPresheaf R X)) :=
  congrArg (exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) 0)
    (LinearEquiv.symm_apply_apply _ _)

/-- The exposed cup product on `H^*(X, 𝒪_X)`. -/
def exposedCohomologyCup (p q n : ℕ) (h : p + q = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) q) :
    Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  cohTwist R X n (cohomologyCup R X p q n h ((cohTwist R X p).symm u) ((cohTwist R X q).symm v))

lemma exposedCohomologyCup_eq (p q n : ℕ) (h : p + q = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) q) :
    exposedCohomologyCup R X p q n h u v =
      exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) n
        (cechCupHomology (canonCover X) (structureAlgPresheaf R X) p q n h
          ((exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) p).symm u)
          ((exposedCechEquiv R X (canonCover X) (canonCover_affine R X)
            (canonCover_iSup X) q).symm v)) := by
  let L (k : ℕ) := cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X)
    (canonCover_iSup X) k
  let E (k : ℕ) := exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) k
  change E n ((L n).symm (L n (cechCupHomology (canonCover X) (structureAlgPresheaf R X) p q n h
    ((L p).symm (L p ((E p).symm u))) ((L q).symm (L q ((E q).symm v)))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The exposed iterated cup product. -/
def exposedIterCupRing (d : ℕ) (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    Cohomology (SheafOfModules.unit X.ringCatSheaf) d :=
  cohTwist R X d (iterCupRing R X d (fun k ↦ (cohTwist R X 1).symm (x k)))

lemma exposedIterCupRing_zero (x : Fin 0 → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    exposedIterCupRing R X 0 x = exposedCohomologyOne R X :=
  rfl

lemma exposedIterCupRing_succ (d : ℕ)
    (x : Fin (d + 1) → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    exposedIterCupRing R X (d + 1) x =
      exposedCohomologyCup R X d 1 (d + 1) rfl (exposedIterCupRing R X d (x ∘ Fin.castSucc))
        (x (Fin.last d)) := by
  unfold exposedIterCupRing exposedCohomologyCup
  rw [LinearEquiv.symm_apply_apply, iterCupRing]
  rfl

end Twist

section Pullback

variable (R : Type) [CommRing R] {X Y : Scheme.{0}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]

/-- The exposed Čech pullback `Hⁿ(Y, 𝒪_Y) →ₗ[R] Hⁿ(X, 𝒪_X)` along `f : X ⟶ Y` over `Spec R`. -/
def exposedCechPullbackHom (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (n : ℕ) :
    Cohomology (SheafOfModules.unit Y.ringCatSheaf) n →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  (cohTwist R X n).toLinearMap ∘ₗ cechPullbackHom R f n ∘ₗ (cohTwist R Y n).symm.toLinearMap

/-- Explicit Čech-level formula for `exposedCechPullbackHom` on any pair of affine covers. -/
theorem exposedCechPullbackHom_eq (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι γ : Type}
    (U : ι → Y.Opens) (W : γ → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset γ, s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ k, W k = ⊤)
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U i)) (n : ℕ)
    (y : (cechAlgebraComplex U (structureAlgPresheaf R Y)).homology n) :
    exposedCechPullbackHom R f n (exposedCechEquiv R Y U hU hUcov n y) =
      exposedCechEquiv R X W hW hWcov n
        ((HomologicalComplex.homologyMap (cechComplexMap
          (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) φ) n).hom
          ((HomologicalComplex.homologyMap (cechPullbackChain R f U) n).hom y)) := by
  rw [exposedCechEquiv_eq_cohTwist R Y U hU hUcov n y, exposedCechEquiv_eq_cohTwist R X W hW hWcov n]
  change cohTwist R X n (cechPullbackHom R f n ((cohTwist R Y n).symm
    (cohTwist R Y n (cechCohomologyLinearEquiv R Y U hU hUcov n y)))) = _
  rw [LinearEquiv.symm_apply_apply, cechPullbackHom_eq R f U W hU hW hUcov hWcov φ n]
  change cohTwist R X n (cechCohomologyLinearEquiv R X W hW hWcov n
    ((HomologicalComplex.homologyMap (cechComplexMap
      (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) φ) n).hom
      ((HomologicalComplex.homologyMap (cechPullbackChain R f U) n).hom
        ((cechCohomologyLinearEquiv R Y U hU hUcov n).symm
          (cechCohomologyLinearEquiv R Y U hU hUcov n y))))) = _
  rw [LinearEquiv.symm_apply_apply]

lemma exposedCechPullbackHom_iterCupRing (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :
    exposedCechPullbackHom R f d (exposedIterCupRing R Y d x) =
      exposedIterCupRing R X d (fun k ↦ exposedCechPullbackHom R f 1 (x k)) := by
  change cohTwist R X d (cechPullbackHom R f d ((cohTwist R Y d).symm (cohTwist R Y d
      (iterCupRing R Y d (fun k ↦ (cohTwist R Y 1).symm (x k)))))) =
    cohTwist R X d (iterCupRing R X d (fun k ↦ (cohTwist R X 1).symm
      (cohTwist R X 1 (cechPullbackHom R f 1 ((cohTwist R Y 1).symm (x k))))))
  rw [LinearEquiv.symm_apply_apply, cechPullbackHom_iterCupRing]
  simp only [LinearEquiv.symm_apply_apply]

end Pullback

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
