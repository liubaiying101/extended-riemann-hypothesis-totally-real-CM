module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFrame
import Mathlib.Tactic.Lemma

/-!
# Chern-Class Contraction `𝒯_{X/R}(X) → H¹(X, 𝒪_X)` of a Line Bundle (Link 7b)

For a separated scheme `X` over `Spec R` and a sheaf of modules `M` with a frame atlas:

1. `PolAtlas M`: a cover of `X` by opens with affine finite intersections and local frames of `M`.
2. `PolAtlas.chernMap R 𝔄 : PolDer R X →ₗ[R] H¹(X, 𝒪_X)`: `D ↦ [(D(g_{ij}) / g_{ij})]`, the
   contraction of `D` with the first Chern class `c₁(M) ∈ H¹(X, Ω¹_{X/R})`.
3. `PolAtlas.chernMap_eq`: independence of the atlas.
4. `PolAtlas.chernMap_eq_zero_iff`: vanishing iff `(D(g_{ij}) / g_{ij})` is a Čech coboundary.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- A frame atlas of a sheaf of modules `M`: a cover by opens with affine finite intersections,
with local frames of `M`. -/
structure PolAtlas {X : Scheme.{u}} (M : X.Modules) where
  /-- The index type. -/
  ι : Type u
  /-- The cover. -/
  U : ι → X.Opens
  hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)
  hcov : ⨆ i, U i = ⊤
  /-- The local frames. -/
  F : PolFrames M U

namespace PolAtlas

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {M : X.Modules}

/-- The Chern-class contraction `D ↦ [(D(g_{ij}) / g_{ij})] ∈ H¹(X, 𝒪_X)` computed in the
atlas `𝔄`. -/
def chernMap (𝔄 : PolAtlas M) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
    PolDer R X →ₗ[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
  (cechCohomologyLinearEquiv R X 𝔄.U 𝔄.hU 𝔄.hcov 1).toLinearMap ∘ₗ dlogClass R 𝔄.F.cocycle

lemma chernMap_apply (𝔄 : PolAtlas M) (D : PolDer R X) :
    𝔄.chernMap R D =
      cechCohomologyLinearEquiv R X 𝔄.U 𝔄.hU 𝔄.hcov 1 (dlogClass R 𝔄.F.cocycle D) :=
  rfl

/-- The class vanishes iff the cocycle `(D(g_{ij}) / g_{ij})` is a Čech coboundary. -/
lemma chernMap_eq_zero_iff (𝔄 : PolAtlas M) (D : PolDer R X) :
    𝔄.chernMap R D = 0 ↔
      ∃ b : (cechAlgebraComplex 𝔄.U (structureAlgPresheaf R X)).X 0,
        ((cechAlgebraComplex 𝔄.U (structureAlgPresheaf R X)).d 0 1).hom b =
          dlogCochain D 𝔄.F.cocycle := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
  rw [chernMap_apply, LinearEquiv.map_eq_zero_iff, dlogClass_eq_zero_iff]

/-- The refinement of an atlas along `W k ⊆ U (τ k)`. -/
def refine (𝔄 : PolAtlas M) {κ : Type u} (W : κ → X.Opens)
    (hW : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf W)) (hWcov : ⨆ k, W k = ⊤)
    (τ : κ → 𝔄.ι) (hle : ∀ k, W k ≤ 𝔄.U (τ k)) : PolAtlas M where
  ι := κ
  U := W
  hU := hW
  hcov := hWcov
  F := 𝔄.F.comap τ hle

lemma chernMap_refine (𝔄 : PolAtlas M) {κ : Type u} (W : κ → X.Opens)
    (hW : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf W)) (hWcov : ⨆ k, W k = ⊤)
    (τ : κ → 𝔄.ι) (hle : ∀ k, W k ≤ 𝔄.U (τ k)) :
    (𝔄.refine W hW hWcov τ hle).chernMap R = 𝔄.chernMap R := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
  refine LinearMap.ext fun D ↦ ?_
  rw [chernMap_apply, chernMap_apply,
    ← cechCohomologyLinearEquiv_refinement R X 𝔄.U W 𝔄.hU hW 𝔄.hcov hWcov
      (UnitCocycle.refineHom τ hle) 1,
    UnitCocycle.homologyMap_cechComplexMap_dlogClass D 𝔄.F.cocycle τ hle,
    ← PolFrames.cocycle_comap]
  rfl

/-- Two atlases with the same cover give the same map. -/
lemma chernMap_eq_of_frames {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcov : ⨆ i, U i = ⊤)
    (F F' : PolFrames M U) :
    (⟨ι, U, hU, hcov, F⟩ : PolAtlas M).chernMap R =
      (⟨ι, U, hU, hcov, F'⟩ : PolAtlas M).chernMap R := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
  refine LinearMap.ext fun D ↦ ?_
  rw [chernMap_apply, chernMap_apply]
  change cechCohomologyLinearEquiv R X U hU hcov 1 (dlogClass R F.cocycle D) =
    cechCohomologyLinearEquiv R X U hU hcov 1 (dlogClass R F'.cocycle D)
  rw [F.cocycle_eq_twist F', UnitCocycle.dlogClass_twist]

variable [IsSeparated (X ↘ Spec (.of R))]

/-- **Independence of the atlas.** -/
theorem chernMap_eq (𝔄₁ 𝔄₂ : PolAtlas M) : 𝔄₁.chernMap R = 𝔄₂.chernMap R := by
  let U : 𝔄₁.ι × 𝔄₂.ι → X.Opens := fun p ↦ 𝔄₁.U p.1 ⊓ 𝔄₂.U p.2
  have hU := inf_affine_cover R X 𝔄₁.U 𝔄₂.U 𝔄₁.hU 𝔄₂.hU
  have hcov := iSup_inf_cover X 𝔄₁.U 𝔄₂.U 𝔄₁.hcov 𝔄₂.hcov
  rw [← 𝔄₁.chernMap_refine R U hU hcov Prod.fst (fun _ ↦ inf_le_left),
    ← 𝔄₂.chernMap_refine R U hU hcov Prod.snd (fun _ ↦ inf_le_right)]
  exact chernMap_eq_of_frames R U hU hcov _ _

end PolAtlas

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
