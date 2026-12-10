module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenScheme
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Lib.HilbertModularForms.Geometry.Classical.X1.ConnectedSpecialFiber
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneSpecialFiber
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenMaps
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothGlobal
import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.RingTheory.Coherent.Basic

/-!
# Connectedness and Integrality of the Special Fiber `X₁(M')_k` (`M' ≥ 5`, odd)

Proves `finite_cohomology_xOneGen`, `connectedSpace_xOneGen_specialFiber`,
`smooth_xOneGen_specialFiber`, `isIntegral_xOneGen_specialFiber`, and
`isIntegral_and_geometricallyIntegral_xOneGen_specialFiber_of_section`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section SpecialFiberGen

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]
variable (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))

/-- `Hⁿ(xOneGen O hM'4 hM', 𝒪)` is finitely generated over `O` for every `n : ℕ`. -/
theorem finite_cohomology_xOneGen (n : ℕ) :
    Module.Finite O (Cohomology (𝟙_ (xOneGen O hM'4 hM').Modules) n) := by
  let π := xOneGenToProjLine O hM'4 hM'
  have _ : π.IsOver (Spec (.of O)) := ⟨xOneGenToProjLine_over O hM'4 hM'⟩
  have _ : IsFinite π := isFinite_xOneGenToProjLine O hM'4 hM'
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule O (Fin 2 → O)
  let U : Fin 2 → (projectiveLine O).Opens := fun i ↦ Proj.basicOpen 𝒜 (projectiveLine.coord O i)
  have hU : ∀ s : Finset (Fin 2), s.Nonempty → IsAffineOpen (s.inf U) := by
    intro s hs
    have hcases : (0 ∈ s ∧ 1 ∉ s) ∨ (1 ∈ s ∧ 0 ∉ s) ∨ (0 ∈ s ∧ 1 ∈ s) := by
      rcases hs with ⟨i, hi⟩
      fin_cases i
      · by_cases h1 : 1 ∈ s <;> [exact Or.inr (Or.inr ⟨hi, h1⟩); exact Or.inl ⟨hi, h1⟩]
      · by_cases h0 : 0 ∈ s <;> [exact Or.inr (Or.inr ⟨h0, hi⟩); exact Or.inr (Or.inl ⟨hi, h0⟩)]
    rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
    · have hs_eq : s = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq, Finset.inf_singleton]
      exact projectiveLine.isAffineOpen_basicOpen_coord O 0
    · have hs_eq : s = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq, Finset.inf_singleton]
      exact projectiveLine.isAffineOpen_basicOpen_coord O 1
    · have hs_eq : s = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hs_eq, Finset.inf_insert, Finset.inf_singleton, ← Proj.basicOpen_mul]
      exact Proj.isAffineOpen_basicOpen 𝒜 (projectiveLine.coord O 0 * projectiveLine.coord O 1)
        (by simpa using projectiveLine.coord_pow_mul_coord_pow_mem O (a := 1) (b := 1) rfl)
        (by decide)
  obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_pushforward_of_isFinite O π U hU
    (projectiveLine.iSup_basicOpen_coord_eq_top O) (𝟙_ (xOneGen O hM'4 hM').Modules) n
  let N := (Scheme.Modules.pushforward π).obj (𝟙_ (xOneGen O hM'4 hM').Modules)
  have _ : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward _ π
  have _ : N.IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_pushforward_of_isFinite π (𝟙_ _)
  have _ : N.IsFiniteType := Scheme.Modules.isFiniteType_of_isFinitePresentation N
  have _ : Module.Finite O (Cohomology N n) := finite_cohomology_of_isProjectiveOver O N n
  exact Module.Finite.equiv e.symm

/-- The special fiber `(xOneGen O hM'4 hM')_k := xOneGen ×_O Spec (ResidueField O)`. -/
abbrev xOneGen_specialFiber := specialFiber O (xOneGen O hM'4 hM' ↘ Spec (.of O))

/-- `xOneGen_specialFiber` is connected over any complete DVR `O`. -/
theorem connectedSpace_xOneGen_specialFiber [IsAdicComplete (maximalIdeal O) O] :
    ConnectedSpace (xOneGen_specialFiber O hM'4 hM').left := by
  have _ : IsDominant (xOneGen O hM'4 hM' ↘ Spec (.of O)) := isDominant_xOneGen O hM'4 hM'
  have _ : IsProper (xOneGen O hM'4 hM' ↘ Spec (.of O)) := isProper_xOneGen O hM'4 hM'
  have _ : CompactSpace (xOneGen O hM'4 hM') := inferInstance
  have _ : IsSeparated (terminal.from (xOneGen O hM'4 hM')) := by
    have : IsSeparated ((xOneGen O hM'4 hM' ↘ Spec (.of O)) ≫ terminal.from (Spec (.of O))) :=
      inferInstance
    rwa [Subsingleton.elim ((xOneGen O hM'4 hM' ↘ Spec (.of O)) ≫ terminal.from (Spec (.of O)))
      (terminal.from (xOneGen O hM'4 hM'))] at this
  have hlift := exists_idempotent_lift_of_finite_cohomology_completeDVR O
    (xOneGen O hM'4 hM' ↘ Spec (.of O))
    (flat_stalk_of_isIntegral_isDominant_dvr (xOneGen O hM'4 hM' ↘ Spec (.of O)))
    (finite_cohomology_xOneGen O hM'4 hM')
  have _ : IsDomain Γ(xOneGen O hM'4 hM', ⊤) := inferInstance
  exact connectedSpace_specialFiber_of_idempotent_lift O (xOneGen O hM'4 hM' ↘ Spec (.of O)) hlift

/-- `xOneGen_specialFiber ⟶ Spec k` is smooth. -/
theorem smooth_xOneGen_specialFiber (hM'5 : 5 ≤ M') :
    Smooth (xOneGen_specialFiber O hM'4 hM').hom := by
  have _ := smooth_xOneGen O hM'4 hM' hM'5
  exact MorphismProperty.of_isPullback (isPullback_specialFiber O (xOneGen O hM'4 hM' ↘ Spec (.of O)))
    inferInstance

/-- `xOneGen_specialFiber` is integral over any complete DVR `O`. -/
theorem isIntegral_xOneGen_specialFiber [IsAdicComplete (maximalIdeal O) O] (hM'5 : 5 ≤ M') :
    AlgebraicGeometry.IsIntegral (xOneGen_specialFiber O hM'4 hM').left := by
  have _ : ConnectedSpace (xOneGen_specialFiber O hM'4 hM').left :=
    connectedSpace_xOneGen_specialFiber O hM'4 hM'
  have _ : Smooth (xOneGen_specialFiber O hM'4 hM').hom :=
    smooth_xOneGen_specialFiber O hM'4 hM' hM'5
  have _ : IsLocallyNoetherian (xOneGen_specialFiber O hM'4 hM').left :=
    LocallyOfFiniteType.isLocallyNoetherian (xOneGen_specialFiber O hM'4 hM').hom
  have _ : ∀ z : (xOneGen_specialFiber O hM'4 hM').left,
      IsRegularLocalRing ((xOneGen_specialFiber O hM'4 hM').left.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (xOneGen_specialFiber O hM'4 hM').hom
  exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk
    (xOneGen_specialFiber O hM'4 hM').left

/-- Any `k`-rational section of `xOneGen_specialFiber` yields `GeometricallyIntegral` and
`IsIntegral` over every field extension `K / k` (including `𝔽̄₂`). -/
theorem isIntegral_and_geometricallyIntegral_xOneGen_specialFiber_of_section
    [IsAdicComplete (maximalIdeal O) O] (hM'5 : 5 ≤ M')
    (s : Spec (.of (ResidueField O)) ⟶ (xOneGen_specialFiber O hM'4 hM').left)
    (hs : s ≫ (xOneGen_specialFiber O hM'4 hM').hom = 𝟙 _) :
    ConnectedSpace (xOneGen_specialFiber O hM'4 hM').left ∧
      AlgebraicGeometry.IsIntegral (xOneGen_specialFiber O hM'4 hM').left ∧
      GeometricallyIntegral (xOneGen_specialFiber O hM'4 hM').hom ∧
      (∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ Spec (.of (ResidueField O))),
        AlgebraicGeometry.IsIntegral (pullback (xOneGen_specialFiber O hM'4 hM').hom g) ∧
        IrreducibleSpace ↥(pullback (xOneGen_specialFiber O hM'4 hM').hom g)) := by
  have hconn := connectedSpace_xOneGen_specialFiber O hM'4 hM'
  have hint := isIntegral_xOneGen_specialFiber O hM'4 hM' hM'5
  have _ := smooth_xOneGen_specialFiber O hM'4 hM' hM'5
  have hgi := TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section hs
  refine ⟨hconn, hint, hgi, fun K _ g ↦ ?_⟩
  have hk := GeometricallyIntegral.geometrically_isIntegral _ _ _
    (IsPullback.of_hasPullback (xOneGen_specialFiber O hM'4 hM').hom g)
  exact ⟨hk, inferInstanceAs (IrreducibleSpace ↥(pullback (xOneGen_specialFiber O hM'4 hM').hom g))⟩

end SpecialFiberGen

end Lib.HilbertModularForms.Geometry.Classical.X1
