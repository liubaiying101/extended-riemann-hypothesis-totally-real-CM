module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.RegularLocalRing.GRing
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyInt
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Lib.HilbertModularForms.Geometry.Engine.SpecialFiberConnectedBridge
import Lib.HilbertModularForms.Geometry.Engine.TateCuspFormalChart
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# G-Ring Stalks, Analytical Normality, and Normality Gluing for Compactified Models

Connects `GRingMvPolyInt`, `AnalyticallyNormalOfGRing`, `SpecialFiberConnectedBridge`, and
`TateCuspFormalChart`:
1. `isGRing_stalk_of_locallyOfFiniteType_of_isLocalization_finiteType_int`: every stalk of a
   scheme locally of finite type over `Spec R` (where `R` is a localization of a finite-type
   `ℤ`-algebra) is a G-ring.
2. `isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType`: if such a scheme
   is normal, every maximal-ideal adic completion of a stalk is an integrally closed domain.
3. `isNormalScheme_of_open_and_ringEquiv_formalRingQ0`: normality glues from a normal open `U` and
   isomorphisms `𝒪̂_{Y, x} ≃+* FormalRingQ0 M_x U_x hU_x O` at points `x ∉ U` over a DVR `O`.
4. `isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing_base` (and its `ℤ[1/N]` corollary
   `isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType_away`): analytical
   normality of stalks over any base `O` whose polynomial rings `O[x₁..xₙ]` are G-rings.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma isGRing_stalk_of_finiteType_sections {R : Type} [CommRing R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) [LocallyOfFiniteType f] (x : Y)
    (hft : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (φ : CommRingCat.of R ⟶ Γ(Y, U)),
      φ.hom.FiniteType → IsGRing Γ(Y, U)) :
    IsGRing (Y.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (TopologicalSpace.Opens.mem_top x)
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of R ⟶ Γ(Y, U), Spec.map φ = hU.fromSpec ≫ f :=
    Spec.map_surjective _
  have h_lft : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have hφ_ft : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp h_lft
  have : IsGRing Γ(Y, U) := hft U hU φ hφ_ft
  let := Y.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  exact IsGRing.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl

/-- Every stalk of a scheme locally of finite type over `Spec R`, where `R` is a localization of a
finite-type `ℤ`-algebra, is a G-ring. -/
theorem isGRing_stalk_of_locallyOfFiniteType_of_isLocalization_finiteType_int
    {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀]
    [Algebra R₀ R] (M : Submonoid R₀) [IsLocalization M R]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of R)) [LocallyOfFiniteType f] (x : Y) :
    IsGRing (Y.presheaf.stalk x) := by
  refine isGRing_stalk_of_finiteType_sections f x fun U _ φ hφ ↦ ?_
  let : Algebra R Γ(Y, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType R Γ(Y, U) := RingHom.finiteType_algebraMap.mp hφ
  exact isGRing_of_finiteType_of_isLocalization_finiteType_int (R := R) M

/-- Every stalk of a normal scheme locally of finite type over `Spec R` (where `R` is a
localization of a finite-type `ℤ`-algebra) has an integrally closed domain as its maximal-ideal
adic completion. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType
    {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀]
    [Algebra R₀ R] (M : Submonoid R₀) [IsLocalization M R]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of R)) [LocallyOfFiniteType f] [IsNormalScheme Y] (x : Y) :
    IsDomain (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) ∧
      IsIntegrallyClosed
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) := by
  have : IsGRing (Y.presheaf.stalk x) :=
    isGRing_stalk_of_locallyOfFiniteType_of_isLocalization_finiteType_int M f x
  obtain ⟨hdom, hic⟩ := isNormalScheme_iff_forall_stalk.mp ‹IsNormalScheme Y› x
  exact isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing

/-- A locally Noetherian scheme `Y` containing a normal open `U` such that every point `x ∉ U` has
completed stalk isomorphic to `FormalRingQ0 M_x U_x hU_x O` over a DVR `O` is normal. -/
theorem isNormalScheme_of_open_and_ringEquiv_formalRingQ0
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] (U : Y.Opens) [IsNormalScheme U.toScheme]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (hcusp : ∀ x ∉ U,
      ∃ (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U_sub : Subgroup (𝓞 F)ˣ)
        (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)),
        Nonempty (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x) ≃+*
          Compactification.FormalRingQ0 M U_sub hU O)) :
    IsNormalScheme Y := by
  refine isNormalScheme_of_open_and_completed_stalks U fun x hx ↦ ?_
  obtain ⟨M, U_sub, hU, ⟨e⟩⟩ := hcusp x hx
  have ⟨hdom, hic⟩ := formalRingQ0_isDomain_and_isIntegrallyClosed_of_dvr M U_sub hU O
  exact ⟨e.toMulEquiv.isDomain (Compactification.FormalRingQ0 M U_sub hU O),
    IsIntegrallyClosed.of_equiv e.symm⟩

/-- Every complete discrete valuation ring is a G-ring. -/
theorem isGRing_of_isCompleteDVR (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] : IsGRing O :=
  IsGRing.of_isAdicComplete

/-- If `Y` is a normal scheme locally of finite type over `Spec O` where `MvPolynomial (Fin n) O` is
a G-ring for all `n : ℕ`, then every maximal-ideal adic completion of a stalk of `Y` is an
integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing_base
    {O : Type} [CommRing O] [IsGRing O] [IsNoetherianRing O]
    (hpoly : ∀ n : ℕ, IsGRing (MvPolynomial (Fin n) O))
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of O)) [LocallyOfFiniteType f] [IsNormalScheme Y] (x : Y) :
    IsDomain (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) ∧
      IsIntegrallyClosed
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) := by
  have : IsGRing (Y.presheaf.stalk x) := by
    refine isGRing_stalk_of_finiteType_sections f x fun U _ φ hφ ↦ ?_
    let : Algebra O Γ(Y, U) := φ.hom.toAlgebra
    have : Algebra.FiniteType O Γ(Y, U) := RingHom.finiteType_algebraMap.mp hφ
    exact isGRing_of_finiteType_of_mvPolynomial hpoly
  obtain ⟨hdom, hic⟩ := isNormalScheme_iff_forall_stalk.mp ‹IsNormalScheme Y› x
  exact isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing

/-- Corollary over `ℤ[1/N]`: if `Y` is normal and locally of finite type over
`Spec (Localization.Away (N : ℤ))`, every stalk completion of `Y` is an integrally closed
domain. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType_away
    (N : ℤ) {Y : Scheme.{0}} (f : Y ⟶ Spec (.of (Localization.Away N)))
    [LocallyOfFiniteType f] [IsNormalScheme Y] (x : Y) :
    IsDomain (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) ∧
      IsIntegrallyClosed
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) :=
  isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType
    (Submonoid.powers N) f x

end Lib.HilbertModularForms.Geometry.Engine
