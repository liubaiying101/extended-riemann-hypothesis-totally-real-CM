module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.Ext
import TauCeti.RingTheory.IntegralClosure.GoingDown

/-!
# Stalk Dimension under Finite Dominant Morphisms onto Normal Schemes (`StalkDimGoingDown`)

`ringKrullDim_stalk_le_of_isFinite_of_isDominant`: for a finite dominant morphism `π : Y ⟶ X` of
integral locally Noetherian schemes with `X` normal, `dim 𝒪_{X, π y} ≤ dim 𝒪_{Y, y}`
(going-down for integral extensions of integrally closed domains).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section StalkDimGoingDown

theorem ringKrullDim_stalk_le_of_isFinite_of_isDominant {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (π : Y ⟶ X) [IsFinite π] [IsDominant π] (y : Y) :
    ringKrullDim (X.presheaf.stalk (π y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (TopologicalSpace.Opens.mem_top (π y))
  have hWY : IsAffineOpen (π ⁻¹ᵁ W) := hW.preimage π
  have hy' : y ∈ π ⁻¹ᵁ W := hyW
  have : Nonempty W := ⟨⟨π y, hyW⟩⟩
  have : Nonempty (π ⁻¹ᵁ W) := ⟨⟨y, hy'⟩⟩
  let φ : Γ(X, W) →+* Γ(Y, π ⁻¹ᵁ W) := (π.app W).hom
  let _ : Algebra Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := φ.toAlgebra
  have : Module.Finite Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := π.finite_app W hW
  have : Algebra.IsIntegral Γ(X, W) Γ(Y, π ⁻¹ᵁ W) := Algebra.IsIntegral.of_finite _ _
  have hinj : Function.Injective φ := by
    have h := Scheme.Hom.appLE_injective_of_isDominant π W (π ⁻¹ᵁ W) le_rfl
    rwa [← Scheme.Hom.app_eq_appLE] at h
  have : FaithfulSMul Γ(X, W) Γ(Y, π ⁻¹ᵁ W) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsIntegrallyClosed Γ(X, W) := hW.isIntegrallyClosed_iff_forall_stalk.mpr fun x _ ↦
    (isNormalScheme_iff_forall_stalk.mp inferInstance x).2
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : IsNoetherianRing Γ(Y, π ⁻¹ᵁ W) :=
    IsLocallyNoetherian.component_noetherian ⟨π ⁻¹ᵁ W, hWY⟩
  let c := (hW.primeIdealOf ⟨π y, hyW⟩).asIdeal
  let p := (hWY.primeIdealOf ⟨y, hy'⟩).asIdeal
  have hover : p.comap φ = c := by
    ext a
    rw [Ideal.mem_comap, mem_primeIdealOf_iff_not_isUnit_germ hWY hy',
      mem_primeIdealOf_iff_not_isUnit_germ hW hyW]
    change ¬IsUnit (Y.presheaf.germ (π ⁻¹ᵁ W) y hy' (π.app W a)) ↔ _
    rw [show Y.presheaf.germ (π ⁻¹ᵁ W) y hy' (π.app W a) =
      π.stalkMap y (X.presheaf.germ W (π y) hyW a) from
        (Scheme.Hom.germ_stalkMap_apply π W y hyW a).symm]
    exact ⟨fun h hu ↦ h (hu.map _), fun h hu ↦ h (isUnit_of_map_unit _ _ hu)⟩
  have : p.LiesOver c := ⟨hover.symm⟩
  let _ : Algebra Γ(X, W) (X.presheaf.stalk (π y)) := (X.presheaf.germ W (π y) hyW).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (π y)) c := hW.isLocalization_stalk ⟨π y, hyW⟩
  let _ : Algebra Γ(Y, π ⁻¹ᵁ W) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ (π ⁻¹ᵁ W) y hy').hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) p := hWY.isLocalization_stalk ⟨y, hy'⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height c (X.presheaf.stalk (π y)),
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Y.presheaf.stalk y),
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown c p]
  exact WithBot.coe_le_coe.mpr le_self_add

end StalkDimGoingDown

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
