module

public import Lib.General.Groups.RationalGL2.UnipotentStructure
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cointegral

/-!
# Positive unipotent basis `ouPos` and Reynolds projection onto `T`-invariants

This module provides the free positive-degree coordinate module `ouPos R := ℕ →₀ R` (with basis
`single k 1` corresponding to `ouBasis R (k + 1) = y^{k+1}`), its conjugation `O(T)`-comodule
structure, and the normalized Reynolds projection `tFixedProj : X →ₗ[R] X^T` for every
`O(T)`-comodule `X`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- Free `R`-module representing the augmentation ideal `I_U = span{y^{k+1} | k ≥ 0}` of `O(U)`,
with `Finsupp.single k 1` corresponding to `ouBasis R (k + 1) = y^{k+1}`. -/
abbrev ouPos : Type u := ℕ →₀ R

/-- Inclusion `ouPos R →ₗ[R] OU R` sending `single k 1` to `ouBasis R (k + 1)`. -/
noncomputable def ouPosIncl : ouPos R →ₗ[R] OU R :=
  Finsupp.lsum R fun k ↦ (LinearMap.id (R := R)).smulRight (ouBasis R (k + 1))

/-- Projection `OU R →ₗ[R] ouPos R` sending `ouBasis R 0 ↦ 0` and `ouBasis R (k + 1) ↦ single k 1`. -/
noncomputable def ouPosProj : OU R →ₗ[R] ouPos R :=
  (ouBasis R).constr R fun k ↦
    match k with
    | 0 => 0
    | k + 1 => Finsupp.single k (1 : R)

/-- `ouPosProj R` is a left inverse to `ouPosIncl R`. -/
theorem ouPosProj_comp_incl : ouPosProj R ∘ₗ ouPosIncl R = LinearMap.id := by
  refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
  simp [ouPosIncl, ouPosProj]

/-- Conjugation `O(T)`-coaction on `ouPos R`: `single k 1` has `T`-weight `(-(k+1), k+1)`. -/
noncomputable def ouPosTCoact : ouPos R →ₗ[R] ouPos R ⊗[R] OT R :=
  Finsupp.lsum R fun k ↦
    (LinearMap.id (R := R)).smulRight
      (Finsupp.single k (1 : R) ⊗ₜ[R]
        MonoidAlgebra.single (torusWeight (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)) (1 : R))

/-- Conjugation `O(T)`-comodule structure on `ouPos R`. -/
@[instance_reducible]
noncomputable def ouPosTComodule : TauCeti.Comodule R (OT R) (ouPos R) where
  coact := ouPosTCoact R
  coassoc := by
    refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
    simp [ouPosTCoact]
  lTensor_counit_comp_coact := by
    refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
    simp [ouPosTCoact]

/-- Left-invariant normalized integral `O(T) →ₗ[R] R` extracting the coefficient of weight `(0,0)`. -/
noncomputable def torusIntegral : OT R →ₗ[R] R :=
  TauCeti.Comodule.monoidCoeff R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) 1

/-- `torusIntegral R` is a left cointegral on `OT R`. -/
theorem isLeftCointegral_torusIntegral : TauCeti.IsLeftCointegral (torusIntegral R) := by
  refine (TauCeti.isLeftCointegral_def (torusIntegral R)).mpr fun a ↦ ?_
  change (TensorProduct.rid R (OT R) ∘ₗ (torusIntegral R).lTensor (OT R) ∘ₗ
    Coalgebra.comul) a = (torusIntegral R a) • (1 : OT R)
  refine LinearMap.congr_fun
    (f := TensorProduct.rid R (OT R) ∘ₗ (torusIntegral R).lTensor (OT R) ∘ₗ Coalgebra.comul)
    (g := (LinearMap.id (R := R)).smulRight (1 : OT R) ∘ₗ torusIntegral R)
    (MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.lsingle_apply,
    MonoidAlgebra.comul_single, torusIntegral, TauCeti.Comodule.monoidCoeff_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
  split_ifs with hg
  · subst hg; simp [← MonoidAlgebra.one_def]
  · simp [hg]

/-- `T`-averaging endomorphism `(id ⊗ torusIntegral) ∘ coact` on any `O(T)`-comodule `X`. -/
noncomputable def tAvg (X : Type u) [AddCommGroup X] [Module R X] [TauCeti.Comodule R (OT R) X] :
    X →ₗ[R] X :=
  TauCeti.Comodule.coactComponent (M := X) (torusIntegral R)

/-- `tAvg R X` always lands in the `T`-fixed subcomodule `X^T`. -/
theorem tAvg_mem_fixedSubcomodule (X : Type u) [AddCommGroup X] [Module R X]
    [TauCeti.Comodule R (OT R) X] (x : X) :
    tAvg R X x ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) X :=
  (isLeftCointegral_torusIntegral R).coactComponent_mem_fixedSubcomodule x

/-- Projection `X →ₗ[R] X^T` onto `T`-invariants for any `O(T)`-comodule `X`. -/
noncomputable def tFixedProj (X : Type u) [AddCommGroup X] [Module R X]
    [TauCeti.Comodule R (OT R) X] :
    X →ₗ[R] (TauCeti.Comodule.fixedSubcomodule R (OT R) X).toSubmodule :=
  LinearMap.codRestrict (TauCeti.Comodule.fixedSubcomodule R (OT R) X).toSubmodule
    (tAvg R X) (tAvg_mem_fixedSubcomodule R X)

end RationalGL2
