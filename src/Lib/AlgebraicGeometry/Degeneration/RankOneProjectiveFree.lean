module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# Freeness of Rank-One Projective Modules over Unique Factorization Domains

Proves that `Pic(R) = 0` implies every finitely generated projective module of rank one over a
unique factorization domain `R` is free of rank one (`M ≃ₗ[R] R`), without requiring `R` to be
Noetherian.

## Main results

* `Lib.AlgebraicGeometry.Degeneration.exists_linearEquiv_self_of_invertible_ufd`:
  every invertible module over a UFD `R` is isomorphic to `R`.
* `Lib.AlgebraicGeometry.Degeneration.exists_linearEquiv_self_of_rankAtStalk_eq_one_ufd`:
  every finite projective module of stalk rank `1` over a UFD `R` is isomorphic to `R`.
* `Lib.AlgebraicGeometry.Degeneration.exists_linearEquiv_self_of_rankOne_ufd`:
  every finite projective module of generic rank `1` over a UFD `R` is isomorphic to `R`.
* `Lib.AlgebraicGeometry.Degeneration.exists_linearEquiv_self_of_baseChange_equiv_ufd`:
  variant given an explicit `FractionRing R ⊗[R] M ≃ₗ[FractionRing R] FractionRing R`.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace Lib.AlgebraicGeometry.Degeneration

/-- Every invertible module over a UFD `R` is free of rank one (`M ≃ₗ[R] R`). -/
theorem exists_linearEquiv_self_of_invertible_ufd {R M : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Nonempty (M ≃ₗ[R] R) :=
  Module.Invertible.free_iff_linearEquiv.mp inferInstance

/-- Every finitely generated projective module of stalk rank `1` over a UFD `R` is isomorphic
to `R`. -/
theorem exists_linearEquiv_self_of_rankAtStalk_eq_one_ufd {R M : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (h : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 1) :
    Nonempty (M ≃ₗ[R] R) := by
  have : Module.Invertible R M := Module.Invertible.of_rankAtStalk_eq_one h
  exact exists_linearEquiv_self_of_invertible_ufd

/-- Every finitely generated projective module of generic rank `1` over a UFD `R` is isomorphic
to `R`. -/
theorem exists_linearEquiv_self_of_rankOne_ufd {R M : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    (h : Module.rank (FractionRing R) (FractionRing R ⊗[R] M) = 1) :
    Nonempty (M ≃ₗ[R] R) := by
  refine exists_linearEquiv_self_of_rankAtStalk_eq_one_ufd fun p ↦ ?_
  rw [Module.rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank,
    ← (TensorProduct.isBaseChange R M (FractionRing R)).finrank_eq, Module.finrank, h,
    map_one]

/-- Variant of `exists_linearEquiv_self_of_rankOne_ufd` given an explicit base-change isomorphism
`FractionRing R ⊗[R] M ≃ₗ[FractionRing R] FractionRing R`. -/
theorem exists_linearEquiv_self_of_baseChange_equiv_ufd {R M : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M]
    (h : Nonempty (FractionRing R ⊗[R] M ≃ₗ[FractionRing R] FractionRing R)) :
    Nonempty (M ≃ₗ[R] R) := by
  obtain ⟨e⟩ := h
  refine exists_linearEquiv_self_of_rankAtStalk_eq_one_ufd fun p ↦ ?_
  rw [Module.rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank,
    ← (TensorProduct.isBaseChange R M (FractionRing R)).finrank_eq, e.finrank_eq,
    Module.finrank_self]

end Lib.AlgebraicGeometry.Degeneration
