module

public import Lib.BrumerStark.DyadicRW.ConeCompare
import Lib.BrumerStark.DyadicRW.UnitRankStalk
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Module.Projective.Semilocal

/-!
# `ℝ[G] ⊗ V^θ ≃ ℝ[G] ⊗ B^θ`

Over the semisimple (hence semilocal) ring `ℝ[G]`, finitely generated modules are classified by
their fibre dimensions. At each prime `q` of `ℝ[G]`, the residue field `κ(q)` is a
characteristic-zero field receiving `ℤ[G]`, so `UnitRankStalk.finrank_presentation` together with
the equivariant Dirichlet isomorphism `ℝ[G] ⊗ U_{H,S,T} ≃ ℝ[G] ⊗ X_{H,S_∞ ∪ S}` gives
`dim κ(q) ⊗ V^θ = rank = dim κ(q) ⊗ B^θ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Fibre version: for every field `K` receiving `ℝ[G]`, `K ⊗ V^θ` and `K ⊗ B^θ` have the same
dimension, given the equivariant Dirichlet isomorphism `hU`. -/
theorem finrank_real_fiber_Vθ_eq_Bθ (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C)
    (hU : Nonempty
      ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          (smoothSUnitsRep F H S T).ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          degreeZeroPlacesModule F H Finset.univ S)))
    (K : Type*) [Field K] [Algebra (MonoidAlgebra ℝ (GalG F H)) K] :
    Module.finrank K (K ⊗[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule)) =
      Module.finrank K (K ⊗[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ.ρ.asModule)) := by
  let ZG := MonoidAlgebra ℤ (GalG F H)
  let RG := MonoidAlgebra ℝ (GalG F H)
  obtain ⟨eU⟩ := hU
  let _ : Algebra ZG K := ((algebraMap RG K).comp (algebraMap ZG RG)).toAlgebra
  have : IsScalarTower ZG RG K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero K := by
    let f : ℝ →+* K := (algebraMap RG K).comp (algebraMap ℝ RG)
    exact ⟨fun m n h ↦ Nat.cast_injective (R := ℝ)
      (f.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  have eUX : (K ⊗[ZG] (smoothSUnitsRep F H S T).ρ.asModule) ≃ₗ[K]
      (K ⊗[ZG] degreeZeroPlacesModule F H Finset.univ S) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ZG RG K K _).symm ≪≫ₗ
      eU.baseChange RG K _ _ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange ZG RG K K _
  obtain ⟨hB, hsum⟩ := UnitRankStalk.finrank_presentation F H S T C P K
  rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange ZG RG K K P.Vθ.ρ.asModule).finrank_eq,
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ZG RG K K P.Bθ.ρ.asModule).finrank_eq, hB]
  rw [eUX.finrank_eq] at hsum
  dsimp only [ZG] at hsum ⊢
  omega

/-- Over `ℝ[G]`, `P.Vθ` and `P.Bθ` become isomorphic, given the equivariant Dirichlet
isomorphism `hU : ℝ[G] ⊗ U_{H,S,T} ≃ ℝ[G] ⊗ X_{H,S_∞ ∪ S}`. -/
theorem baseChange_real_Vθ_equiv_Bθ_aux (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C)
    (hU : Nonempty
      ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          (smoothSUnitsRep F H S T).ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          degreeZeroPlacesModule F H Finset.univ S))) :
    Nonempty
      ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ.ρ.asModule)) := by
  let _ := hST
  let ZG := MonoidAlgebra ℤ (GalG F H)
  let RG := MonoidAlgebra ℝ (GalG F H)
  have : Module.Finite ℤ P.Vθ.V := P.fg_Vθ
  have : Module.Finite ZG P.Vθ.ρ.asModule := UnitRankStalk.finite_asModule_of_V P.Vθ
  have : Module.Finite ZG P.Bθ.ρ.asModule :=
    Module.Finite.of_surjective (LinearMap.fst ZG _ ZG ∘ₗ P.Bθ_stablyFree.symm.toLinearMap)
      ((LinearMap.fst_surjective (R := ZG) (M := P.Bθ.ρ.asModule) (M₂ := ZG)).comp
        P.Bθ_stablyFree.symm.surjective)
  have : Module.Projective RG (RG ⊗[ZG] P.Vθ.ρ.asModule) :=
    Module.projective_of_isSemisimpleRing _ _
  have : Module.Projective RG (RG ⊗[ZG] P.Bθ.ρ.asModule) :=
    Module.projective_of_isSemisimpleRing _ _
  refine Module.nonempty_linearEquiv_iff_rankAtStalk_eq.2 (funext fun q ↦ ?_)
  rw [Module.rankAtStalk_eq q, Module.rankAtStalk_eq q]
  exact finrank_real_fiber_Vθ_eq_Bθ F H S T C P hU q.asIdeal.ResidueField

end Lib.BrumerStark.DyadicRW
