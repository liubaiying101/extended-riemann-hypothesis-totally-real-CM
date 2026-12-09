module

public import Lib.BrumerStark.DyadicRW.ConeCompare
public import Lib.BrumerStark.DyadicRW.UnitRankDirichlet
public import Lib.BrumerStark.DyadicRW.UnitRankFree
public import Lib.BrumerStark.DyadicRW.UnitRankMinus2
public import Lib.BrumerStark.DyadicRW.UnitRankStalk2
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsValuation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic
import TauCeti.RingTheory.Spectrum.Prime.Finite
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant

/-!
# Unit Torsion-Freeness, `V^θ` Projectivity, and Constant Stalk Rank over `ℤ_2[G]⁻`

Establishes the rank and projectivity inputs to the quadratic presentation of `∇_S^T(H)_{2,-}`
(Dasgupta–Kakde–Silliman–Wang, Cor. 4.10 and Prop. 4.13(2)):

* `moduleFree_smoothSUnits`: under Condition (1) (`NoRootsOfUnityCongOne F H T`), the `(S, T)`-unit
  module `U_{H, S, T}` is free over `ℤ`.
* `projective_Vθ_of_presentationData`: `V^θ` is projective over `ℤ[G]` (by Nakayama–Rim,
  `Rep.projective_of_isZero_res`).
* `finite_maximalSpectrum_twoMinusGroupRing`: `ℤ_2[G]⁻` has finitely many maximal ideals.
* `baseChange_real_smoothSUnits_equiv_degreeZero`: equivariant Dirichlet unit isomorphism
  `ℝ[G] ⊗_{ℤ[G]} U_{H, S, T} ≃ₗ[ℝ[G]] ℝ[G] ⊗_{ℤ[G]} X_{H, S_∞ ∪ S}`.
* `rankAtStalk_twoMinus_Vθ_eq`: at every maximal ideal `𝔪` of `ℤ_2[G]⁻`, `ℤ_2[G]⁻ ⊗_{ℤ[G]} V^θ`
  has stalk rank equal to `P.rank` (the rank of `B^θ`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

section GeneralRank

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

omit [IsAbelianGalois F H] in
/-- Under Condition (1) (`NoRootsOfUnityCongOne F H T`), the `(S, T)`-units `U_{H, S, T}` are
torsion-free, hence free over `ℤ`. -/
theorem moduleFree_smoothSUnits (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hC : NoRootsOfUnityCongOne F H T) :
    Module.Free ℤ (smoothSUnitsRep F H S T).V :=
  moduleFree_smoothSUnits_aux F H S T hC

/-- By Nakayama–Rim (`Rep.projective_of_isZero_res`), under Condition (1) the module `P.Vθ` is
projective over `ℤ[G]`. -/
theorem projective_Vθ_of_presentationData (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hC : NoRootsOfUnityCongOne F H T) (C : DyadicPlaceChoice F H)
    (P : DyadicPresentationData F H S T C) :
    Module.Projective (MonoidAlgebra ℤ (GalG F H)) P.Vθ.ρ.asModule :=
  projective_Vθ_of_presentationData_aux F H S T hC C P

/-- Equivariant Dirichlet `S`-unit theorem: `ℝ[G] ⊗_{ℤ[G]} U_{H, S, T}` is isomorphic to
`ℝ[G] ⊗_{ℤ[G]} X_{H, S_∞ ∪ S}` as `ℝ[G]`-modules. -/
theorem baseChange_real_smoothSUnits_equiv_degreeZero (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) :
    Nonempty
      ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          (smoothSUnitsRep F H S T).ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          degreeZeroPlacesModule F H Finset.univ S)) :=
  baseChange_real_smoothSUnits_equiv_degreeZero_aux F H S T hST

/-- Over `ℝ[G]`, `P.Vθ` and `P.Bθ` become isomorphic (from `0 → U_{H,S,T} → V^θ → B^θ → ∇ → 0`,
finiteness of `Cl_S^T(H)`, and `baseChange_real_smoothSUnits_equiv_degreeZero`). -/
theorem baseChange_real_Vθ_equiv_Bθ (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (C : DyadicPlaceChoice F H) (P : DyadicPresentationData F H S T C) :
    Nonempty
      ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)] P.Bθ.ρ.asModule)) :=
  baseChange_real_Vθ_equiv_Bθ_aux F H S T hST C P
    (baseChange_real_smoothSUnits_equiv_degreeZero F H S T hST)

end GeneralRank

section DyadicRank

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The dyadic minus group ring `ℤ_2[G]⁻` is finite over the local ring `ℤ_2`, hence has finitely
many maximal ideals. -/
theorem finite_maximalSpectrum_twoMinusGroupRing :
    Finite (MaximalSpectrum (twoMinusGroupRing F H)) :=
  finite_maximalSpectrum_twoMinusGroupRing_aux F H

/-- At every maximal ideal `𝔪` of `ℤ_2[G]⁻`, the stalk rank of `ℤ_2[G]⁻ ⊗_{ℤ[G]} P.Vθ` equals
`P.rank`. -/
theorem rankAtStalk_twoMinus_Vθ_eq (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (hC : NoRootsOfUnityCongOne F H T) (C : DyadicPlaceChoice F H)
    (P : DyadicPresentationData F H S T C)
    (𝔪 : MaximalSpectrum (twoMinusGroupRing F H)) :
    Module.rankAtStalk
        (twoMinusGroupRing F H ⊗[MonoidAlgebra ℤ (GalG F H)] P.Vθ.ρ.asModule)
        𝔪.toPrimeSpectrum =
      P.rank :=
  rankAtStalk_twoMinus_Vθ_eq_aux F H S T hST hC C P
    (projective_Vθ_of_presentationData F H S T hC C P) 𝔪

end DyadicRank

end Lib.BrumerStark.DyadicRW
