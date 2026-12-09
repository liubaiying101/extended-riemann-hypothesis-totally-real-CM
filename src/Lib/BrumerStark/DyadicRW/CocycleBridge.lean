module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.DyadicRW.ConeExact
public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import Lib.BrumerStark.DyadicRW.CocycleBridgeArtin
import Lib.BrumerStark.DyadicRW.CocycleBridgeSplit
import Lib.BrumerStark.RitterWeiss.LocalGlobalFinite
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import Lib.ClassField.ClassFormationDuality.AugCoinv
import Lib.ClassField.ClassFormationDuality.BarResolution
import Lib.ClassField.ClassFormationDuality.CanonicalDescent
import Lib.ClassField.ClassFormationDuality.FiniteDescent
import Lib.ClassField.ClassFormationDuality.Functoriality
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Finite Class-Formation Duality Bridge for `cocycleHom` (DKSW §4.6 / §5.1, BS2 §3.2)

Instantiates `Lib.ClassField.ClassFormationDuality.CanonicalDescent` (`CanonicalReciprocityIso`)
and local–global Artin compatibility (`TauCeti.ClassFieldTheory.apply_globalArtinMap_eq_finsum`)
for a finite Galois extension `L / F` containing `H` and a finite `ℤ[Gal(H/F)]`-module `N`:

* `cocycleOnAbelianization`: descent of `κ|_{Gal(L/H)}` to an additive homomorphism
  `Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N`.
* `exists_splittingHom_of_cocycle`: produces the `ℤ[Gal(H/F)]`-linear map `f_κ : 𝔒_H →ₗ[ℤ[G]] N`
  dual to `κ`, with `range f_κ = span(range κ)`, vanishing on `ker(cocycleOnAbelianization ∘
  globalArtinMap)`, and matching the local coboundary conditions on `C.ψ v` up to `c_v ∈ C_H`.
* `artin_smoothSIdeles_vanishes`: under the local conditions of `RitterWeissDatum₂.cocycleHom`
  (trivial on `D_{Q₀}`, coboundary on `D_Q` for `v ∈ S \ {v₀}`, tame at `T`, unramified outside
  `S ∪ T`), `cocycleOnAbelianization ∘ globalArtinMap` vanishes on `smoothSIdeles F H S T`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise IsMulCommutative

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section CocycleBridge

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Given a `1`-cocycle `κ : Gal(L/F) → N` with values in a `ℤ[Gal(H/F)]`-module `N`, its
restriction to `Gal(L/H)` is a group homomorphism and hence factors through
`Group.Abelianization (L ≃ₐ[H] L)`. -/
def cocycleOnAbelianization
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ) :
    Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N :=
  let hres_one (τ : L ≃ₐ[H] L) : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 := by
    ext x
    change (AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ)) x = x
    have hcomm := AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F τ) H x
    have hfix : (AlgEquiv.restrictScalars F τ) (algebraMap H L x) = algebraMap H L x := τ.commutes x
    exact (algebraMap H L).injective (hcomm.trans hfix)
  let hκ1 : κ 1 = 0 := by
    have h := hκ 1 1
    rw [mul_one, map_one, ← MonoidAlgebra.one_def, one_smul] at h
    exact left_eq_add.mp h
  let hom : (L ≃ₐ[H] L) →* Multiplicative N :=
    { toFun := fun τ ↦ Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ))
      map_one' := by
        change Multiplicative.ofAdd (κ 1) = Multiplicative.ofAdd 0
        rw [hκ1]
      map_mul' := fun τ₁ τ₂ ↦ by
        change Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ₁ * AlgEquiv.restrictScalars F τ₂)) =
          Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ₁) + κ (AlgEquiv.restrictScalars F τ₂))
        rw [hκ, hres_one τ₁, ← MonoidAlgebra.one_def, one_smul] }
  (Group.Abelianization.lift hom).toAdditive

/-- **Finite class-formation duality on `𝔒_H` (DKSW Thm 5.1, BS2 Lemma 3.3)**: every `1`-cocycle
`κ : Gal(L/F) → N` induces `f : 𝔒_H →ₗ[ℤ[G]] N` with `range f = span(range κ)`, killing idele
classes in `ker(cocycleOnAbelianization ∘ globalArtinMap)`, and matching local coboundary
conditions on `C.ψ v` up to a global idele class `c_v ∈ C_H`. -/
theorem exists_splittingHom_of_cocycle
    (C : DyadicPlaceChoice F H)
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    ∃ f : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] N,
      LinearMap.range f = Submodule.span (MonoidAlgebra ℤ (GalG F H)) (Set.range κ) ∧
      (∀ σ : L ≃ₐ[F] L, ∃ y : (globalSplittingModule F H).ρ.asModule,
        f y = κ σ ∧
        splittingToGroupRing F H y =
          MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) -
            MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) ∧
      (∀ c : IdeleClassGroup (𝓞 H) H,
        cocycleOnAbelianization F H N L κ hκ (globalArtinMap H L ι c) = 0 →
        f (repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
          ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c))) = 0) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
          [Q.LiesOver (C.wFin v).1.asIdeal],
        letI : (C.wFin v).1.asIdeal.LiesOver v.asIdeal := (C.wFin v).2
        ∃ c_v : IdeleClassGroup (𝓞 H) H,
          let n_v : N := f (repHomAsLinear
            (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            ((ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c_v)))
          ∀ x' : N,
            (∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
              κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x' - x') →
            ∀ x : (localSplittingModule (F := F) (H := H) v (C.wFin v).1).V,
              let y : (globalSplittingModule F H).ρ.asModule :=
                (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v).hom x)
              f y = splittingToGroupRing F H y • (x' + n_v)) :=
  exists_splittingHom_of_cocycle_aux F H C N L κ hκ (cocycleOnAbelianization F H N L κ hκ)
    (fun _ ↦ rfl)

/-- **Local–global Artin vanishing on `smoothSIdeles F H S T`**: under the local conditions of
`RitterWeissDatum₂.cocycleHom`, `cocycleOnAbelianization ∘ globalArtinMap` vanishes on every
`(S, T)`-smoothed idele `j ∈ smoothSIdeles F H S T`. -/
theorem artin_smoothSIdeles_vanishes
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (v₀ : HeightOneSpectrum (𝓞 F)) (wt : HeightOneSpectrum (𝓞 F) → Ideal (𝓞 L))
    (x : HeightOneSpectrum (𝓞 F) → N)
    (hv₀ : v₀ ∈ S)
    (hwt : ∀ v ∈ S, (wt v).IsPrime ∧ (wt v).LiesOver v.asIdeal)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (hκ_v₀ : ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v₀) → κ g = 0)
    (hκ_S : ∀ v ∈ S, v ≠ v₀ → ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v) →
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x v - x v)
    (hκ_T : ∀ v ∈ T, ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q ^ 2) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (hκ_unr : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v ∉ T →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (j : smoothSIdeles F H S T) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    cocycleOnAbelianization F H N L κ hκ
      (globalArtinMap H L ι (j.1 : IdeleClassGroup (𝓞 H) H)) = 0 :=
  artin_smoothSIdeles_vanishes_aux F H S T N L κ v₀ wt x hv₀ hwt hκ
    (cocycleOnAbelianization F H N L κ hκ) (fun _ ↦ rfl) hκ_v₀ hκ_S hκ_T hκ_unr j

end CocycleBridge

end Lib.BrumerStark.DyadicRW
