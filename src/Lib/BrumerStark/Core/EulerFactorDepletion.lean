module

public import Lib.BrumerStark.Core.Defs
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Core.LValueUnique
import Mathlib.Tactic.TypeStar

/-!
# Euler-Factor Depletion for Stickelberger Elements `Θ_{S,T}^#`

Under the `Lib.BrumerStark` convention `χ(Θ_{S,T}^#) = L_{S,T}(χ, 0)` (with arithmetic Frobenius
`σ_v = ideleClassArtinMap F H (primeIdeleClass F v)`), enlarging the depletion set from `Σ` to
`S ⊇ Σ` (where every `v ∈ S \ Σ` is unramified in `H / F`) multiplies `Θ^#` by the Euler factor
`∏_{v ∈ S \ Σ} (1 - σ_v)` (Dasgupta–Kakde (2023), §1).

Consequently, Fitting-ideal membership `Θ_{Σ,T}^# ∈ Fitt_0^R(M)` transfers immediately from the
minimal ramified set `Σ = S_ram` to any larger finite set `S ⊇ Σ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark

section Depletion

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- The arithmetic Frobenius automorphism `σ_v ∈ Gal(H/F)` at a finite prime `v` of `F` via global
Artin reciprocity. -/
def arithFrob (v : HeightOneSpectrum (𝓞 F)) : H ≃ₐ[F] H :=
  ideleClassArtinMap F H (primeIdeleClass F v)

/-- The Euler depletion factor `∏_{v ∈ S} (1 - σ_v) ∈ ℤ[Gal(H/F)]` for the `#`-normalized
Stickelberger element `Θ^#` (`χ(Θ^#) = L(χ, 0)`). -/
def eulerDepletionFactor (S : Finset (HeightOneSpectrum (𝓞 F))) :
    MonoidAlgebra ℤ (H ≃ₐ[F] H) :=
  ∏ v ∈ S, ((1 : MonoidAlgebra ℤ (H ≃ₐ[F] H)) - MonoidAlgebra.single (arithFrob F H v) (1 : ℤ))

/-- The smoothing factor `∏_{v ∈ T} (1 - Nv · σ_v) ∈ ℤ[Gal(H/F)]` for `Θ^#`. -/
def smoothingFactor (T : Finset (HeightOneSpectrum (𝓞 F))) :
    MonoidAlgebra ℤ (H ≃ₐ[F] H) :=
  ∏ v ∈ T, ((1 : MonoidAlgebra ℤ (H ≃ₐ[F] H)) -
    MonoidAlgebra.single (arithFrob F H v) (Ideal.absNorm v.asIdeal : ℤ))

variable {F H}

/-- At a prime `v` unramified in `H / F`, the Euler coefficient of `galCharToHecke F H χ` at `v`
equals `χ (arithFrob F H v)`. -/
theorem localCoeff_galCharToHecke_of_isUnramifiedIn
    (χ : (H ≃ₐ[F] H) →* ℂˣ) (v : HeightOneSpectrum (𝓞 F))
    (hv : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    (open Classical in
      if (galCharToHecke F H χ).IsUnramifiedAt v then
        (galCharToHecke F H χ).localValue v
      else 0) = (χ (arithFrob F H v) : ℂ) := by
  classical
  rw [← New.Tower.alpogeCoeff_asIdeal_eq (galCharToHecke F H χ)
    (galCharToHecke_isFiniteOrder F H χ) v]
  exact coeff_galCharToHecke_of_isUnramifiedIn χ v hv

/-- Character evaluation of `eulerDepletionFactor F H S` equals
`∏ v ∈ S, (1 - χ(arithFrob F H v))`. -/
theorem charEval_eulerDepletionFactor (S : Finset (HeightOneSpectrum (𝓞 F)))
    (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom ℂ)
        (eulerDepletionFactor F H S)) =
      ∏ v ∈ S, ((1 : ℂ) - (χ (arithFrob F H v) : ℂ)) := by
  simp only [eulerDepletionFactor, map_prod, map_sub, map_one, MonoidAlgebra.mapRingHom_single,
    TauCeti.DiagonalizableGroup.point_single_one]

/-- Enlarging the depletion set from `Σ = S₀` to `S ⊇ S₀` (with `S \ S₀` unramified in `H / F`)
multiplies `smoothedLValueT` by `∏_{v ∈ S \ S₀} (1 - χ(σ_v))` (Dasgupta–Kakde §1, `bs-refs/dk.txt`
L125). -/
theorem smoothedLValueT_eq_mul_euler [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))}
    (hS₀S : S₀ ⊆ S) (hunram : ∀ v ∈ S \ S₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    smoothedLValueT F H S T χ =
      smoothedLValueT F H S₀ T χ * ∏ v ∈ S \ S₀, ((1 : ℂ) - (χ (arithFrob F H v) : ℂ)) := by
  have hsplit : S = S₀ ∪ (S \ S₀) := (Finset.union_sdiff_of_subset hS₀S).symm
  have hdisj : Disjoint S₀ (S \ S₀) := disjoint_sdiff_self_right
  simp only [smoothedLValueT]
  have hprod :
      (∏ v ∈ S, ((1 : ℂ) - open Classical in if (galCharToHecke F H χ).IsUnramifiedAt v then
          (galCharToHecke F H χ).localValue v else 0)) =
        (∏ v ∈ S₀, ((1 : ℂ) - open Classical in if (galCharToHecke F H χ).IsUnramifiedAt v then
          (galCharToHecke F H χ).localValue v else 0)) *
        (∏ v ∈ S \ S₀, ((1 : ℂ) - (χ (arithFrob F H v) : ℂ))) := by
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [localCoeff_galCharToHecke_of_isUnramifiedIn χ v (hunram v hv)]
  rw [hprod]
  ring

/-- Multiplying an `S₀`-depleted Stickelberger element `Θ_{S₀,T}^#` by
`eulerDepletionFactor (S \ S₀)` yields an `S`-depleted Stickelberger element `Θ_{S,T}^#`. -/
theorem isStickelbergerSharpT_mul_eulerDepletionFactor [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS₀S : S₀ ⊆ S)
    (hunram : ∀ v ∈ S \ S₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {Θ_S₀ : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hΘ : IsStickelbergerSharpT F H S₀ T Θ_S₀) :
    IsStickelbergerSharpT F H S T (Θ_S₀ * eulerDepletionFactor F H (S \ S₀)) := by
  intro χ
  rw [← charEval_intCast_eq_sum, map_mul, map_mul, charEval_intCast_eq_sum,
    charEval_eulerDepletionFactor, hΘ χ, smoothedLValueT_eq_mul_euler hS₀S hunram χ]

/-- Uniqueness form of Euler-factor depletion:
`Θ_{S,T}^# = Θ_{S₀,T}^# * ∏_{v ∈ S \ S₀} (1 - σ_v)` in `ℤ[Gal(H/F)]`. -/
theorem stickelbergerSharpT_eq_mul_eulerDepletionFactor [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS₀S : S₀ ⊆ S)
    (hunram : ∀ v ∈ S \ S₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {Θ_S₀ Θ_S : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hS₀ : IsStickelbergerSharpT F H S₀ T Θ_S₀) (hS : IsStickelbergerSharpT F H S T Θ_S) :
    Θ_S = Θ_S₀ * eulerDepletionFactor F H (S \ S₀) :=
  hS.unique (isStickelbergerSharpT_mul_eulerDepletionFactor hS₀S hunram hS₀)

/-- Transfer of `TauCeti.fittingIdeal` membership from `S₀` to any larger `S ⊇ S₀` with `S \ S₀`
unramified in `H / F`, over any commutative `ℤ[Gal(H/F)]`-algebra `R` (e.g.
`minusGroupRing ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H)`). -/
theorem mem_fittingIdeal_of_eulerDepletion [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS₀S : S₀ ⊆ S)
    (hunram : ∀ v ∈ S \ S₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {Θ_S₀ Θ_S : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hS₀ : IsStickelbergerSharpT F H S₀ T Θ_S₀) (hS : IsStickelbergerSharpT F H S T Θ_S)
    {R M : Type*} [CommRing R] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hmem : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_S₀ ∈ TauCeti.fittingIdeal R M 0) :
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_S ∈ TauCeti.fittingIdeal R M 0 := by
  rw [stickelbergerSharpT_eq_mul_eulerDepletionFactor hS₀S hunram hS₀ hS, map_mul]
  exact Ideal.mul_mem_right _ _ hmem

/-- Transfer of pure-Mathlib `MemFittingIdealZero` membership from `S₀` to any larger `S ⊇ S₀`
with `S \ S₀` unramified in `H / F`. -/
theorem memFittingIdealZero_of_eulerDepletion [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS₀S : S₀ ⊆ S)
    (hunram : ∀ v ∈ S \ S₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {Θ_S₀ Θ_S : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (hS₀ : IsStickelbergerSharpT F H S₀ T Θ_S₀) (hS : IsStickelbergerSharpT F H S T Θ_S)
    {R M : Type*} [CommRing R] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R]
    [AddCommGroup M] [Module R M]
    (hmem : MemFittingIdealZero R M (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_S₀)) :
    MemFittingIdealZero R M (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_S) := by
  rw [stickelbergerSharpT_eq_mul_eulerDepletionFactor hS₀S hunram hS₀ hS, map_mul]
  exact memFittingIdealZero_mul_right hmem _

end Depletion

end Lib.BrumerStark
