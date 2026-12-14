module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.BrumerStark.Statement.GoodBase
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators

/-!
# Wild and tame `ℓ`-ordinarity over good base fields

Defines `WildOrdinarityProp` asserting local `ℓ`-ordinarity (`IsOrdinaryBasisAt`) for Galois
representations attached to `ℓ`-ordinary Hilbert cuspidal eigenforms over totally real fields `F`
satisfying `Lib.BrumerStark.GoodBase F` (even degree `[F : ℚ]`, and at least two places above every
rational prime), covering all primes `ℓ` (including `ℓ = 2`), all odd weights `k ≥ 3`, and
arbitrary (possibly wildly ramified) nebentypus characters `ψ`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois

/-- A 2-dimensional Galois representation `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` is semisimple over
`FractionRing O'` if every `Gal(New.Ω/F)`-stable `FractionRing O'`-subspace of
`(FractionRing O')²` admits a `Gal(New.Ω/F)`-stable complement. -/
def IsSemisimpleGalRep {F O' : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing O'] [IsDomain O'] (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') : Prop :=
  ∀ W : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
    (∀ g : Gal(New.Ω/F), ∀ x ∈ W, repMatrixK ρ g *ᵥ x ∈ W) →
    ∃ W' : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
      (∀ g : Gal(New.Ω/F), ∀ x ∈ W', repMatrixK ρ g *ᵥ x ∈ W') ∧ IsCompl W W'

/-- **Seam `G-#4` (`WildOrdinarityProp`)**: `ℓ`-ordinarity of the Galois representation attached
to a nonzero `ℓ`-ordinary Hilbert cuspidal simultaneous eigenform over a totally real good base
field `F` (`Lib.BrumerStark.GoodBase F`: `[F : ℚ]` is even and every rational prime has at least
two places in `F`, so each `v ∣ ℓ` comes with a second place `v₀ ≠ v` above `ℓ`), for ALL primes
`ℓ` (including `ℓ = 2`), odd parallel weight `k ≥ 3`, and arbitrary (possibly wildly ramified)
nebentypus `ψ`.

Given `f ∈ CuspFormsChar k 𝔫 ψ_ℂ` (`f ≠ 0`, `v ∣ 𝔫` for all `v ∣ ℓ`) with `T_v`-eigenvalues
`a v ∈ O'` (`v ∤ 𝔫`) and unit `U_v`-eigenvalues `α v ∈ O'ˣ` (`v ∣ ℓ`), and a continuous
semisimple Galois representation `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` attached to `f`
(unramified outside `𝔫ℓ`, matching `frob_trace` and `frob_det` in arithmetic Frobenius
conventions), at every `v ∣ ℓ` and every place `A` of `New.Ω` over `v`, there exists an ordinary
basis `M ∈ GL (Fin 2) (FractionRing O')` satisfying
`IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (α v) M`. -/
def WildOrdinarityProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    Lib.BrumerStark.GoodBase F →
    ∀ (k : ℕ), Odd k → 3 ≤ k →
    ∀ (𝔫 : (Ideal (𝓞 F))⁰),
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ), Function.Injective ι →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (f : AdelicFn F),
    f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) →
    f ≠ 0 →
    ∀ (a α : HeightOneSpectrum (𝓞 F) → O'),
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) →
    ∀ (ρ : Gal(New.Ω/F) →* GL (Fin 2) O'),
    IsAdicContinuousRep ρ →
    IsSemisimpleGalRep ρ →
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) →
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v) →
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
            charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) →
    ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∃ M : GL (Fin 2) (FractionRing O'),
          IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (α v) M

end Lib.HilbertGalois
