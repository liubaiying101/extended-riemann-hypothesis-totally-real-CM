module

public import Lib.BrumerStark.Statement.GoodBase
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.HilbertGalois.Interface.WildOrdinarity

/-!
# Hilbert Galois representation existence contract (`HilbertGalRepExistenceProp`)

* `HilbertGalRepExistenceProp`: produces an integral, continuous, semisimple, odd 2-dimensional
  Galois representation `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` (in arithmetic Frobenius conventions)
  attached to any `ℓ`-ordinary Hilbert cuspidal eigenform over a totally real field `F`
  satisfying `Lib.BrumerStark.GoodBase F`, for all primes `ℓ` (including `ℓ = 2`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

/-- **Seam `G-#3b` (`HilbertGalRepExistenceProp`)**: clean downstream bridge seam matching the
exact hypotheses of `WildOrdinarityProp` (`G-#4`) and consumed by Track `T-IRRED`.

For any prime `ℓ` (including `ℓ = 2`), totally real good base field `F ⊆ New.Ω`
(`Lib.BrumerStark.GoodBase F`: `[F : ℚ]` is even and every rational prime has at least two places
in `F`), odd parallel weight `k ≥ 3`, level `𝔫` divisible by all `v ∣ ℓ`, finite DVR `O'` over
`ℤ_[ℓ]` with injective `ι : O' →+* ℂ`, nebentypus `ψ : NarrowRayClassGroup 𝔫 →* O'ˣ`, and nonzero
`ℓ`-ordinary Hilbert cuspidal simultaneous eigenform `f ∈ CuspFormsChar k 𝔫 ψ_ℂ`:

produces an integral, `𝔪_{O'}`-adically continuous, semisimple, odd 2-dimensional Galois
representation `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` (in arithmetic Frobenius conventions) unramified
outside `𝔫ℓ` with `trace(ρ(Frob_v)) = a v`, `det(ρ(Frob_v)) = charOnIdeal ψ v * (Nv)^{k-1}`, and
`det(ρ c) = -1` for every complex conjugation `c`. (Over `FractionRing O'` in characteristic `0`,
`det(ρ c) = -1` forces `ρ` to descend to `GL₂(O')` for both irreducible and reducible `ρ`.) -/
def HilbertGalRepExistenceProp : Prop :=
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
    ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) O',
      IsAdicContinuousRep ρ ∧
      IsSemisimpleGalRep ρ ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
              charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) ∧
      (∀ c : Gal(New.Ω/F), New.IsComplexConj c →
        (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1)

end Lib.HilbertGalois
