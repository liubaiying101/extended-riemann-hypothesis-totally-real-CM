module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators

/-!
# Ordinary Galois representations for `F = ℚ` (`[F : ℚ] = 1`)

Defines `RationalOrdinaryGaloisRepProp` for attaching 2-dimensional ordinary `ℓ`-adic Galois
representations to `ℓ`-ordinary cuspidal Hilbert eigenforms over degree-1 totally real fields
(via Saito–Shintani holomorphic quadratic base change `GL₂/ℚ → GL₂/ℚ(√d_T)` and gluing over open
subgroups via `Lib.GaloisRep.Main.OddRank.exists_attached_of_open_subgroups`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois

/-- **Seam `G-#5` (`RationalOrdinaryGaloisRepProp`)**: existence of an ordinary `ℓ`-adic Galois
representation attached to a nonzero `ℓ`-ordinary cuspidal simultaneous eigenform over a field `F`
with `[F : ℚ] = 1` (i.e. `F ≃ ℚ`), for any odd prime `ℓ` and odd weight `k ≥ 3`.

Produces `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` that is `𝔪_{O'}`-adically continuous, unramified
outside `𝔫ℓ`, odd (`det ρ(c) = -1` for every complex conjugation `c`), satisfies `frob_trace`
and `frob_det` (in arithmetic Frobenius conventions) at all primes `v ∤ 𝔫ℓ`, and is `ℓ`-ordinary
(`IsOrdinaryBasisAt`) at every `v ∣ ℓ` with unramified quotient character `η_v(Frob_v) = α v`. -/
def RationalOrdinaryGaloisRepProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ →
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    Module.finrank ℚ F = 1 →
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
        (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∃ M : GL (Fin 2) (FractionRing O'),
            IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (α v) M)

end Lib.HilbertGalois
