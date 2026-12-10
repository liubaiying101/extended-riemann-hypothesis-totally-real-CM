module

public import Lib.HilbertGalois.Rational.DLevel
import Mathlib.Tactic.TypeStar

/-!
# Saito–Shintani quadratic base-change definitions and lift specification

Defines `liftedEigenvalue`, `liftedUValue`, `jointHeckeEigenspace`, and `SaitoShintaniLiftProp`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Predicted `T_w`-eigenvalue of the Saito–Shintani lift `f_d` at a prime `w` of `K_d = ℚ(√d)`
above `v = w ∩ 𝓞 ℚ`: `a v` if `w` is split or ramified (`N w = N v`), and
`(a v)² - 2 ψ(v) (N v)^{k-1}` if `w` is inert (`N w = (N v)²`). -/
def liftedEigenvalue {O' : Type*} [CommRing O'] (k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a : HeightOneSpectrum (𝓞 ℚ) → O') (d : ℕ)
    (w : HeightOneSpectrum (𝓞 (realQuadField d))) : O' :=
  let v := New.FinPlace.below ℚ w
  if Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal then
    a v
  else
    a v ^ 2 - 2 * charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)

/-- Predicted `U_w`-eigenvalue of `f_d` at a prime `w ∣ ℓ` of `K_d`: equals `α (w ∩ 𝓞 ℚ)`. -/
def liftedUValue {O' : Type*} (d : ℕ) (α : HeightOneSpectrum (𝓞 ℚ) → O')
    (w : HeightOneSpectrum (𝓞 (realQuadField d))) : O' :=
  α (New.FinPlace.below ℚ w)

/-- The simultaneous `{T_v : v ∤ 𝔫}`-eigenspace inside `CuspFormsChar k 𝔫 ψ_ℂ` for a given
system of complex eigenvalues `λ : HeightOneSpectrum (𝓞 F) → ℂ`. -/
def jointHeckeEigenspace {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (lam : HeightOneSpectrum (𝓞 F) → ℂ) : Submodule ℂ (AdelicFn F) :=
  CuspFormsChar (k : ℤ) 𝔫 ψ ⊓
    ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ v.asIdeal ∣ 𝔫.1),
      LinearMap.ker (heckeT (k : ℤ) 𝔫 (primeIdeal0 v) - lam v • LinearMap.id)

/-- Stage-2 contract for the Saito–Shintani holomorphic quadratic base change lift
`GL₂/ℚ → GL₂/ℚ(√d)` at a splitting prime `d`, at level `𝔫 𝓞_{K_d} · (d)` (Iwahori at `𝔭_d`) with
nebentypus `ψ ∘ N` and `T_w`-eigenvalues prescribed at all `w ∤ 𝔫 d`. -/
def SaitoShintaniLiftProp : Prop :=
  ∀ {d ℓ k T : ℕ} [Fact ℓ.Prime], Odd ℓ →
    [NumberField.IsTotallyReal (realQuadField d)] →
    Odd k → 3 ≤ k →
    ∀ (𝔫 : (Ideal (𝓞 ℚ))⁰),
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d →
    ∀ {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
      [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
      (ι : O' →+* ℂ), Function.Injective ι →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (f : AdelicFn ℚ),
    f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) → f ≠ 0 →
    ∀ (a α : HeightOneSpectrum (𝓞 ℚ) → O'),
    (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → IsUnit (α v)) →
    ∃ f_d : AdelicFn (realQuadField d),
      f_d ∈ CuspFormsChar (k : ℤ) (liftLevel d (dLevel d 𝔫))
        ((Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ))) ∧
      f_d ≠ 0 ∧
      (∀ w : HeightOneSpectrum (𝓞 (realQuadField d)),
        ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 →
        heckeT (k : ℤ) (liftLevel d (dLevel d 𝔫)) (primeIdeal0 w) f_d =
          ι (liftedEigenvalue k 𝔫 ψ a d w) • f_d) ∧
      (∀ w : HeightOneSpectrum (𝓞 (realQuadField d)), (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal →
        heckeU (k : ℤ) (liftLevel d (dLevel d 𝔫)) (primeIdeal0 w) f_d =
          ι (liftedUValue d α w) • f_d)

end Lib.HilbertGalois.Rational
