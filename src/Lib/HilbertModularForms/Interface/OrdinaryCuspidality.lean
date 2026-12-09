module

public import Lib.HilbertModularForms.Hecke.Ordinary
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.TypeStar

/-!
# Ordinary cuspidality criterion (Dasgupta–Kakde 2021, Theorem 5.1)

Defines `OrdinaryCuspidalityProp` formalizing Dasgupta–Kakde's cuspidality criterion for
`p`-ordinary Hilbert modular forms (Dasgupta–Kakde 2021, Theorem 5.1): for any prime `p`
(including `p = 2`), totally real `F`, parallel weight `k ≥ 2`, and level `𝔫` with `p`-part
`𝔓 = pPartIdeal p 𝔫`, a `𝔓`-ordinary modular form whose normalized constant terms vanish on the
`p`-unramified cusps `CuspPUnram p 𝔫 = C_∞(𝔓, 𝔫)` is a cusp form.

Bundles three formulations:
* `cuspidal_of_ordProjFormsOver`: `ordProjQ` on `formsOver P k (K1 𝔫) R` lands in `cuspFormsOver`.
* `cuspidal_of_ordProjFormsOverChar`: `ordProjForms` on `formsOverChar P k 𝔫 R ψ` lands in
  `cuspFormsOverChar`.
* `cuspidal_of_ordinary_complex`: analytic criterion for any `U_𝔓`-bijective subspace
  `M ≤ formsOver P k (K1 𝔫) O` over a finite `ℤ_[p]`-DVR `O` and embedding `ι : O →+* ℂ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The finite set of primes dividing both `p` and the level `𝔫` (support of `pPartIdeal p 𝔫`). -/
def pPrimesOfLevel (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in
  (narrowRayModulus 𝔫).support.filter fun v ↦ (p : 𝓞 F) ∈ v.asIdeal

theorem pPrimesOfLevel_dvd (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∀ v ∈ pPrimesOfLevel p 𝔫, v.asIdeal ∣ 𝔫.1 := by
  classical
  intro v hv
  exact (Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp (Finset.mem_filter.mp hv).1

/-- **Frozen seam `S-#3`** (`T-ORD`, Phase II Wave 0): DK21 Theorem 5.1 ordinary cuspidality
criterion for all primes `p` (including `p = 2`) and all totally real fields `F` (`[F : ℚ] ≥ 1`),
parallel weight `k ≥ 2`. -/
structure OrdinaryCuspidalityProp : Prop where
  /-- `p`-ordinary projection on `formsOver P k (K1 𝔫) R` lands in `cuspFormsOver P k (K1 𝔫) R`
  whenever every complex specialization has vanishing normalized constant terms on
  `CuspPUnram p 𝔫 = C_∞(𝔓, 𝔫)`. -/
  cuspidal_of_ordProjFormsOver :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰)
      (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
      [Finite (R ⧸ I)],
      ((p : ℕ) : R) ∈ I →
      (∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0) →
      ∀ [Module.Finite R (formsOver P k (K1 𝔫) R)]
        (hstab : ∀ c ∈ formsOver P k (K1 𝔫) R,
          heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (pPrimesOfLevel p 𝔫) c ∈
            formsOver P k (K1 𝔫) R)
        (c : formsOver P k (K1 𝔫) R),
      (∀ φ : R →+* ℂ, ∃ f ∈ ModularForms k (K1 𝔫),
        qExp P k f = QExpansion.map φ c.1 ∧
        ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) →
      (ordProjQ I k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Rˣ) (pPrimesOfLevel p 𝔫)
        (formsOver P k (K1 𝔫) R) hstab c).1 ∈ cuspFormsOver P k (K1 𝔫) R
  /-- `p`-ordinary projection `ordProjForms` on `formsOverChar P k 𝔫 R ψ` lands in
  `cuspFormsOverChar P k 𝔫 R ψ` whenever every complex specialization vanishes on
  `CuspPUnram p 𝔫`. -/
  cuspidal_of_ordProjFormsOverChar :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
      (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
      [Finite (R ⧸ I)],
      ((p : ℕ) : R) ∈ I →
      (∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0) →
      ∀ (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) [Module.Finite R (formsOverChar P k 𝔫 R ψ)]
        (c : formsOverChar P k 𝔫 R ψ),
      (∀ (φ : R →+* ℂ) (f : AdelicFn F),
        f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
        qExp P k f = QExpansion.map φ c.1 →
        ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) →
      (ordProjForms P I (by omega : 1 ≤ k) 𝔫 ψ (pPrimesOfLevel p 𝔫)
        (pPrimesOfLevel_dvd p 𝔫) c).1 ∈ cuspFormsOverChar P k 𝔫 R ψ
  /-- Analytic complex form of DK21 Theorem 5.1: any form `f ∈ ModularForms k (K1 𝔫)` whose
  `q`-expansion arises from a `U_𝔓`-bijective submodule `M ≤ formsOver P k (K1 𝔫) O` over a
  finite `ℤ_[p]`-DVR `O` (via `ι : O →+* ℂ`) and whose normalized constant terms vanish on
  `CuspPUnram p 𝔫` is a cusp form in `CuspForms k (K1 𝔫)`. -/
  cuspidal_of_ordinary_complex :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰)
      (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ι : O →+* ℂ)
      (M : Submodule O (QExpansion F O)),
      M ≤ formsOver P k (K1 𝔫) O →
      Set.BijOn (heckeQProd k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* Oˣ) (pPrimesOfLevel p 𝔫))
        (M : Set (QExpansion F O)) (M : Set (QExpansion F O)) →
      ∀ c ∈ M, ∀ f ∈ ModularForms k (K1 𝔫),
        qExp P k f = QExpansion.map ι c →
        (∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0) →
        f ∈ CuspForms k (K1 𝔫)

end Lib.HilbertModularForms
