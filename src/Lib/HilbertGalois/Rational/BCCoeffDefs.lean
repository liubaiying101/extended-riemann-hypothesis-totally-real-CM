module

public import Lib.HilbertGalois.Rational.DLevel
import Mathlib.Tactic.TypeStar

/-!
# Base-change `q`-expansion coefficients and the theta-kernel lift property

* `ratCoeff P k g n`: the `n`-th DK `q`-expansion coefficient of `g : AdelicFn ℚ` (`0` at `n = 0`).
* `quadSplitCount d q`: the number of integral ideals of `𝓞 K_d` of absolute norm `q`.
* `bcCoeff d k ε b 𝔪 = ∑_{r ∣ N 𝔪, (r) ∣ 𝔪} ε(r) r^{k-1} b(N 𝔪 / r²)`: the predicted Doi–Naganuma
  (Zagier 1975, Kudla 1978) coefficient of the base change lift at an ideal `𝔪` of `K_d`.
* `IsBCChar`: `ε` is completely multiplicative with `ε(1) = 1` and
  `ε(q) = (#{𝔞 : N 𝔞 = q} - 1) · ψ(q)` at primes `q ∤ 𝔫` (i.e. `ε = χ_{K_d} · ψ` there).
* `IsRatHeckeSeq`: the coefficient recursion `b(q m) + [q ∣ m] ψ(q) q^{k-1} b(m / q) = a(q) b(m)`
  satisfied by a `T_q`-eigenform at all `q ∤ 𝔫`.
* `bcShift`: the `𝔭_d`-shifted coefficient `[w_d ∣ 𝔪] bcCoeff (𝔪 / w_d)`.
* `KernelLiftProp`: explicit theta-kernel lift property with coefficients `C₁ bcCoeff + C₂ bcShift`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- The `n`-th DK `q`-expansion coefficient of `g : AdelicFn ℚ` at the ideal `(n)` (`0` if `n = 0`). -/
def ratCoeff (P : PolarizationData ℚ) (k : ℤ) (g : AdelicFn ℚ) (n : ℕ) : ℂ :=
  if h : n = 0 then 0 else
    (qExp P k g).coeff ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast h)⟩

/-- Number of integral ideals of `𝓞 K_d` of absolute norm `q` (`2`, `0`, `1` for a rational prime
`q` split, inert, ramified in `K_d`). -/
def quadSplitCount (d q : ℕ) : ℕ :=
  Nat.card {𝔞 : Ideal (𝓞 (realQuadField d)) // Ideal.absNorm 𝔞 = q}

/-- Predicted Doi–Naganuma coefficient `∑_{r ∣ N 𝔪, (r) ∣ 𝔪} ε(r) r^{k-1} b(N 𝔪 / r²)`. -/
def bcCoeff (d k : ℕ) (ε b : ℕ → ℂ) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) : ℂ :=
  open Classical in
  ∑ r ∈ (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
      (fun r : ℕ ↦ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1),
    ε r * (r : ℂ) ^ (k - 1) * b (Ideal.absNorm 𝔪.1 / r ^ 2)

/-- The `𝔭_d`-shifted coefficient `[w_d ∣ 𝔪] · bcCoeff (𝔪 / w_d)` (old form at the Iwahori level). -/
def bcShift (d k : ℕ) (ε b : ℕ → ℂ) (wd : HeightOneSpectrum (𝓞 (realQuadField d)))
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) : ℂ :=
  open Classical in
  if wd.asIdeal ∣ 𝔪.1 then bcCoeff d k ε b (idealDiv 𝔪 (primeIdeal0 wd)) else 0

/-- `ε` is a base-change weight: completely multiplicative, `ε(1) = 1`, and
`ε(q) = (#{𝔞 : N 𝔞 = q} - 1) · ψ(q)` at every prime `q ∤ 𝔫`. -/
def IsBCChar (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) {O' : Type*} [CommRing O'] (ι : O' →+* ℂ)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (ε : ℕ → ℂ) : Prop :=
  ε 1 = 1 ∧ (∀ m n : ℕ, ε (m * n) = ε m * ε n) ∧
    ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      ε (Ideal.absNorm v.asIdeal) =
        ((quadSplitCount d (Ideal.absNorm v.asIdeal) : ℂ) - 1) * ι (charOnIdeal ψ v.asIdeal)

/-- The `T_q`-eigenform coefficient recursion at every prime `q = N v ∤ 𝔫`. -/
def IsRatHeckeSeq (k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) {O' : Type*} [CommRing O'] (ι : O' →+* ℂ)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a : HeightOneSpectrum (𝓞 ℚ) → O') (b : ℕ → ℂ) :
    Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → ∀ m : ℕ,
    b (Ideal.absNorm v.asIdeal * m) +
        (if Ideal.absNorm v.asIdeal ∣ m then
          ι (charOnIdeal ψ v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1) *
            b (m / Ideal.absNorm v.asIdeal)
        else 0) =
      ι (a v) * b m

/-- **Wave-2 contract (explicit Doi–Naganuma / Zagier / Kudla theta-kernel lift):** every
`T`/`U_ℓ`-eigenform `g ∈ S_k(𝔫, ψ)` over `ℚ` has a lift `F ∈ S_k(𝔫 d 𝓞_{K_d}, ψ ∘ N)` over `K_d`
whose DK `q`-expansion coefficients are `C₁ · bcCoeff + C₂ · bcShift` at the prime `w_d ∋ d`
(`b = ratCoeff P k g`, `(C₁, C₂) ≠ (0, 0)`). -/
def KernelLiftProp : Prop :=
  ∀ {d ℓ k T : ℕ} [Fact ℓ.Prime], Odd ℓ →
    [NumberField.IsTotallyReal (realQuadField d)] →
    Odd k → 3 ≤ k →
    ∀ (𝔫 : (Ideal (𝓞 ℚ))⁰),
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d →
    ∀ {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
      [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
      (ι : O' →+* ℂ), Function.Injective ι →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (P : PolarizationData ℚ) (g : AdelicFn ℚ),
    g ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) →
    ∀ (a α : HeightOneSpectrum (𝓞 ℚ) → O'),
    (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) g = ι (a v) • g) →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) g = ι (α v) • g) →
    ∃ (P' : PolarizationData (realQuadField d)) (ε : ℕ → ℂ) (C₁ C₂ : ℂ)
      (wd : HeightOneSpectrum (𝓞 (realQuadField d))) (F : AdelicFn (realQuadField d)),
      IsBCChar d 𝔫 ι ψ ε ∧ ε ℓ = 0 ∧ (d : 𝓞 (realQuadField d)) ∈ wd.asIdeal ∧
      (C₁ ≠ 0 ∨ C₂ ≠ 0) ∧
      F ∈ CuspFormsChar (k : ℤ) (liftLevel d (dLevel d 𝔫))
        ((Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ))) ∧
      ∀ 𝔪 : (Ideal (𝓞 (realQuadField d)))⁰,
        (qExp P' (k : ℤ) F).coeff 𝔪 = C₁ * bcCoeff d k ε (ratCoeff P (k : ℤ) g) 𝔪 +
          C₂ * bcShift d k ε (ratCoeff P (k : ℤ) g) wd 𝔪

end Lib.HilbertGalois.Rational
