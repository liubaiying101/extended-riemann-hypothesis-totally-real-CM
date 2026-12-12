module

public import Lib.CM.FormalGroup.PrimeNotation
public import New.Reduction.Data.GeneralAdmissibleData

/-!
# Prime-by-prime divisibility measures

This file defines numbers that measure, prime by prime, how divisible the chain of theta lifts on
source forms must be, together with the classes of primes and collision sums in the local proof.

The infinite places of E form the set `D.Φ`. The a-places (`New.General.Data.aPlaces`) and the
b-places (`New.General.Data.bPlaces`) are part of the data. The numbers m (of lifts), k, x, x₁, b
and the long order a = xb (`New.General.Data.a`) are those of `New.General.Data`. The partner of an
infinite place at a prime `p` depends on a `p`-adic place `[PadicPlace p]` of `ℂ`
(`New.General.Parameters.partner`), so the measures below take `[Fact p.Prime] [PadicPlace p]`.

## Main definitions and results

* `New.General.Data.localPrimeSum`: the exponent asked at p for a height y at an infinite place σ.
* `New.General.Data.localPrimeSumTotal`, `New.General.Data.gain`: the sum of these exponents over
  all infinite places, and the total exponent asked of the m lifts.
* `New.General.Data.localPrimeSumOfEmb`, `New.General.Data.localPrimeSumTotalOfEmb`,
  `New.General.Data.gainOfEmb`: the same numbers for an explicit embedding of
  `P.N_gal D.towerExp` into `PadicAlgCl p`; `New.General.Data.localPrimeSum_eq_ofEmb`,
  `New.General.Data.localPrimeSumTotal_eq_ofEmb`, `New.General.Data.gain_eq_ofEmb` compare them.
* `New.General.Data.IsSmallNonsplit`, `New.General.Data.IsPlusMinusOneModLifts`,
  `New.General.Data.IsExceptional`: the classes of primes in the local proof;
  `New.General.Data.o₀`: the base orbit length of `P.cFM D.towerExp p`.
* `New.General.Data.loss`: the unit of the allowed losses at a non-split prime p < x₁;
  `New.General.Data.lossAtD`: the extra allowed loss at the ramified prime `p = d`.
* `New.General.Data.ceilLogLifts`, `New.General.Data.transferExponent`,
  `New.General.Data.collisionExponent`: the base-p logarithm of m rounded up, and the exponents ν_p
  and j_p in the local divisibility argument.
* `New.General.Data.IsCollision`, `New.General.Data.collisionSum`: collisions of a-places outside a
  set `ev` and the sum of a/p^e over them.

Notions from other files:
* `New.General.Parameters`: the fixed parameters, among them the modulus `q₀` and the prime `d`.
* `New.piPrimeValuation`, `New.positivePartnerExponents`: the valuation v(π_p) and the set I_p of
  positive partner exponents at p.

## Role in the proof

These measures are used in `New.Derivatives.Sharpness.NearPairs`, `New.UpperBound.Size.Estimates`,
`New.UpperBound.Divisibility.JetExponent`, `New.UpperBound.Divisibility.LocalDivisibility` and
`New.OneLift.HeckeValues.TwistedValueHeights`.
-/

@[expose] public section
open New

noncomputable section

namespace New.General.Data

variable {P : Parameters} (D : Data P) (p : ℕ)

/-- The prime sum s_p(y, σ) = v(π_p) ∑_{e ∈ I_p} (y/p^e − w(partner_e(σ)))⁺ for a fixed
`p`-adic embedding `[PadicPlace p]`. Here v(π_p) is `New.piPrimeValuation` (1/2 if p = d, and 1
otherwise), I_p is `New.positivePartnerExponents`, w is `New.Data.weight`, and `partner_e` is
`P.partner D.towerExp p e`. -/
def localPrimeSum [Fact p.Prime] [PadicPlace p] (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (P.partner D.towerExp p e σ))⁺ else 0

/-- The total F(p) = ∑_σ s_p(w(σ), σ) of the prime sums s_p = `New.Data.localPrimeSum` p over the
infinite places σ, with w = `New.Data.weight`. -/
def localPrimeSumTotal [Fact p.Prime] [PadicPlace p] : ℝ :=
  ∑ σ : D.Φ, D.localPrimeSum p (D.weight σ) σ

/-- The divisibility asked of the chain of m lifts at p: gain(p) = m(∑_τ s_p(a, τ) + k F(p)). The
sum runs over the a-places τ (`New.Data.aPlaces`), s_p is `New.Data.localPrimeSum` p and F(p) is
`New.Data.localPrimeSumTotal` p. -/
def gain [Fact p.Prime] [PadicPlace p] : ℝ :=
  D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)

/-- Explicit-embedding variant of `localPrimeSum`, depending on `j : P.N_gal D.towerExp →ₐ[ℚ] ℚ̄_p`
via `P.partnerOfEmb`. -/
def localPrimeSumOfEmb [Fact p.Prime] (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p)
    (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (P.partnerOfEmb D.towerExp p e j σ))⁺ else 0

/-- Explicit-embedding variant of `localPrimeSumTotal`. -/
def localPrimeSumTotalOfEmb [Fact p.Prime] (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p) : ℝ :=
  ∑ σ : D.Φ, D.localPrimeSumOfEmb p j (D.weight σ) σ

/-- Explicit-embedding variant of `gain`. -/
def gainOfEmb [Fact p.Prime] (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p) : ℝ :=
  D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSumOfEmb p j D.a τ + D.k * D.localPrimeSumTotalOfEmb p j)

lemma localPrimeSum_eq_ofEmb [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) (y : ℝ) (σ : D.Φ) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    D.localPrimeSum p y σ = D.localPrimeSumOfEmb p (restrictTo (P.N_gal D.towerExp) ι) y σ := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [localPrimeSum, localPrimeSumOfEmb, P.partner_eq_partnerOfEmb _ ι]

lemma localPrimeSumTotal_eq_ofEmb [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    D.localPrimeSumTotal p = D.localPrimeSumTotalOfEmb p (restrictTo (P.N_gal D.towerExp) ι) := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [localPrimeSumTotal, localPrimeSumTotalOfEmb, D.localPrimeSum_eq_ofEmb p ι]

lemma gain_eq_ofEmb [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    D.gain p = D.gainOfEmb p (restrictTo (P.N_gal D.towerExp) ι) := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [gain, gainOfEmb, D.localPrimeSum_eq_ofEmb p ι, D.localPrimeSumTotal_eq_ofEmb p ι]

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in the quadratic field of the character χ_K = `New.chiK`. -/
abbrev IsSmallNonsplit : Prop := p < D.x₁ ∧ chiK P.d p ≠ 1

/-- The number m of lifts divides p − 1 (truncated at 0) or p + 1; for a prime p, this says
p ≡ ±1 modulo m. -/
def IsPlusMinusOneModLifts : Prop := D.m ∣ p - 1 ∨ D.m ∣ p + 1

open scoped Classical in
/-- The unit of the allowed losses at a non-split p < x₁: f a (log b)²/p, times m if p ≡ ±1 modulo
m. -/
def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

/-- The extra allowed loss at the ramified prime `p = d`: `f m (b + x⁶⁰)`, and `0` at every other
`p`. For `d ≍ x⁴` the correction of the predicted divisibility at `d` is of size `f (b + x⁶⁰)` per
lift, which `D.loss d` (of size `f a (log b)² / d`) does not cover (the loss at `e = 0`). -/
def lossAtD : ℝ := if p = P.d then D.f * D.m * (D.b + D.x ^ 60) else 0

variable {p} in
lemma lossAtD_of_ne (h : p ≠ P.d) : D.lossAtD p = 0 := by simp [lossAtD, h]

lemma lossAtD_nonneg : 0 ≤ D.lossAtD p := by
  unfold lossAtD; split_ifs <;> positivity

/-- The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1). -/
def ceilLogLifts : ℕ := p.clog D.m

/-- The natural number ν_p = 𝔯f(n_m + 𝔯), with 𝔯 = `New.Data.ceilLogLifts` p and f the number of
infinite places of E. Here n_j = k + j(t + 1) (`New.Data.n`) is the rank of the space X_j of stage
j, and m is the number of lifts. -/
def transferExponent : ℕ := D.ceilLogLifts p * D.f * (D.n D.m + D.ceilLogLifts p)

/-- The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E. -/
def collisionExponent : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

/-- The `ι`-dependent base orbit length `o₀ = minimalPeriod (cFM s p) ν₀''` on `Hom(M'', ℂ)`. -/
def o₀ [Fact p.Prime] [PadicPlace p] : ℕ :=
  Function.minimalPeriod (P.cFM D.towerExp p) P.ν₀''

/-- p is exceptional at the `p`-adic place `[PadicPlace p]` if χ_K(p) = −1, p is not ±1 modulo the
number m of lifts, and the base orbit length o₀ = `New.Data.o₀` p is odd and at most
𝔯 = `New.Data.ceilLogLifts` p. -/
def IsExceptional [Fact p.Prime] [PadicPlace p] : Prop :=
  chiK P.d p = -1 ∧ ¬D.IsPlusMinusOneModLifts p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogLifts p

/-- A collision outside ev: e lies in I_p = `New.positivePartnerExponents`, and both τ and its
partner `P.partner D.towerExp p e τ` are a-places not in ev. -/
def IsCollision [Fact p.Prime] [PadicPlace p] (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    P.partner D.towerExp p e τ ∈ D.aPlaces \ ev

open scoped Classical in
/-- The sum of a/p^e over all pairs (τ, e) that are collisions outside ev
(`New.Data.IsCollision`). -/
def collisionSum [Fact p.Prime] [PadicPlace p] (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

end New.General.Data

end
