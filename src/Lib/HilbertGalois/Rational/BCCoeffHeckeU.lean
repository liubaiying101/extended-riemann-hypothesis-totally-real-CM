module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
import Mathlib.Algebra.Order.Star.Int

/-!
# `U_w`-eigen relation of `bcCoeff` at primes `w ∣ ℓ`

If `ε` is completely multiplicative with `ε(ℓ) = 0`, `b(ℓ m) = c b(m)` for all `m`, and `w ∋ ℓ`
has `N w = ℓ`, then `bcCoeff (𝔪 w) = c · bcCoeff 𝔪` (only `r` prime to `ℓ` contribute, and for
those `(r) ∣ 𝔪 w ↔ (r) ∣ 𝔪`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Lib.HilbertModularForms
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private theorem absNorm_span_natCast_quadU {d : ℕ} (hd : d.Prime) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (realQuadField d))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton,
    show ((n : ℕ) : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) n by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd,
    ← Nat.cast_pow, Int.natAbs_natCast]

private theorem coprime_span_of_not_dvdU {d ℓ : ℕ} (hℓ : ℓ.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hwℓ : (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal) {r : ℕ} (hr : ¬ ℓ ∣ r) :
    IsCoprime (Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))}) w.asIdeal := by
  obtain ⟨s, t, hst⟩ := (Nat.isCoprime_iff_coprime.mpr
    (hℓ.coprime_iff_not_dvd.mpr hr) : IsCoprime (ℓ : ℤ) (r : ℤ))
  have h1 : (t : 𝓞 (realQuadField d)) * (r : 𝓞 (realQuadField d)) +
      (s : 𝓞 (realQuadField d)) * (ℓ : 𝓞 (realQuadField d)) = 1 := by
    exact_mod_cast (by linarith : t * (r : ℤ) + s * (ℓ : ℤ) = 1)
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, ← h1]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hwℓ))

theorem bcCoeff_mul_ell {d k ℓ : ℕ} (hd : d.Prime) (hℓ : ℓ.Prime) (ε b : ℕ → ℂ)
    (hmul : ∀ m n : ℕ, ε (m * n) = ε m * ε n) (hεℓ : ε ℓ = 0) (c : ℂ)
    (hb : ∀ m : ℕ, b (ℓ * m) = c * b m) (w : HeightOneSpectrum (𝓞 (realQuadField d)))
    (hwℓ : (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal) (hwN : Ideal.absNorm w.asIdeal = ℓ)
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    bcCoeff d k ε b (𝔪 * primeIdeal0 w) = c * bcCoeff d k ε b 𝔪 := by
  classical
  have hN0 : Ideal.absNorm 𝔪.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2)
  have hNmul : Ideal.absNorm (𝔪 * primeIdeal0 w).1 = Ideal.absNorm 𝔪.1 * ℓ := by
    rw [Submonoid.coe_mul, primeIdeal0_val, map_mul Ideal.absNorm, hwN]
  have hε_zero : ∀ r : ℕ, ℓ ∣ r → ε r = 0 := by
    rintro r ⟨m, rfl⟩
    rw [hmul, hεℓ, zero_mul]
  let S₁ := (Nat.divisors (Ideal.absNorm (𝔪 * primeIdeal0 w).1)).filter
    (fun r : ℕ ↦ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ (𝔪 * primeIdeal0 w).1)
  let S₂ := (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
    (fun r : ℕ ↦ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1)
  have hfilter_eq : S₁.filter (fun r : ℕ ↦ ¬ ℓ ∣ r) = S₂.filter (fun r : ℕ ↦ ¬ ℓ ∣ r) := by
    ext r
    dsimp only [S₁, S₂]
    simp only [Finset.mem_filter, Nat.mem_divisors, Submonoid.coe_mul, primeIdeal0_val,
      map_mul Ideal.absNorm, hwN]
    refine ⟨fun ⟨⟨⟨hrN, _⟩, hrd⟩, hnr⟩ ↦ ?_, fun ⟨⟨⟨hrN, _⟩, hrd⟩, hnr⟩ ↦ ?_⟩
    · exact ⟨⟨⟨(hℓ.coprime_iff_not_dvd.mpr hnr).symm.dvd_of_dvd_mul_right hrN, hN0⟩,
        (coprime_span_of_not_dvdU hℓ hwℓ hnr).dvd_of_dvd_mul_right hrd⟩, hnr⟩
    · exact ⟨⟨⟨dvd_mul_of_dvd_left hrN ℓ, mul_ne_zero hN0 hℓ.ne_zero⟩,
        dvd_mul_of_dvd_left hrd w.asIdeal⟩, hnr⟩
  have hLHS : bcCoeff d k ε b (𝔪 * primeIdeal0 w) =
      ∑ r ∈ S₁.filter (fun r : ℕ ↦ ¬ ℓ ∣ r),
        ε r * (r : ℂ) ^ (k - 1) * b (Ideal.absNorm (𝔪 * primeIdeal0 w).1 / r ^ 2) := by
    unfold bcCoeff
    symm
    exact Finset.sum_filter_of_ne fun r _ hne ↦ by
      by_contra h
      exact hne (by simp [hε_zero r h])
  have hRHS : bcCoeff d k ε b 𝔪 =
      ∑ r ∈ S₂.filter (fun r : ℕ ↦ ¬ ℓ ∣ r),
        ε r * (r : ℂ) ^ (k - 1) * b (Ideal.absNorm 𝔪.1 / r ^ 2) := by
    unfold bcCoeff
    symm
    exact Finset.sum_filter_of_ne fun r _ hne ↦ by
      by_contra h
      exact hne (by simp [hε_zero r h])
  rw [hLHS, hRHS, hfilter_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  dsimp only [S₂] at hr
  simp only [Finset.mem_filter] at hr
  have hr2_dvd : r ^ 2 ∣ Ideal.absNorm 𝔪.1 := by
    rw [← absNorm_span_natCast_quadU hd]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hr.1.2)
  have hdiv_eq : Ideal.absNorm (𝔪 * primeIdeal0 w).1 / r ^ 2 = ℓ * (Ideal.absNorm 𝔪.1 / r ^ 2) := by
    rw [hNmul, mul_comm, Nat.mul_div_assoc ℓ hr2_dvd]
  rw [hdiv_eq, hb]
  ring

end Lib.HilbertGalois.Rational
