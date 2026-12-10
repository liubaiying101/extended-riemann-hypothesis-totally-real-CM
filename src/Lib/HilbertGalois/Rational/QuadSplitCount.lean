module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Number of ideals of prime norm in `K_d`

`quadSplitCount d q = #{𝔞 ⊆ 𝓞 K_d : N 𝔞 = q}` equals `2`, `0`, `1` in the split, inert, ramified
cases. (An ideal of prime norm `q` is prime, contains `q`, hence divides `(q)`.)
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace Lib.HilbertGalois.Rational

private lemma prime_dvd_span_of_absNorm_eq {d q : ℕ} (hq : q.Prime)
    {𝔞 : Ideal (𝓞 (realQuadField d))} (h𝔞 : Ideal.absNorm 𝔞 = q) :
    Prime 𝔞 ∧ 𝔞 ∣ Ideal.span {(q : 𝓞 (realQuadField d))} := by
  have hirr : Irreducible (Ideal.absNorm 𝔞) := by
    rw [h𝔞]
    exact (Nat.irreducible_iff_nat_prime _).mpr hq
  refine ⟨UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm hirr), ?_⟩
  rw [Ideal.dvd_span_singleton, ← h𝔞]
  exact Ideal.absNorm_mem 𝔞

private lemma eq_of_prime_dvd_heightOne {R : Type*} [CommRing R] [IsDedekindDomain R]
    {𝔞 : Ideal R} (h𝔞 : Prime 𝔞) {w : HeightOneSpectrum R} (hdvd : 𝔞 ∣ w.asIdeal) :
    𝔞 = w.asIdeal := by
  have hw : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  rcases hdvd with ⟨J, hJ⟩
  rcases hw.irreducible.isUnit_or_isUnit hJ with h | h
  · exact absurd h h𝔞.not_isUnit
  · rw [Ideal.isUnit_iff.mp h, Ideal.mul_top] at hJ
    exact hJ.symm

theorem quadSplitCount_of_split {d q : ℕ} (hq : q.Prime)
    {w w' : HeightOneSpectrum (𝓞 (realQuadField d))} (hne : w' ≠ w)
    (hqww : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal * w'.asIdeal)
    (hNw : Ideal.absNorm w.asIdeal = q) (hNw' : Ideal.absNorm w'.asIdeal = q) :
    quadSplitCount d q = 2 := by
  classical
  rw [quadSplitCount, Nat.subtype_card {w.asIdeal, w'.asIdeal}]
  · exact Finset.card_pair fun h ↦ hne (HeightOneSpectrum.ext h.symm)
  · intro 𝔞
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ hNw) (fun h ↦ h ▸ hNw'), fun h ↦ ?_⟩
    obtain ⟨hprime, hdvd⟩ := prime_dvd_span_of_absNorm_eq hq h
    rw [hqww] at hdvd
    exact (hprime.dvd_or_dvd hdvd).imp
      (eq_of_prime_dvd_heightOne hprime) (eq_of_prime_dvd_heightOne hprime)

theorem quadSplitCount_of_inert {d q : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hqw : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal)
    (hNw : Ideal.absNorm w.asIdeal = q ^ 2) :
    quadSplitCount d q = 0 := by
  rw [quadSplitCount]
  refine @Nat.card_of_isEmpty _ ⟨fun ⟨𝔞, h𝔞⟩ ↦ ?_⟩
  obtain ⟨hprime, hdvd⟩ := prime_dvd_span_of_absNorm_eq hq h𝔞
  rw [hqw] at hdvd
  have heq : 𝔞 = w.asIdeal := eq_of_prime_dvd_heightOne hprime hdvd
  have hq2 : q = q ^ 2 := h𝔞.symm.trans ((congrArg Ideal.absNorm heq).trans hNw)
  nlinarith [hq.two_le]

theorem quadSplitCount_of_ram {d q : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hqw : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal ^ 2)
    (hNw : Ideal.absNorm w.asIdeal = q) :
    quadSplitCount d q = 1 := by
  classical
  rw [quadSplitCount, Nat.subtype_card {w.asIdeal}]
  · exact Finset.card_singleton w.asIdeal
  · intro 𝔞
    simp only [Finset.mem_singleton]
    refine ⟨fun h ↦ h ▸ hNw, fun h ↦ ?_⟩
    obtain ⟨hprime, hdvd⟩ := prime_dvd_span_of_absNorm_eq hq h
    rw [hqw, sq] at hdvd
    exact eq_of_prime_dvd_heightOne hprime ((hprime.dvd_or_dvd hdvd).elim id id)

end Lib.HilbertGalois.Rational
