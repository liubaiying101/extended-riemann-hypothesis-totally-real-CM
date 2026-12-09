module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.TypeStar

/-!
# Multiplicity of a height-one prime in an ideal of a Dedekind domain

`multiplicity w I` (for `w : HeightOneSpectrum R`, `I ≠ ⊥`) increases by one under `I ↦ I * w`,
is unchanged under `I ↦ I * w` for `w' ≠ w`, and is `≥ 1` iff `w ∣ I`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain

namespace Lib.HilbertGalois.Rational

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem multiplicity_mul_self (w : HeightOneSpectrum R) {I : Ideal R} (hI : I ≠ ⊥) :
    multiplicity w.asIdeal (I * w.asIdeal) = multiplicity w.asIdeal I + 1 := by
  have hw : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  have hfin : FiniteMultiplicity w.asIdeal (I * w.asIdeal) :=
    FiniteMultiplicity.of_prime_left hw (mul_ne_zero hI w.ne_bot)
  rw [multiplicity_mul hw hfin, hw.irreducible.multiplicity_self]

theorem multiplicity_mul_of_ne {w w' : HeightOneSpectrum R} (hne : w' ≠ w) {I : Ideal R}
    (hI : I ≠ ⊥) :
    multiplicity w'.asIdeal (I * w.asIdeal) = multiplicity w'.asIdeal I := by
  have hw : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  have hw' : Prime w'.asIdeal := Ideal.prime_of_isPrime w'.ne_bot w'.isPrime
  have hfin : FiniteMultiplicity w'.asIdeal (I * w.asIdeal) :=
    FiniteMultiplicity.of_prime_left hw' (mul_ne_zero hI w.ne_bot)
  have hndvd : ¬ w'.asIdeal ∣ w.asIdeal := by
    intro hdvd
    rw [Prime.dvd_prime_iff_associated hw' hw, associated_iff_eq] at hdvd
    exact hne (HeightOneSpectrum.ext hdvd)
  rw [multiplicity_mul hw' hfin, multiplicity_eq_zero_of_not_dvd hndvd, add_zero]

theorem dvd_iff_one_le_multiplicity (w : HeightOneSpectrum R) {I : Ideal R} (hI : I ≠ ⊥) :
    w.asIdeal ∣ I ↔ 1 ≤ multiplicity w.asIdeal I := by
  have hw : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  have hfin : FiniteMultiplicity w.asIdeal I := FiniteMultiplicity.of_prime_left hw hI
  rw [← dvd_iff_multiplicity_pos hfin]
  omega

end Lib.HilbertGalois.Rational
