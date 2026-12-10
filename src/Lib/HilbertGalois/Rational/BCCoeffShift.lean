module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.SaitoShintaniDefs
import Lib.HilbertGalois.Rational.BCCoeffHeckeT
import Lib.HilbertGalois.Rational.BCCoeffHeckeU
import Mathlib.Tactic.TypeStar

/-!
# Hecke recursions for the `𝔭_d`-shifted coefficients `bcShift`

For a prime `w ≠ w_d`, `bcShift (𝔪 w) = bcCoeff ((𝔪 / w_d) w)` etc., so `bcShift` inherits the
`T_w`-recursion (`w ∤ 𝔫_d`) and the `U_w`-relation (`w ∣ ℓ`) of `bcCoeff`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

theorem idealDiv_eq_of_eq_mul {F : Type*} [Field F] [NumberField F]
    {𝔪 𝔮 𝔯 : (Ideal (𝓞 F))⁰} (h : 𝔪 = 𝔮 * 𝔯) : idealDiv 𝔪 𝔮 = 𝔯 := by
  have hd : 𝔮.1 ∣ 𝔪.1 := ⟨𝔯.1, by rw [h]; rfl⟩
  have h2 := idealDiv_spec hd
  apply Subtype.ext
  have h3 : 𝔮.1 * (idealDiv 𝔪 𝔮).1 = 𝔮.1 * 𝔯.1 := by
    have := congrArg Subtype.val (h2.symm.trans h)
    simpa using this
  exact mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2) h3

theorem heightOne_dvd_mul_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {w w' : HeightOneSpectrum R} (hne : w ≠ w') {I : Ideal R} :
    w.asIdeal ∣ I * w'.asIdeal ↔ w.asIdeal ∣ I := by
  refine ⟨fun h ↦ ?_, fun h ↦ dvd_mul_of_dvd_left h _⟩
  rcases (Ideal.prime_of_isPrime w.ne_bot w.isPrime).dvd_or_dvd h with h | h
  · exact h
  · exact absurd (HeightOneSpectrum.ext
      (w'.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp h)).symm) hne

variable {d k : ℕ} {ε b : ℕ → ℂ} {wd w : HeightOneSpectrum (𝓞 (realQuadField d))}

theorem bcShift_mul_of_dvd (hne : w ≠ wd) {𝔪 : (Ideal (𝓞 (realQuadField d)))⁰}
    (h : wd.asIdeal ∣ 𝔪.1) :
    bcShift d k ε b wd (𝔪 * primeIdeal0 w) =
      bcCoeff d k ε b (idealDiv 𝔪 (primeIdeal0 wd) * primeIdeal0 w) := by
  have hA := idealDiv_spec (𝔮 := primeIdeal0 wd) h
  have h1 : wd.asIdeal ∣ (𝔪 * primeIdeal0 w).1 := by
    rw [Submonoid.coe_mul]; exact dvd_mul_of_dvd_left h _
  have h2 : idealDiv (𝔪 * primeIdeal0 w) (primeIdeal0 wd) =
      idealDiv 𝔪 (primeIdeal0 wd) * primeIdeal0 w :=
    idealDiv_eq_of_eq_mul (by conv_lhs => rw [hA]; rw [mul_assoc])
  let _ := hne
  simp only [bcShift, h1, ↓reduceIte, h2]

theorem bcShift_mul_of_not_dvd (hne : w ≠ wd) {𝔪 : (Ideal (𝓞 (realQuadField d)))⁰}
    (h : ¬ wd.asIdeal ∣ 𝔪.1) : bcShift d k ε b wd (𝔪 * primeIdeal0 w) = 0 := by
  have h1 : ¬ wd.asIdeal ∣ (𝔪 * primeIdeal0 w).1 := by
    rw [Submonoid.coe_mul]; exact fun h' ↦ h ((heightOne_dvd_mul_iff (Ne.symm hne)).mp h')
  simp only [bcShift, h1, ↓reduceIte]

open Classical in
/-- `T_w`-recursion of `bcShift` at primes `w ∤ 𝔫_d`, `w ≠ w_d`. -/
theorem bcShift_heckeT_rec (hd : d.Prime) {𝔫 : (Ideal (𝓞 ℚ))⁰} {O' : Type*}
    [CommRing O'] (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (a : HeightOneSpectrum (𝓞 ℚ) → O') (hε : IsBCChar d 𝔫 ι ψ ε)
    (hb : IsRatHeckeSeq k 𝔫 ι ψ a b) (hw : ¬ w.asIdeal ∣ (liftLevel d 𝔫).1) (hne : w ≠ wd)
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    bcShift d k ε b wd (𝔪 * primeIdeal0 w) +
        (if w.asIdeal ∣ 𝔪.1 then
          ι (charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal) * (Ideal.absNorm w.asIdeal : ℂ) ^ (k - 1) *
            bcShift d k ε b wd (idealDiv 𝔪 (primeIdeal0 w))
        else 0) =
      ι (liftedEigenvalue k 𝔫 ψ a d w) * bcShift d k ε b wd 𝔪 := by
  classical
  by_cases h : wd.asIdeal ∣ 𝔪.1
  · set A := idealDiv 𝔪 (primeIdeal0 wd) with hAdef
    have hA : 𝔪 = primeIdeal0 wd * A := idealDiv_spec h
    have h3 : w.asIdeal ∣ 𝔪.1 ↔ w.asIdeal ∣ A.1 := by
      rw [hA, Submonoid.coe_mul, mul_comm]; exact heightOne_dvd_mul_iff hne
    have hrec := bcCoeff_heckeT_rec hd ι ψ a ε b hε hb w hw A
    rw [bcShift_mul_of_dvd hne h, ← hAdef]
    have hS : bcShift d k ε b wd 𝔪 = bcCoeff d k ε b A := by
      simp only [bcShift, h, ↓reduceIte, ← hAdef]
    rw [hS]
    by_cases hw𝔪 : w.asIdeal ∣ 𝔪.1
    · have hwA := h3.mp hw𝔪
      set B := idealDiv A (primeIdeal0 w) with hBdef
      have hB : A = primeIdeal0 w * B := idealDiv_spec hwA
      have hD : idealDiv 𝔪 (primeIdeal0 w) = primeIdeal0 wd * B :=
        idealDiv_eq_of_eq_mul (by rw [hA, hB]; ac_rfl)
      have hwdD : wd.asIdeal ∣ (primeIdeal0 wd * B).1 := ⟨B.1, rfl⟩
      have hDD : idealDiv (primeIdeal0 wd * B) (primeIdeal0 wd) = B := idealDiv_eq_of_eq_mul rfl
      have hS2 : bcShift d k ε b wd (idealDiv 𝔪 (primeIdeal0 w)) = bcCoeff d k ε b B := by
        rw [hD]; simp only [bcShift, hwdD, ↓reduceIte, hDD]
      simp only [hw𝔪, ↓reduceIte, hS2]
      simp only [hwA, ↓reduceIte] at hrec
      exact hrec
    · have hwA : ¬ w.asIdeal ∣ A.1 := fun h' ↦ hw𝔪 (h3.mpr h')
      simp only [hw𝔪, ↓reduceIte]
      simp only [hwA, ↓reduceIte] at hrec
      exact hrec
  · rw [bcShift_mul_of_not_dvd hne h]
    have hS : bcShift d k ε b wd 𝔪 = 0 := by simp only [bcShift, h, ↓reduceIte]
    rw [hS, mul_zero]
    by_cases hw𝔪 : w.asIdeal ∣ 𝔪.1
    · have hD := idealDiv_spec (𝔮 := primeIdeal0 w) hw𝔪
      have hnd : ¬ wd.asIdeal ∣ (idealDiv 𝔪 (primeIdeal0 w)).1 := fun h' ↦
        h (by rw [hD, Submonoid.coe_mul]; exact dvd_mul_of_dvd_right h' _)
      simp only [hw𝔪, ↓reduceIte, bcShift, hnd, mul_zero, add_zero]
    · simp only [hw𝔪, ↓reduceIte, add_zero]

/-- `U_w`-relation of `bcShift` at primes `w ∣ ℓ` (`w ≠ w_d`, `N w = ℓ`). -/
theorem bcShift_mul_ell (hd : d.Prime) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hmul : ∀ m n : ℕ, ε (m * n) = ε m * ε n) (hεℓ : ε ℓ = 0) (c : ℂ)
    (hb : ∀ m : ℕ, b (ℓ * m) = c * b m) (hwℓ : (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal)
    (hwN : Ideal.absNorm w.asIdeal = ℓ) (hne : w ≠ wd) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    bcShift d k ε b wd (𝔪 * primeIdeal0 w) = c * bcShift d k ε b wd 𝔪 := by
  classical
  by_cases h : wd.asIdeal ∣ 𝔪.1
  · rw [bcShift_mul_of_dvd hne h, bcCoeff_mul_ell hd hℓ ε b hmul hεℓ c hb w hwℓ hwN]
    simp only [bcShift, h, ↓reduceIte]
  · rw [bcShift_mul_of_not_dvd hne h]
    simp only [bcShift, h, ↓reduceIte, mul_zero]

end Lib.HilbertGalois.Rational
