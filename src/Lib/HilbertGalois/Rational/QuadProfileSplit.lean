module

public import Lib.HilbertGalois.Rational.SplittingPrimes
import Lib.HilbertGalois.Rational.IdealMultiplicity

/-!
# `q`-adic profile of an ideal of `K_d` at a split prime `(q) = w w'`

`v_q(N 𝔪) = v_w(𝔪) + v_{w'}(𝔪)` and `(q^j) ∣ 𝔪 ↔ j ≤ min(v_w(𝔪), v_{w'}(𝔪))`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

theorem qProfile_split {d q : ℕ} (hq : q.Prime)
    {w w' : HeightOneSpectrum (𝓞 (realQuadField d))} (hne : w' ≠ w)
    (hqww : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal * w'.asIdeal)
    (hNw : Ideal.absNorm w.asIdeal = q) (hNw' : Ideal.absNorm w'.asIdeal = q)
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (Ideal.absNorm 𝔪.1).factorization q =
        multiplicity w.asIdeal 𝔪.1 + multiplicity w'.asIdeal 𝔪.1 ∧
      ∀ j : ℕ, Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔪.1 ↔
        j ≤ min (multiplicity w.asIdeal 𝔪.1) (multiplicity w'.asIdeal 𝔪.1) := by
  have h𝔪 : 𝔪.1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using mem_nonZeroDivisors_iff_ne_zero.mp 𝔪.2
  have hfin : ∀ (v : HeightOneSpectrum (𝓞 (realQuadField d))), Ideal.absNorm v.asIdeal = q →
      ∀ {I : Ideal (𝓞 (realQuadField d))}, I ≠ ⊥ → FiniteMultiplicity v.asIdeal I := by
    intro v hv I hI
    have hI_pos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
    obtain ⟨n, hn⟩ := Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, hI_pos⟩
    refine ⟨n, fun hd ↦ hn ?_⟩
    simpa [hv, map_pow] using map_dvd Ideal.absNorm hd
  have hfin_w : FiniteMultiplicity w.asIdeal 𝔪.1 := hfin w hNw h𝔪
  have hfin_w' : FiniteMultiplicity w'.asIdeal 𝔪.1 := hfin w' hNw' h𝔪
  constructor
  · obtain ⟨𝔫₁, h𝔪₁, hndvd_w⟩ := hfin_w.exists_eq_pow_mul_and_not_dvd
    have h𝔫₁ : 𝔫₁ ≠ ⊥ := fun h ↦ by simp [h] at h𝔪₁; exact h𝔪 h𝔪₁
    have hfin_w'₁ : FiniteMultiplicity w'.asIdeal 𝔫₁ := hfin w' hNw' h𝔫₁
    obtain ⟨𝔫, h𝔫₁_eq, hndvd_w'⟩ := hfin_w'₁.exists_eq_pow_mul_and_not_dvd
    have hmul_w' : multiplicity w'.asIdeal 𝔪.1 = multiplicity w'.asIdeal 𝔫₁ := by
      rw [h𝔪₁, mul_comm]
      induction (multiplicity w.asIdeal 𝔪.1) with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc,
          multiplicity_mul_of_ne hne (mul_ne_zero h𝔫₁ (pow_ne_zero k w.ne_bot)), ih]
    have h𝔫 : 𝔫 ≠ ⊥ := fun h ↦ by simp [h] at h𝔫₁_eq; exact h𝔫₁ h𝔫₁_eq
    have hndvd_w_𝔫 : ¬ w.asIdeal ∣ 𝔫 := fun hd ↦
      hndvd_w (h𝔫₁_eq ▸ dvd_mul_of_dvd_right hd _)
    have hnot_q : ¬ q ∣ Ideal.absNorm 𝔫 := by
      intro hq_dvd
      obtain ⟨P, hPmax, hPunder, hPdvd⟩ :=
        Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq 𝔫 hq_dvd
      have hq_mem : (q : 𝓞 (realQuadField d)) ∈ P := by
        have hmem : (q : ℤ) ∈ Ideal.under ℤ P := hPunder ▸ Ideal.mem_span_singleton_self _
        simpa [Ideal.mem_comap] using hmem
      have hPne : P ≠ ⊥ := fun hbot ↦ by
        rw [hbot, Ideal.mem_bot] at hq_mem
        exact hq.ne_zero (by exact_mod_cast hq_mem)
      have hPprime : Prime P := Ideal.prime_of_isPrime hPne hPmax.isPrime
      have hP_dvd_q : P ∣ Ideal.span {(q : 𝓞 (realQuadField d))} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hq_mem)
      rw [hqww, hPprime.dvd_mul] at hP_dvd_q
      rcases hP_dvd_q with hPw | hPw'
      · have hPeq : w.asIdeal = P := w.isMaximal.eq_of_le hPmax.ne_top (Ideal.dvd_iff_le.mp hPw)
        exact hndvd_w_𝔫 (hPeq ▸ hPdvd)
      · have hPeq : w'.asIdeal = P := w'.isMaximal.eq_of_le hPmax.ne_top (Ideal.dvd_iff_le.mp hPw')
        exact hndvd_w' (hPeq ▸ hPdvd)
    have hnorm : Ideal.absNorm 𝔪.1 =
        q ^ (multiplicity w.asIdeal 𝔪.1 + multiplicity w'.asIdeal 𝔪.1) * Ideal.absNorm 𝔫 := by
      conv_lhs => rw [h𝔪₁, h𝔫₁_eq]
      rw [map_mul, map_mul, map_pow, map_pow, hNw, hNw', hmul_w', pow_add, mul_assoc]
    have hnorm_𝔫 : Ideal.absNorm 𝔫 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔫
    rw [hnorm, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hnorm_𝔫,
      Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot_q, add_zero]
  · intro j
    rw [← Ideal.span_singleton_pow, hqww, mul_pow]
    have hcop : IsCoprime (w.asIdeal ^ j) (w'.asIdeal ^ j) :=
      IsDedekindDomain.HeightOneSpectrum.isCoprime_pow_of_ne w w' hne.symm j j
    rw [show (w.asIdeal ^ j * w'.asIdeal ^ j ∣ 𝔪.1) ↔ w.asIdeal ^ j ∣ 𝔪.1 ∧ w'.asIdeal ^ j ∣ 𝔪.1 from
      ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2⟩,
      hfin_w.pow_dvd_iff_le_multiplicity, hfin_w'.pow_dvd_iff_le_multiplicity, le_min_iff]

end Lib.HilbertGalois.Rational
