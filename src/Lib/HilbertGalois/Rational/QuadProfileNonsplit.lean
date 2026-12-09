module

public import Lib.HilbertGalois.Rational.SplittingPrimes

/-!
# `q`-adic profile of an ideal of `K_d` at an inert or ramified prime

Inert `(q) = w`, `N w = q²`: `v_q(N 𝔪) = 2 v_w(𝔪)` and `(q^j) ∣ 𝔪 ↔ j ≤ v_w(𝔪)`.
Ramified `(q) = w²`, `N w = q`: `v_q(N 𝔪) = v_w(𝔪)` and `(q^j) ∣ 𝔪 ↔ 2 j ≤ v_w(𝔪)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private theorem qProfile_pow {d q e f : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hqw : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal ^ e)
    (hNw : Ideal.absNorm w.asIdeal = q ^ f) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (Ideal.absNorm 𝔪.1).factorization q = f * multiplicity w.asIdeal 𝔪.1 ∧
      ∀ j : ℕ, Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔪.1 ↔
        e * j ≤ multiplicity w.asIdeal 𝔪.1 := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact mem_nonZeroDivisors_iff_ne_zero.mp 𝔪.2
  have hfin : FiniteMultiplicity w.asIdeal 𝔪.1 :=
    FiniteMultiplicity.of_prime_left w.prime h𝔪0
  refine ⟨?_, fun j ↦ ?_⟩
  · obtain ⟨𝔟, h𝔟_eq, h𝔟_ndvd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    have h𝔟0 : 𝔟 ≠ ⊥ := by
      rintro rfl
      simp [h𝔪0] at h𝔟_eq
    have hsup_w : w.asIdeal ⊔ 𝔟 = ⊤ := by
      by_contra hne
      exact h𝔟_ndvd (Ideal.dvd_iff_le.mpr
        (le_sup_right.trans_eq (w.isMaximal.eq_of_le hne le_sup_left).symm))
    have hsup_q : Ideal.span {(q : 𝓞 (realQuadField d))} ⊔ 𝔟 = ⊤ := by
      rw [hqw]
      exact Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hsup_w).pow_left)
    have h1 : (1 : 𝓞 (realQuadField d)) ∈ Ideal.span {(q : 𝓞 (realQuadField d))} ⊔ 𝔟 := by
      rw [hsup_q]
      trivial
    obtain ⟨x, hx, b, hb, hxb⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have hq_unit : IsUnit ((q : ℕ) : 𝓞 (realQuadField d) ⧸ 𝔟) := by
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk 𝔟 a, ?_⟩
      have hmk := congrArg (Ideal.Quotient.mk 𝔟) hxb
      rw [map_add, map_mul, map_natCast, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hb,
        add_zero] at hmk
      exact hmk
    have hq_ndvd : ¬ q ∣ Ideal.absNorm 𝔟 := by
      have : Fact q.Prime := ⟨hq⟩
      have := Ring.HasFiniteQuotients.finiteQuotient h𝔟0
      have := Fintype.ofFinite (𝓞 (realQuadField d) ⧸ 𝔟)
      rw [Ideal.absNorm_of_ne_bot h𝔟0, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      exact fun hdvd ↦ not_isUnit_prime_of_dvd_card hdvd hq_unit
    have hN𝔟0 : Ideal.absNorm 𝔟 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔟0
    have hNw0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
    conv_lhs => rw [h𝔟_eq]
    rw [map_mul, map_pow, Nat.factorization_mul (pow_ne_zero _ hNw0) hN𝔟0, Finsupp.coe_add,
      Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_ndvd, add_zero, hNw, ← pow_mul,
      hq.factorization_pow, Finsupp.single_eq_same, mul_comm f]
  · rw [← Ideal.span_singleton_pow, hqw, ← pow_mul]
    exact hfin.pow_dvd_iff_le_multiplicity

theorem qProfile_inert {d q : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hqw : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal)
    (hNw : Ideal.absNorm w.asIdeal = q ^ 2) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (Ideal.absNorm 𝔪.1).factorization q = 2 * multiplicity w.asIdeal 𝔪.1 ∧
      ∀ j : ℕ, Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔪.1 ↔
        j ≤ multiplicity w.asIdeal 𝔪.1 := by
  simpa using qProfile_pow (e := 1) (f := 2) hq (by simpa using hqw) hNw 𝔪

theorem qProfile_ram {d q : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hqw : Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal ^ 2)
    (hNw : Ideal.absNorm w.asIdeal = q) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (Ideal.absNorm 𝔪.1).factorization q = multiplicity w.asIdeal 𝔪.1 ∧
      ∀ j : ℕ, Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔪.1 ↔
        2 * j ≤ multiplicity w.asIdeal 𝔪.1 := by
  simpa using qProfile_pow (e := 2) (f := 1) hq hqw (by simpa using hNw) 𝔪

end Lib.HilbertGalois.Rational
