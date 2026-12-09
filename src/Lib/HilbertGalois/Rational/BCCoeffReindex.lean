module

public import Lib.HilbertGalois.Rational.BCCoeffDefs

/-!
# `q`-local reindexing of `bcCoeff`

Writing every `r` with `(r) ∣ 𝔪` uniquely as `q^j r'` with `q ∤ r'` (`(q^j r') ∣ 𝔪 ↔ (q^j) ∣ 𝔪 ∧
(r') ∣ 𝔪` by coprimality), and `N 𝔪 = q^e m₀` with `q ∤ m₀`:
`bcCoeff 𝔪 = ∑_{q ∤ r', (r') ∣ 𝔪} ε(r') r'^{k-1} ∑_{(q^j) ∣ 𝔪} (ε(q) q^{k-1})^j b(q^{e-2j} (m₀ / r'²))`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private theorem absNorm_span_natCast_quad {d : ℕ} (hd : d.Prime) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (realQuadField d))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton,
    show ((n : ℕ) : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) n by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd,
    ← Nat.cast_pow, Int.natAbs_natCast]

private theorem span_mul_dvd_of_coprime {d a b : ℕ} (hcop : Nat.Coprime a b)
    {M : Ideal (𝓞 (realQuadField d))}
    (ha : Ideal.span {(a : 𝓞 (realQuadField d))} ∣ M)
    (hb : Ideal.span {(b : 𝓞 (realQuadField d))} ∣ M) :
    Ideal.span {((a * b : ℕ) : 𝓞 (realQuadField d))} ∣ M := by
  obtain ⟨s, t, hst⟩ := (Nat.isCoprime_iff_coprime.mpr hcop : IsCoprime (a : ℤ) (b : ℤ))
  have h1 : (s : 𝓞 (realQuadField d)) * (a : 𝓞 (realQuadField d)) +
      (t : 𝓞 (realQuadField d)) * (b : 𝓞 (realQuadField d)) = 1 := by
    exact_mod_cast hst
  rw [Ideal.dvd_iff_le] at ha hb ⊢
  intro m hm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (ha hm)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hb hm)
  rw [Ideal.mem_span_singleton]
  refine ⟨(s : 𝓞 (realQuadField d)) * v + (t : 𝓞 (realQuadField d)) * u, ?_⟩
  have hmul : m = m * ((s : 𝓞 (realQuadField d)) * (a : 𝓞 (realQuadField d)) +
      (t : 𝓞 (realQuadField d)) * (b : 𝓞 (realQuadField d))) := by rw [h1, mul_one]
  calc m = m * ((s : 𝓞 (realQuadField d)) * a) + m * ((t : 𝓞 (realQuadField d)) * b) := by
          rw [← mul_add]; exact hmul
    _ = (b * v) * (s * a) + (a * u) * (t * b) := by rw [← hv, ← hu]
    _ = ((a * b : ℕ) : 𝓞 (realQuadField d)) * (s * v + t * u) := by push_cast; ring

private theorem eps_mul_pow {ε : ℕ → ℂ} (hmul : ∀ m n : ℕ, ε (m * n) = ε m * ε n)
    (r q : ℕ) : ∀ j : ℕ, ε (r * q ^ j) = ε r * ε q ^ j
  | 0 => by simp
  | j + 1 => by rw [pow_succ, ← mul_assoc, hmul, eps_mul_pow hmul r q j, pow_succ, mul_assoc]

open Classical in
/-- **`q`-local reindexing** of `bcCoeff` for completely multiplicative `ε`. -/
theorem bcCoeff_eq_sum_qLocal {d k q : ℕ} (hd : d.Prime) (hq : q.Prime) (ε b : ℕ → ℂ)
    (hmul : ∀ m n : ℕ, ε (m * n) = ε m * ε n) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    bcCoeff d k ε b 𝔪 =
      ∑ r ∈ (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
          (fun r : ℕ ↦ ¬ q ∣ r ∧ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1),
        ε r * (r : ℂ) ^ (k - 1) *
          ∑ j ∈ (Finset.range ((Ideal.absNorm 𝔪.1).factorization q + 1)).filter
              (fun j : ℕ ↦ Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔪.1),
            (ε q * (q : ℂ) ^ (k - 1)) ^ j *
              b (q ^ ((Ideal.absNorm 𝔪.1).factorization q - 2 * j) *
                (Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q / r ^ 2)) := by
  let N := Ideal.absNorm 𝔪.1
  let e := N.factorization q
  let m₀ := N / q ^ e
  have hN0 : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2)
  have hqe_dvd : q ^ e ∣ N := Nat.ordProj_dvd N q
  have hspan_mul : ∀ {r j : ℕ}, ¬ q ∣ r →
      Ideal.span {(r : 𝓞 (realQuadField d))} ∣ 𝔪.1 →
      Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔪.1 →
      Ideal.span {((r * q ^ j : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1 := by
    intro r j hnr hrd hjd
    exact span_mul_dvd_of_coprime ((hq.coprime_iff_not_dvd.mpr hnr).symm.pow_right j) hrd
      (by simpa only [Nat.cast_pow] using hjd)
  symm
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _, ← Finset.sum_product']
  unfold bcCoeff
  refine Finset.sum_bij (fun p _ ↦ p.1 * q ^ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨r, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨⟨_, _⟩, hnr, hrd⟩, ⟨_, hjd⟩⟩
    have hmul_dvd := hspan_mul hnr hrd hjd
    have hsq_dvd : (r * q ^ j) ^ 2 ∣ N := by
      rw [← absNorm_span_natCast_quad hd]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hmul_dvd)
    exact ⟨⟨dvd_trans (dvd_pow_self _ two_ne_zero) hsq_dvd, hN0⟩, hmul_dvd⟩
  · rintro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have hr₁0 : r₁ ≠ 0 := ne_zero_of_dvd_ne_zero hN0 hp₁.1.1.1
    have hr₂0 : r₂ ≠ 0 := ne_zero_of_dvd_ne_zero hN0 hp₂.1.1.1
    have hfac := congrArg (fun x : ℕ ↦ x.factorization q) heq
    simp only [Nat.factorization_mul hr₁0 (pow_ne_zero j₁ hq.ne_zero),
      Nat.factorization_mul hr₂0 (pow_ne_zero j₂ hq.ne_zero), Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hp₁.1.2.1,
      Nat.factorization_eq_zero_of_not_dvd hp₂.1.2.1,
      hq.factorization_pow, Finsupp.single_eq_same, zero_add] at hfac
    subst hfac
    exact Prod.ext (Nat.mul_right_cancel (pow_pos hq.pos j₁) heq) rfl
  · intro n hn
    simp only [Finset.mem_filter, Nat.mem_divisors] at hn
    rcases hn with ⟨⟨hnN, _⟩, hndvd⟩
    have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero hN0 hnN
    let j := n.factorization q
    let r := n / q ^ j
    have hdiv : q ^ j ∣ n := Nat.ordProj_dvd n q
    have hrq : r * q ^ j = n := Nat.div_mul_cancel hdiv
    have hr0 : r ≠ 0 := fun h0 ↦ hn0 (by rw [← hrq, h0, zero_mul])
    have hnr : ¬ q ∣ r := fun hdvd ↦ by
      have hfac := congrArg (fun f : ℕ →₀ ℕ ↦ f q)
        (Nat.factorization_mul hr0 (pow_ne_zero j hq.ne_zero))
      rw [hrq] at hfac
      simp only [Finsupp.coe_add, Pi.add_apply, hq.factorization_pow,
        Finsupp.single_eq_same] at hfac
      have := hq.factorization_pos_of_dvd hr0 hdvd
      omega
    have hr_dvd_n : r ∣ n := ⟨q ^ j, hrq.symm⟩
    have hspan_of_dvd : ∀ {a : ℕ}, a ∣ n → Ideal.span {(a : 𝓞 (realQuadField d))} ∣ 𝔪.1 := by
      intro a han
      refine dvd_trans ?_ hndvd
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast han
    have hjle : j ≤ e := (Nat.factorization_le_iff_dvd hn0 hN0).mpr hnN q
    refine ⟨(r, j), ?_, hrq⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    exact ⟨⟨⟨dvd_trans hr_dvd_n hnN, hN0⟩, hnr, hspan_of_dvd hr_dvd_n⟩,
      ⟨Nat.lt_succ_of_le hjle, by simpa only [Nat.cast_pow] using hspan_of_dvd hdiv⟩⟩
  · rintro ⟨r, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨⟨hrN, _⟩, hnr, hrd⟩, ⟨_, hjd⟩⟩
    have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hN0 hrN
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hqpos : 0 < q := hq.pos
    have hmul_dvd := hspan_mul hnr hrd hjd
    have hsq_dvd : (r * q ^ j) ^ 2 ∣ N := by
      rw [← absNorm_span_natCast_quad hd]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hmul_dvd)
    have hsq_eq : (r * q ^ j) ^ 2 = r ^ 2 * q ^ (2 * j) := by ring
    have h2j_le : 2 * j ≤ e := (hq.pow_dvd_iff_le_factorization hN0).mp
      (dvd_trans (by rw [hsq_eq]; exact dvd_mul_left _ _) hsq_dvd)
    have hr2_dvd : r ^ 2 ∣ N := dvd_trans (by rw [hsq_eq]; exact dvd_mul_right _ _) hsq_dvd
    have hr2_m₀ : r ^ 2 ∣ m₀ :=
      ((hq.coprime_iff_not_dvd.mpr hnr).symm.pow 2 e).dvd_of_dvd_mul_left
        (by rwa [Nat.mul_div_cancel' hqe_dvd])
    have hN_eq : N = (r * q ^ j) ^ 2 * (q ^ (e - 2 * j) * (m₀ / r ^ 2)) :=
      calc N = q ^ e * m₀ := (Nat.mul_div_cancel' hqe_dvd).symm
        _ = (q ^ (2 * j) * q ^ (e - 2 * j)) * (r ^ 2 * (m₀ / r ^ 2)) := by
            rw [← pow_add, Nat.add_sub_of_le h2j_le, Nat.mul_div_cancel' hr2_m₀]
        _ = (r * q ^ j) ^ 2 * (q ^ (e - 2 * j) * (m₀ / r ^ 2)) := by ring
    have harg : N / (r * q ^ j) ^ 2 = q ^ (e - 2 * j) * (m₀ / r ^ 2) := by
      conv_lhs => rw [hN_eq]
      exact Nat.mul_div_right _ (by positivity)
    rw [show Ideal.absNorm 𝔪.1 / (r * q ^ j) ^ 2 = q ^ (e - 2 * j) * (m₀ / r ^ 2) from harg]
    rw [eps_mul_pow hmul r q j]
    push_cast
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) j]
    dsimp only [N, e, m₀]
    ring

end Lib.HilbertGalois.Rational
