module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.SaitoShintaniDefs
import Lib.HilbertGalois.Rational.BCCoeffReindex
import Lib.HilbertGalois.Rational.BCLocalRecursion
import Lib.HilbertGalois.Rational.IdealMultiplicity
import Lib.HilbertGalois.Rational.QuadPrimeTrichotomy
import Lib.HilbertGalois.Rational.QuadProfileNonsplit
import Lib.HilbertGalois.Rational.QuadProfileSplit
import Lib.HilbertGalois.Rational.QuadSplitCount
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

/-!
# `T_w`-eigen recursion of `bcCoeff` at primes `w ∤ 𝔫_d`

For `ε` a base-change weight (`IsBCChar`) and `b` satisfying the `T_q`-recursion (`IsRatHeckeSeq`),
`bcCoeff` satisfies the DK `q`-expansion `T_w`-recursion (DK eq. (97)) with eigenvalue
`liftedEigenvalue k 𝔫 ψ a d w`, at every prime `w ∤ 𝔫 𝓞_{K_d}` (split, inert, or ramified).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

private theorem absNorm_span_natCast_rat' (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_singleton, show ((n : ℕ) : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) n by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one,
    Int.natAbs_natCast]

private theorem absNorm_span_natCast_quad' {d : ℕ} (hd : d.Prime) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (realQuadField d))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton,
    show ((n : ℕ) : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) n by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd,
    ← Nat.cast_pow, Int.natAbs_natCast]

private theorem rat_prime_absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  have hp0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have hp1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  refine Nat.prime_def_lt'.mpr ⟨by omega, fun a ha2 halt ⟨b, hab⟩ ↦ ?_⟩
  rcases v.isPrime.mem_or_mem (by rw [← Nat.cast_mul, ← hab]; exact Ideal.absNorm_mem v.asIdeal :
      (a : 𝓞 ℚ) * b ∈ v.asIdeal) with hm | hm <;>
    (have hdvd := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
     rw [absNorm_span_natCast_rat'] at hdvd)
  · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  · nlinarith [Nat.le_of_dvd (Nat.pos_of_ne_zero fun hb0 ↦ hp0 (by rw [hab, hb0, mul_zero])) hdvd]

private theorem rat_ideal_eq_span_absNorm' (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 ℚ)} := by
  have hn0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v.asIdeal.absNorm_mem))
  have hK1 : Ideal.absNorm K = 1 := (Nat.mul_eq_left hn0).mp
    (by conv_rhs => rw [← absNorm_span_natCast_rat' (Ideal.absNorm v.asIdeal), hK, map_mul])
  rw [hK, Ideal.absNorm_eq_one_iff.mp hK1, Ideal.mul_top]

private theorem coprime_span_of_not_dvd {d q : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))} (hqw : (q : 𝓞 (realQuadField d)) ∈ w.asIdeal)
    {r : ℕ} (hr : ¬ q ∣ r) :
    IsCoprime (Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))}) w.asIdeal := by
  obtain ⟨s, t, hst⟩ := (Nat.isCoprime_iff_coprime.mpr
    (hq.coprime_iff_not_dvd.mpr hr) : IsCoprime (q : ℤ) (r : ℤ))
  have h1 : (t : 𝓞 (realQuadField d)) * (r : 𝓞 (realQuadField d)) +
      (s : 𝓞 (realQuadField d)) * (q : 𝓞 (realQuadField d)) = 1 := by
    exact_mod_cast (by linarith : t * (r : ℤ) + s * (q : ℤ) = 1)
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, ← h1]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hqw))

open Classical in
private theorem qLocal_filter_mul_prime {d q t : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    (hqw : (q : 𝓞 (realQuadField d)) ∈ w.asIdeal)
    (hNw : Ideal.absNorm w.asIdeal = q ^ t) (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰) :
    (Nat.divisors (Ideal.absNorm (𝔫' * primeIdeal0 w).1)).filter
        (fun r : ℕ ↦ ¬ q ∣ r ∧ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ (𝔫' * primeIdeal0 w).1) =
      (Nat.divisors (Ideal.absNorm 𝔫'.1)).filter
        (fun r : ℕ ↦ ¬ q ∣ r ∧ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔫'.1) := by
  have hN0 : Ideal.absNorm 𝔫'.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2)
  ext r
  simp only [Finset.mem_filter, Nat.mem_divisors, Submonoid.coe_mul, primeIdeal0_val,
    map_mul Ideal.absNorm, hNw]
  refine ⟨fun ⟨⟨hrN, _⟩, hnr, hrd⟩ ↦ ?_, fun ⟨⟨hrN, _⟩, hnr, hrd⟩ ↦ ?_⟩
  · have hcop_nat : Nat.Coprime r (q ^ t) := (hq.coprime_iff_not_dvd.mpr hnr).symm.pow_right t
    exact ⟨⟨hcop_nat.dvd_of_dvd_mul_right hrN, hN0⟩, hnr,
      (coprime_span_of_not_dvd hq hqw hnr).dvd_of_dvd_mul_right hrd⟩
  · exact ⟨⟨dvd_mul_of_dvd_left hrN _, mul_ne_zero hN0 (pow_ne_zero t hq.ne_zero)⟩,
      hnr, dvd_mul_of_dvd_left hrd _⟩

private theorem qLocal_base_mul_prime {d q t : ℕ} (hq : q.Prime)
    {w : HeightOneSpectrum (𝓞 (realQuadField d))} (hNw : Ideal.absNorm w.asIdeal = q ^ t)
    (𝔫' : (Ideal (𝓞 (realQuadField d)))⁰) :
    Ideal.absNorm (𝔫' * primeIdeal0 w).1 /
        q ^ ((Ideal.absNorm (𝔫' * primeIdeal0 w).1).factorization q) =
      Ideal.absNorm 𝔫'.1 / q ^ ((Ideal.absNorm 𝔫'.1).factorization q) := by
  have hN0 : Ideal.absNorm 𝔫'.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2)
  have hfac : (Ideal.absNorm (𝔫' * primeIdeal0 w).1).factorization q =
      (Ideal.absNorm 𝔫'.1).factorization q + t := by
    rw [Submonoid.coe_mul, primeIdeal0_val, map_mul Ideal.absNorm, hNw,
      Nat.factorization_mul hN0 (pow_ne_zero t hq.ne_zero), Finsupp.coe_add, Pi.add_apply,
      hq.factorization_pow, Finsupp.single_eq_same]
  rw [hfac, Submonoid.coe_mul, primeIdeal0_val, map_mul Ideal.absNorm, hNw, pow_add,
    Nat.mul_div_mul_right _ _ (pow_pos hq.pos t)]

private theorem idealDiv_prime_multiplicity {d : ℕ}
    {w : HeightOneSpectrum (𝓞 (realQuadField d))}
    {𝔪 : (Ideal (𝓞 (realQuadField d)))⁰} (hw : w.asIdeal ∣ 𝔪.1) :
    multiplicity w.asIdeal (idealDiv 𝔪 (primeIdeal0 w)).1 = multiplicity w.asIdeal 𝔪.1 - 1 ∧
      ∀ {w' : HeightOneSpectrum (𝓞 (realQuadField d))}, w' ≠ w →
        multiplicity w'.asIdeal (idealDiv 𝔪 (primeIdeal0 w)).1 = multiplicity w'.asIdeal 𝔪.1 := by
  set 𝔪₀ := idealDiv 𝔪 (primeIdeal0 w)
  have h𝔪₀0 : 𝔪₀.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪₀.2
  have hspec : 𝔪.1 = 𝔪₀.1 * w.asIdeal := by
    have hs := idealDiv_spec (𝔮 := primeIdeal0 w) hw
    rw [mul_comm] at hs
    simpa [Submonoid.coe_mul, primeIdeal0_val] using congrArg Subtype.val hs
  refine ⟨?_, fun {w'} hne ↦ ?_⟩
  · rw [hspec, multiplicity_mul_self w h𝔪₀0]; omega
  · rw [hspec, multiplicity_mul_of_ne hne h𝔪₀0]

open Classical in
private noncomputable def qLocalInner {d : ℕ} (k q : ℕ) (ε b : ℕ → ℂ)
    (𝔪 𝔫' : (Ideal (𝓞 (realQuadField d)))⁰) (r : ℕ) : ℂ :=
  ∑ j ∈ (Finset.range ((Ideal.absNorm 𝔫'.1).factorization q + 1)).filter
      (fun j : ℕ ↦ Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔫'.1),
    (ε q * (q : ℂ) ^ (k - 1)) ^ j *
      b (q ^ ((Ideal.absNorm 𝔫'.1).factorization q - 2 * j) *
        (Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q / r ^ 2))

open Classical in
private theorem bcCoeff_qLocal_outer_eq {d k q t : ℕ} (hd : d.Prime) (hq : q.Prime)
    (ε b : ℕ → ℂ) (hmul : ∀ m n, ε (m * n) = ε m * ε n)
    (w : HeightOneSpectrum (𝓞 (realQuadField d)))
    (hqw : (q : 𝓞 (realQuadField d)) ∈ w.asIdeal)
    (hNw : Ideal.absNorm w.asIdeal = q ^ t)
    (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) (c lam : ℂ)
    (hrec : ∀ r ∈ (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
        (fun r : ℕ ↦ ¬ q ∣ r ∧ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1),
      qLocalInner k q ε b 𝔪 (𝔪 * primeIdeal0 w) r +
        (if w.asIdeal ∣ 𝔪.1 then c * qLocalInner k q ε b 𝔪 (idealDiv 𝔪 (primeIdeal0 w)) r else 0) =
      lam * qLocalInner k q ε b 𝔪 𝔪 r) :
    bcCoeff d k ε b (𝔪 * primeIdeal0 w) +
      (if w.asIdeal ∣ 𝔪.1 then c * bcCoeff d k ε b (idealDiv 𝔪 (primeIdeal0 w)) else 0) =
    lam * bcCoeff d k ε b 𝔪 := by
  let R := (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
    (fun r : ℕ ↦ ¬ q ∣ r ∧ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1)
  have h1 : bcCoeff d k ε b (𝔪 * primeIdeal0 w) =
      ∑ r ∈ R, ε r * (r : ℂ) ^ (k - 1) * qLocalInner k q ε b 𝔪 (𝔪 * primeIdeal0 w) r := by
    rw [bcCoeff_eq_sum_qLocal hd hq ε b hmul, qLocal_filter_mul_prime hq hqw hNw,
      qLocal_base_mul_prime hq hNw 𝔪]; rfl
  have h3 : bcCoeff d k ε b 𝔪 =
      ∑ r ∈ R, ε r * (r : ℂ) ^ (k - 1) * qLocalInner k q ε b 𝔪 𝔪 r :=
    bcCoeff_eq_sum_qLocal hd hq ε b hmul 𝔪
  have h2 : (if w.asIdeal ∣ 𝔪.1 then c * bcCoeff d k ε b (idealDiv 𝔪 (primeIdeal0 w)) else 0) =
      ∑ r ∈ R, ε r * (r : ℂ) ^ (k - 1) *
        (if w.asIdeal ∣ 𝔪.1 then c * qLocalInner k q ε b 𝔪 (idealDiv 𝔪 (primeIdeal0 w)) r else 0) := by
    split_ifs with hdvd
    · have hspec : 𝔪 = idealDiv 𝔪 (primeIdeal0 w) * primeIdeal0 w := by
        rw [mul_comm]; exact idealDiv_spec (𝔮 := primeIdeal0 w) hdvd
      rw [bcCoeff_eq_sum_qLocal hd hq ε b hmul (idealDiv 𝔪 (primeIdeal0 w)), Finset.mul_sum]
      have hR : (Nat.divisors (Ideal.absNorm (idealDiv 𝔪 (primeIdeal0 w)).1)).filter
          (fun r : ℕ ↦ ¬ q ∣ r ∧
            Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ (idealDiv 𝔪 (primeIdeal0 w)).1) = R := by
        dsimp [R]; simpa only [← hspec] using
          (qLocal_filter_mul_prime hq hqw hNw (idealDiv 𝔪 (primeIdeal0 w))).symm
      have hbase : Ideal.absNorm (idealDiv 𝔪 (primeIdeal0 w)).1 /
          q ^ ((Ideal.absNorm (idealDiv 𝔪 (primeIdeal0 w)).1).factorization q) =
          Ideal.absNorm 𝔪.1 / q ^ ((Ideal.absNorm 𝔪.1).factorization q) := by
        simpa only [← hspec] using (qLocal_base_mul_prime hq hNw (idealDiv 𝔪 (primeIdeal0 w))).symm
      rw [hR]; refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [qLocalInner, hbase]; ring
    · simp
  rw [h1, h2, h3, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [← mul_add, hrec r hr]; ring

open Classical in
/-- **`T_w`-recursion of `bcCoeff`** (DK eq. (97) with eigenvalue `liftedEigenvalue`). -/
theorem bcCoeff_heckeT_rec {d k : ℕ} (hd : d.Prime) {𝔫 : (Ideal (𝓞 ℚ))⁰} {O' : Type*}
    [CommRing O'] (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (a : HeightOneSpectrum (𝓞 ℚ) → O') (ε b : ℕ → ℂ) (hε : IsBCChar d 𝔫 ι ψ ε)
    (hb : IsRatHeckeSeq k 𝔫 ι ψ a b) (w : HeightOneSpectrum (𝓞 (realQuadField d)))
    (hw : ¬ w.asIdeal ∣ (liftLevel d 𝔫).1) (𝔪 : (Ideal (𝓞 (realQuadField d)))⁰) :
    bcCoeff d k ε b (𝔪 * primeIdeal0 w) +
        (if w.asIdeal ∣ 𝔪.1 then
          ι (charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal) * (Ideal.absNorm w.asIdeal : ℂ) ^ (k - 1) *
            bcCoeff d k ε b (idealDiv 𝔪 (primeIdeal0 w))
        else 0) =
      ι (liftedEigenvalue k 𝔫 ψ a d w) * bcCoeff d k ε b 𝔪 := by
  let v := New.FinPlace.below ℚ w
  let q := Ideal.absNorm v.asIdeal
  have hq : q.Prime := rat_prime_absNorm_prime v
  have hqw : (q : 𝓞 (realQuadField d)) ∈ w.asIdeal :=
    (Ideal.mem_comap (f := algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)))).mp (Ideal.absNorm_mem v.asIdeal)
  have hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1 := fun hdvd ↦
    hw (Ideal.dvd_iff_le.mpr (Ideal.map_le_of_le_comap (Ideal.dvd_iff_le.mp hdvd)))
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have hN0 : Ideal.absNorm 𝔪.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔪0
  let x : ℂ := ι (a v)
  let y : ℂ := ι (charOnIdeal ψ v.asIdeal) * (q : ℂ) ^ (k - 1)
  have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} := rat_ideal_eq_span_absNorm' v
  have hchar_w : charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal =
      charOnIdeal ψ (Ideal.span {(Ideal.absNorm w.asIdeal : 𝓞 ℚ)}) := charOnIdeal_liftChar d 𝔫 ψ w hw
  have hB_seq : ∀ r ∈ (Nat.divisors (Ideal.absNorm 𝔪.1)).filter
      (fun r : ℕ ↦ ¬ q ∣ r ∧ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} ∣ 𝔪.1),
      let B : ℕ → ℂ := fun n ↦
        b (q ^ n * (Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q / r ^ 2))
      B 1 = x * B 0 ∧ ∀ n : ℕ, B (n + 2) + y * B n = x * B (n + 1) := by
    intro r hr; simp only [Finset.mem_filter, Nat.mem_divisors] at hr
    let m₀ := Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q; let m_r := m₀ / r ^ 2
    have hdiv : q ^ ((Ideal.absNorm 𝔪.1).factorization q) ∣ Ideal.absNorm 𝔪.1 := Nat.ordProj_dvd _ q
    have hm₀0 : m₀ ≠ 0 := fun h0 ↦ hN0 (by rw [← Nat.div_mul_cancel hdiv]; simp [m₀, h0])
    have hm₀_ndvd : ¬ q ∣ m₀ := fun hdvd ↦ by
      have hfac := Nat.factorization_mul hm₀0 (pow_ne_zero ((Ideal.absNorm 𝔪.1).factorization q) hq.ne_zero)
      rw [Nat.div_mul_cancel hdiv] at hfac
      have hq_fac := congrArg (fun f : ℕ →₀ ℕ ↦ f q) hfac
      simp only [Finsupp.coe_add, Pi.add_apply, hq.factorization_pow, Finsupp.single_eq_same] at hq_fac
      have := hq.factorization_pos_of_dvd hm₀0 hdvd; omega
    have hr2_dvd : r ^ 2 ∣ Ideal.absNorm 𝔪.1 := by
      simpa [absNorm_span_natCast_quad' hd] using Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hr.2.2)
    have hr2_m₀ : r ^ 2 ∣ m₀ := ((hq.coprime_iff_not_dvd.mpr hr.2.1).symm.pow _ _).dvd_of_dvd_mul_left
      (by rwa [Nat.mul_div_cancel' hdiv])
    have hm_r_ndvd : ¬ q ∣ m_r := fun hdvd ↦ hm₀_ndvd (hdvd.trans ⟨r ^ 2, (Nat.div_mul_cancel hr2_m₀).symm⟩)
    refine ⟨?_, fun n ↦ ?_⟩
    · have hrec := hb v hv_ndvd m_r
      change b (q * m_r) + (if q ∣ m_r then y * b (m_r / q) else 0) = x * b m_r at hrec
      simpa [hm_r_ndvd] using hrec
    · have hrec := hb v hv_ndvd (q ^ (n + 1) * m_r)
      change b (q * (q ^ (n + 1) * m_r)) +
          (if q ∣ q ^ (n + 1) * m_r then y * b ((q ^ (n + 1) * m_r) / q) else 0) =
        x * b (q ^ (n + 1) * m_r) at hrec
      have hdvd_q : q ∣ q ^ (n + 1) * m_r := by rw [pow_succ', mul_assoc]; exact dvd_mul_right q _
      have hdiv_q : (q ^ (n + 1) * m_r) / q = q ^ n * m_r := by
        rw [pow_succ', mul_assoc, Nat.mul_div_right _ hq.pos]
      have hmul_q : q * (q ^ (n + 1) * m_r) = q ^ (n + 2) * m_r := by rw [← mul_assoc, ← pow_succ']
      simpa [hdvd_q, hdiv_q, hmul_q] using hrec
  rcases quadPrime_trichotomy hd hq w hqw with
    ⟨w', hne, hqww, hNw, hNw'⟩ | ⟨hqw_eq, hNw⟩ | ⟨hqw_eq, hNw⟩
  · -- Split case
    have hεq : ε q * (q : ℂ) ^ (k - 1) = y := by
      have h := hε.2.2 v hv_ndvd; rw [quadSplitCount_of_split hq hne hqww hNw hNw'] at h
      simp only [Nat.cast_ofNat] at h; rw [show q = Ideal.absNorm v.asIdeal from rfl, h]; ring
    have heig : ι (liftedEigenvalue k 𝔫 ψ a d w) = x := by simp [liftedEigenvalue, v, q, hNw, x]
    have hcw : ι (charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal) * (Ideal.absNorm w.asIdeal : ℂ) ^ (k - 1) = y := by
      rw [hchar_w, hNw, ← hv_span]
    rw [heig, hcw]
    refine bcCoeff_qLocal_outer_eq hd hq ε b hε.2.1 w hqw (hNw.trans (pow_one q).symm) 𝔪 y x fun r hr ↦ ?_
    obtain ⟨h0, h⟩ := hB_seq r hr
    let B : ℕ → ℂ := fun n ↦
      b (q ^ n * (Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q / r ^ 2))
    let a₀ := multiplicity w.asIdeal 𝔪.1; let a' := multiplicity w'.asIdeal 𝔪.1
    have hsum : ∀ 𝔫', qLocalInner k q ε b 𝔪 𝔫' r =
        splitLocalSum B y (multiplicity w.asIdeal 𝔫'.1) (multiplicity w'.asIdeal 𝔫'.1) := fun 𝔫' ↦ by
      have hprof := qProfile_split hq hne hqww hNw hNw' 𝔫'
      change ∑ j ∈ (Finset.range ((Ideal.absNorm 𝔫'.1).factorization q + 1)).filter _,
        (ε q * (q : ℂ) ^ (k - 1)) ^ j * B ((Ideal.absNorm 𝔫'.1).factorization q - 2 * j) = _
      rw [splitLocalSum, hprof.1]
      have hf : (Finset.range (multiplicity w.asIdeal 𝔫'.1 + multiplicity w'.asIdeal 𝔫'.1 + 1)).filter
          (fun j : ℕ ↦ Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔫'.1) =
          Finset.range (min (multiplicity w.asIdeal 𝔫'.1) (multiplicity w'.asIdeal 𝔫'.1) + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, hprof.2]; omega
      rw [hf]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [hεq]
    rw [hsum (𝔪 * primeIdeal0 w), hsum 𝔪, hsum (idealDiv 𝔪 (primeIdeal0 w))]
    simp only [Submonoid.coe_mul, primeIdeal0_val, multiplicity_mul_self w h𝔪0, multiplicity_mul_of_ne hne h𝔪0]
    have h_if : (if w.asIdeal ∣ 𝔪.1 then y * splitLocalSum B y (multiplicity w.asIdeal (idealDiv 𝔪 (primeIdeal0 w)).1)
          (multiplicity w'.asIdeal (idealDiv 𝔪 (primeIdeal0 w)).1) else 0) =
        if 1 ≤ a₀ then y * splitLocalSum B y (a₀ - 1) a' else 0 := by
      rw [dvd_iff_one_le_multiplicity w h𝔪0]; split_ifs with ha0
      · obtain ⟨hm1, hm2⟩ := idealDiv_prime_multiplicity ((dvd_iff_one_le_multiplicity w h𝔪0).mpr ha0)
        rw [hm1, hm2 hne]
      · rfl
    rw [h_if]; exact splitLocalSum_rec B x y h0 h a₀ a'
  · -- Inert case
    have hεq : ε q * (q : ℂ) ^ (k - 1) = -y := by
      have h := hε.2.2 v hv_ndvd; rw [quadSplitCount_of_inert hq hqw_eq hNw] at h
      simp only [Nat.cast_zero, zero_sub, neg_one_mul] at h
      rw [show q = Ideal.absNorm v.asIdeal from rfl, h]; ring
    have hq2_ne : q ^ 2 ≠ q := by nlinarith [hq.two_le]
    have heig : ι (liftedEigenvalue k 𝔫 ψ a d w) = x ^ 2 - 2 * y := by
      simp only [liftedEigenvalue]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [v, q, hNw] using h) hq2_ne]
      simp only [map_sub, map_pow, map_mul, map_ofNat, map_natCast, x, y, q]; ring
    have hcw : ι (charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal) * (Ideal.absNorm w.asIdeal : ℂ) ^ (k - 1) = y ^ 2 := by
      rw [hchar_w, hNw, show Ideal.span {((q ^ 2 : ℕ) : 𝓞 ℚ)} = v.asIdeal * v.asIdeal by
        rw [hv_span, Ideal.span_singleton_mul_span_singleton]; push_cast; ring_nf]
      rw [charOnIdeal_mul, map_mul, Nat.cast_pow, ← pow_mul, mul_comm 2, pow_mul]; simp only [y]; ring
    rw [heig, hcw]
    refine bcCoeff_qLocal_outer_eq hd hq ε b hε.2.1 w hqw hNw 𝔪 (y ^ 2) (x ^ 2 - 2 * y) fun r hr ↦ ?_
    obtain ⟨h0, h⟩ := hB_seq r hr
    let B : ℕ → ℂ := fun n ↦
      b (q ^ n * (Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q / r ^ 2))
    let a₀ := multiplicity w.asIdeal 𝔪.1
    have hsum : ∀ 𝔫', qLocalInner k q ε b 𝔪 𝔫' r = inertLocalSum B y (multiplicity w.asIdeal 𝔫'.1) := fun 𝔫' ↦ by
      have hprof := qProfile_inert hq hqw_eq hNw 𝔫'
      change ∑ j ∈ (Finset.range ((Ideal.absNorm 𝔫'.1).factorization q + 1)).filter _,
        (ε q * (q : ℂ) ^ (k - 1)) ^ j * B ((Ideal.absNorm 𝔫'.1).factorization q - 2 * j) = _
      rw [inertLocalSum, hprof.1]
      have hf : (Finset.range (2 * multiplicity w.asIdeal 𝔫'.1 + 1)).filter
          (fun j : ℕ ↦ Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔫'.1) =
          Finset.range (multiplicity w.asIdeal 𝔫'.1 + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, hprof.2]; omega
      rw [hf]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [hεq]
    rw [hsum (𝔪 * primeIdeal0 w), hsum 𝔪, hsum (idealDiv 𝔪 (primeIdeal0 w))]
    simp only [Submonoid.coe_mul, primeIdeal0_val, multiplicity_mul_self w h𝔪0]
    have h_if : (if w.asIdeal ∣ 𝔪.1 then y ^ 2 * inertLocalSum B y (multiplicity w.asIdeal (idealDiv 𝔪 (primeIdeal0 w)).1) else 0) =
        if 1 ≤ a₀ then y ^ 2 * inertLocalSum B y (a₀ - 1) else 0 := by
      rw [dvd_iff_one_le_multiplicity w h𝔪0]; split_ifs with ha0
      · rw [(idealDiv_prime_multiplicity ((dvd_iff_one_le_multiplicity w h𝔪0).mpr ha0)).1]
      · rfl
    rw [h_if]; exact inertLocalSum_rec B x y h0 h a₀
  · -- Ramified case
    have hεq : ε q * (q : ℂ) ^ (k - 1) = 0 := by
      have h := hε.2.2 v hv_ndvd; rw [quadSplitCount_of_ram hq hqw_eq hNw] at h
      simp only [Nat.cast_one, sub_self, zero_mul] at h; rw [show q = Ideal.absNorm v.asIdeal from rfl, h, zero_mul]
    have heig : ι (liftedEigenvalue k 𝔫 ψ a d w) = x := by simp [liftedEigenvalue, v, q, hNw, x]
    have hcw : ι (charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal) * (Ideal.absNorm w.asIdeal : ℂ) ^ (k - 1) = y := by
      rw [hchar_w, hNw, ← hv_span]
    rw [heig, hcw]
    refine bcCoeff_qLocal_outer_eq hd hq ε b hε.2.1 w hqw (hNw.trans (pow_one q).symm) 𝔪 y x fun r hr ↦ ?_
    obtain ⟨h0, h⟩ := hB_seq r hr
    let B : ℕ → ℂ := fun n ↦
      b (q ^ n * (Ideal.absNorm 𝔪.1 / q ^ (Ideal.absNorm 𝔪.1).factorization q / r ^ 2))
    let a₀ := multiplicity w.asIdeal 𝔪.1
    have hsum : ∀ 𝔫', qLocalInner k q ε b 𝔪 𝔫' r = B (multiplicity w.asIdeal 𝔫'.1) := fun 𝔫' ↦ by
      have hprof := qProfile_ram hq hqw_eq hNw 𝔫'
      change ∑ j ∈ (Finset.range ((Ideal.absNorm 𝔫'.1).factorization q + 1)).filter _,
        (ε q * (q : ℂ) ^ (k - 1)) ^ j * B ((Ideal.absNorm 𝔫'.1).factorization q - 2 * j) = _
      have h0mem : 0 ∈ (Finset.range ((Ideal.absNorm 𝔫'.1).factorization q + 1)).filter
          (fun j : ℕ ↦ Ideal.span {(q : 𝓞 (realQuadField d)) ^ j} ∣ 𝔫'.1) := by simp [hprof.2]
      rw [Finset.sum_eq_single 0]
      · simp [hprof.1]
      · intro j _ hj0; simp [hεq, hj0]
      · intro hnot; exact absurd h0mem hnot
    rw [hsum (𝔪 * primeIdeal0 w), hsum 𝔪, hsum (idealDiv 𝔪 (primeIdeal0 w))]
    simp only [Submonoid.coe_mul, primeIdeal0_val, multiplicity_mul_self w h𝔪0]
    have h_if : (if w.asIdeal ∣ 𝔪.1 then y * B (multiplicity w.asIdeal (idealDiv 𝔪 (primeIdeal0 w)).1) else 0) =
        if 1 ≤ a₀ then y * B (a₀ - 1) else 0 := by
      rw [dvd_iff_one_le_multiplicity w h𝔪0]; split_ifs with ha0
      · rw [(idealDiv_prime_multiplicity ((dvd_iff_one_le_multiplicity w h𝔪0).mpr ha0)).1]
      · rfl
    rw [h_if]
    change B (a₀ + 1) + (if 1 ≤ a₀ then y * B (a₀ - 1) else 0) = x * B a₀
    rcases Nat.eq_zero_or_pos a₀ with ha0 | ha0
    · rw [ha0, zero_add, ite_eq_right_iff.mpr fun (h1 : 1 ≤ 0) ↦ by omega, add_zero]; exact h0
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
      rw [ite_eq_left_iff.mpr fun (hnot : ¬ 1 ≤ a₀) ↦ absurd ha0 hnot, hn]; exact h n

end Lib.HilbertGalois.Rational
