module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Pure-Algebra DVR Prime-Equality Contradiction (`𝔓_∞ = 𝔓_{γ·∞} ⇒ False`)

Proves:
1. `contradiction_of_cusp_prime_eq`: pure commutative-algebra contradiction from `𝔓_∞ = 𝔓_γ`
   (zero schemes, zero line bundles, zero properness).
2. `exists_mem_notMem_prime_of_qExpansion`: in a Noetherian integrally closed domain `A ⊆ L`,
   for a height-1 prime `𝔓 = qInf⁻¹(C ϖ)`, any `h ∈ L` with `ϖ^m * h = b ∈ A` and
   `qInf b = C ϖ ^ m * q_h` (`q_h ≡ 1 mod C ϖ`) lies in `A_𝔓`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open PowerSeries IsLocalRing
open scoped nonZeroDivisors

section PrimeEqualityContradiction

/-- In `O⟦X⟧` over an integral domain `O` with irreducible element `ϖ`, `PowerSeries.C ϖ` is prime. -/
theorem prime_C_uniformizer {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    Prime (PowerSeries.C ϖ : PowerSeries O) := by
  classical
  have hϖ_prime : Prime ϖ := hϖ.prime
  refine ⟨?_, ?_, fun f g hfg ↦ ?_⟩
  · intro h0; exact hϖ.ne_zero (by simpa using congrArg PowerSeries.constantCoeff h0)
  · intro hu; exact hϖ.not_isUnit (by simpa using (PowerSeries.isUnit_iff_constantCoeff.mp hu))
  · by_contra hnot
    push Not at hnot
    have hne : ∀ u : PowerSeries O, ¬ (PowerSeries.C ϖ ∣ u) →
        ∃ n : ℕ, ¬ (ϖ ∣ PowerSeries.coeff n u) := by
      intro u hu
      by_contra hall; push Not at hall
      apply hu
      choose c hc using hall
      exact ⟨PowerSeries.mk c, by ext n; simp [PowerSeries.coeff_C_mul, hc n]⟩
    have hnf' := hne f hnot.1
    have hng' := hne g hnot.2
    let i := Nat.find hnf'
    let j := Nat.find hng'
    have hi := Nat.find_spec hnf'
    have hj := Nat.find_spec hng'
    have hi_lt : ∀ k < i, ϖ ∣ PowerSeries.coeff k f := fun k hk ↦ not_not.mp (Nat.find_min hnf' hk)
    have hj_lt : ∀ k < j, ϖ ∣ PowerSeries.coeff k g := fun k hk ↦ not_not.mp (Nat.find_min hng' hk)
    obtain ⟨q, hq⟩ := hfg
    have hdiv_ij : ϖ ∣ PowerSeries.coeff (i + j) (f * g) := by
      rw [hq, PowerSeries.coeff_C_mul]; exact dvd_mul_right _ _
    rw [PowerSeries.coeff_mul] at hdiv_ij
    have hsum_dvd : ϖ ∣ ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
      refine Finset.dvd_sum fun p hp ↦ ?_
      have hp_mem := Finset.mem_erase.mp hp
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem.2
      rcases lt_trichotomy p.1 i with hlt | heq | hgt
      · exact dvd_mul_of_dvd_left (hi_lt p.1 hlt) _
      · exact absurd (Prod.ext heq (by omega)) hp_mem.1
      · exact dvd_mul_of_dvd_right (hj_lt p.2 (by omega)) _
    have hterm : PowerSeries.coeff i f * PowerSeries.coeff j g =
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (i + j),
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
      have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      linear_combination Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
        (fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) hmem
    rcases hϖ_prime.dvd_or_dvd (by rw [hterm]; exact dvd_sub hdiv_ij hsum_dvd) with h1 | h2
    · exact hi h1
    · exact hj h2

/-- `(PowerSeries.C ϖ)` is a prime ideal in `O⟦X⟧`. -/
theorem isPrime_span_C_uniformizer {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) :
    (Ideal.span {PowerSeries.C ϖ} : Ideal (PowerSeries O)).IsPrime :=
  (Ideal.span_singleton_prime (prime_C_uniformizer hϖ).ne_zero).mpr (prime_C_uniformizer hϖ)

/-- **Pure-algebra contradiction from `𝔓_∞ = 𝔓_{γ·∞}`:**
Let `O` be a DVR with uniformizer `ϖ`, `A ⊆ L` an integral domain inside a field `L` with `O → A`,
and two cusp `q`-expansion homomorphisms `q_∞, q_γ : A →+* O⟦X⟧`.
If `h ∈ L` satisfies `s * h = a` (`q_∞(s) ∉ (C ϖ)`, `q_∞(a - s) ∈ (C ϖ)`), `ϖ^m * h = b`
(`constantCoeff (q_γ b) = 0`), and `𝔓_∞ = 𝔓_γ`, then `False`. -/
theorem contradiction_of_cusp_prime_eq
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {A L : Type*} [CommRing A] [IsDomain A] [Field L]
    [Algebra O A] [Algebra A L] [FaithfulSMul A L]
    (qInf qGam : A →+* PowerSeries O)
    (hqGam_ϖ : qGam (algebraMap O A ϖ) = PowerSeries.C ϖ)
    (h : L)
    (s a : A) (hs_not : qInf s ∉ Ideal.span {PowerSeries.C ϖ})
    (hsh : algebraMap A L s * h = algebraMap A L a)
    (m : ℕ) (b : A) (hmh : algebraMap A L (algebraMap O A ϖ ^ m) * h = algebraMap A L b)
    (hqInf_cong : qInf (a - s) ∈ Ideal.span {PowerSeries.C ϖ})
    (hqGam_const : PowerSeries.constantCoeff (qGam b) = 0)
    (hprime_eq : Ideal.comap qInf (Ideal.span {PowerSeries.C ϖ}) =
                 Ideal.comap qGam (Ideal.span {PowerSeries.C ϖ})) :
    False := by
  classical
  have hϖ_prime : Prime ϖ := hϖ.prime
  have hCϖ_prime : Prime (PowerSeries.C ϖ : PowerSeries O) := by
    refine ⟨?_, ?_, fun f g hfg ↦ ?_⟩
    · intro h0; exact hϖ.ne_zero (by simpa using congrArg PowerSeries.constantCoeff h0)
    · intro hu; exact hϖ.not_isUnit (by simpa using (PowerSeries.isUnit_iff_constantCoeff.mp hu))
    · by_contra hnot
      push Not at hnot
      have hne : ∀ u : PowerSeries O, ¬ (PowerSeries.C ϖ ∣ u) → ∃ n : ℕ, ¬ (ϖ ∣ PowerSeries.coeff n u) := by
        intro u hu
        by_contra hall; push Not at hall
        apply hu
        choose c hc using hall
        refine ⟨PowerSeries.mk c, ?_⟩
        ext n; simp [PowerSeries.coeff_C_mul, hc n]
      have hnf' : ∃ n : ℕ, ¬ (ϖ ∣ PowerSeries.coeff n f) := hne f hnot.1
      have hng' : ∃ n : ℕ, ¬ (ϖ ∣ PowerSeries.coeff n g) := hne g hnot.2
      let i := Nat.find hnf'
      let j := Nat.find hng'
      have hi : ¬ (ϖ ∣ PowerSeries.coeff i f) := Nat.find_spec hnf'
      have hj : ¬ (ϖ ∣ PowerSeries.coeff j g) := Nat.find_spec hng'
      have hi_lt : ∀ k < i, ϖ ∣ PowerSeries.coeff k f := fun k hk ↦
        not_not.mp (Nat.find_min hnf' hk)
      have hj_lt : ∀ k < j, ϖ ∣ PowerSeries.coeff k g := fun k hk ↦
        not_not.mp (Nat.find_min hng' hk)
      obtain ⟨q, hq⟩ := hfg
      have hdiv_ij : ϖ ∣ PowerSeries.coeff (i + j) (f * g) := by
        rw [hq, PowerSeries.coeff_C_mul]; exact dvd_mul_right _ _
      rw [PowerSeries.coeff_mul] at hdiv_ij
      have hsum_dvd : ϖ ∣ ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
        refine Finset.dvd_sum fun p hp ↦ ?_
        have hp_mem := Finset.mem_erase.mp hp
        have hadd : p.1 + p.2 = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem.2
        rcases lt_trichotomy p.1 i with hlt | heq | hgt
        · exact dvd_mul_of_dvd_left (hi_lt p.1 hlt) _
        · have : p.2 = j := by omega
          exact absurd (Prod.ext heq this) hp_mem.1
        · exact dvd_mul_of_dvd_right (hj_lt p.2 (by omega)) _
      have hterm : PowerSeries.coeff i f * PowerSeries.coeff j g =
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (i + j),
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) -
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g := by
        have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
        have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
          (fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) hmem
        linear_combination hsplit
      have hprod_dvd : ϖ ∣ PowerSeries.coeff i f * PowerSeries.coeff j g := by
        rw [hterm]; exact dvd_sub hdiv_ij hsum_dvd
      rcases hϖ_prime.dvd_or_dvd hprod_dvd with h1 | h2
      · exact hi h1
      · exact hj h2
  have has_gam : qGam (a - s) ∈ Ideal.span {PowerSeries.C ϖ} := by
    have h1 : a - s ∈ Ideal.comap qInf (Ideal.span {PowerSeries.C ϖ}) := hqInf_cong
    rw [hprime_eq] at h1
    exact h1
  have hs_gam : qGam s ∉ Ideal.span {PowerSeries.C ϖ} := by
    intro hmem
    have h1 : s ∈ Ideal.comap qGam (Ideal.span {PowerSeries.C ϖ}) := hmem
    rw [← hprime_eq] at h1
    exact hs_not h1
  have hsb : s * b = algebraMap O A ϖ ^ m * a := by
    apply FaithfulSMul.algebraMap_injective A L
    rw [map_mul, map_mul, ← hmh, ← hsh]
    ring
  have hsb_gam : qGam s * qGam b = PowerSeries.C ϖ ^ m * qGam a := by
    have := congrArg qGam hsb
    simpa [map_mul, map_pow, hqGam_ϖ] using this
  have hdesc : ∀ k : ℕ, ∀ B : PowerSeries O,
      qGam s * B = PowerSeries.C ϖ ^ k * qGam a →
      PowerSeries.constantCoeff B = 0 →
      ∃ g : PowerSeries O, B = PowerSeries.C ϖ ^ k * g ∧
        qGam s * g = qGam a ∧ PowerSeries.constantCoeff g = 0 := by
    intro k
    induction k with
    | zero =>
      intro B hB hB0
      exact ⟨B, by simp, by simpa using hB, hB0⟩
    | succ k ih =>
      intro B hB hB0
      have hdvd : PowerSeries.C ϖ ∣ qGam s * B := by
        refine ⟨PowerSeries.C ϖ ^ k * qGam a, ?_⟩
        rw [hB, pow_succ']; ring
      have hB_dvd : PowerSeries.C ϖ ∣ B := by
        rcases hCϖ_prime.dvd_or_dvd hdvd with hs | hB'
        · exact absurd (Ideal.mem_span_singleton.mpr hs) hs_gam
        · exact hB'
      obtain ⟨B', rfl⟩ := hB_dvd
      have hB'_eq : qGam s * B' = PowerSeries.C ϖ ^ k * qGam a := by
        have h1 : PowerSeries.C ϖ * (qGam s * B') = PowerSeries.C ϖ * (PowerSeries.C ϖ ^ k * qGam a) := by
          calc PowerSeries.C ϖ * (qGam s * B') = qGam s * (PowerSeries.C ϖ * B') := by ring
            _ = PowerSeries.C ϖ ^ (k + 1) * qGam a := hB
            _ = PowerSeries.C ϖ * (PowerSeries.C ϖ ^ k * qGam a) := by rw [pow_succ']; ring
        ext n
        exact mul_left_cancel₀ hϖ.ne_zero (by simpa [PowerSeries.coeff_C_mul] using congrArg (PowerSeries.coeff n) h1)
      have hB'0 : PowerSeries.constantCoeff B' = 0 := by
        have h1 : ϖ * PowerSeries.constantCoeff B' = 0 := by
          simpa [map_mul] using hB0
        exact (mul_eq_zero.mp h1).resolve_left hϖ.ne_zero
      obtain ⟨g, hB'g, hsg, hg0⟩ := ih B' hB'_eq hB'0
      exact ⟨g, by rw [hB'g, pow_succ']; ring, hsg, hg0⟩
  obtain ⟨g, -, hsg, hg0⟩ := hdesc m (qGam b) hsb_gam hqGam_const
  have hdiff : PowerSeries.C ϖ ∣ qGam s * (g - 1) := by
    rw [mul_sub, mul_one, hsg, ← map_sub]
    exact Ideal.mem_span_singleton.mp has_gam
  have hg1 : PowerSeries.C ϖ ∣ g - 1 := by
    rcases hCϖ_prime.dvd_or_dvd hdiff with hs | hg1
    · exact absurd (Ideal.mem_span_singleton.mpr hs) hs_gam
    · exact hg1
  obtain ⟨q, hq⟩ := hg1
  have hconst := congrArg PowerSeries.constantCoeff hq
  simp only [map_sub, map_one, map_mul, hg0, zero_sub, PowerSeries.constantCoeff_C] at hconst
  have hunit : IsUnit ϖ :=
    isUnit_iff_exists_inv.mpr ⟨-PowerSeries.constantCoeff q, by linear_combination hconst⟩
  exact hϖ.not_isUnit hunit

/-- In a Noetherian integrally closed domain `A` with fraction field `L` and a height-1 prime
`𝔓 = qInf⁻¹(C ϖ)`, if `h ∈ L` satisfies `ϖ^m * h = b ∈ A` and `qInf b = C ϖ ^ m * q_h` with
`q_h - 1 ∈ (C ϖ)`, then there exist `s, a ∈ A` with `s ∉ 𝔓`, `s * h = a`, and `qInf (a - s) ∈ (C ϖ)`. -/
theorem exists_mem_notMem_prime_of_qExpansion
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {A L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field L] [Algebra O A] [Algebra A L] [IsFractionRing A L]
    (qInf : A →+* PowerSeries O)
    (hqInf_ϖ : qInf (algebraMap O A ϖ) = PowerSeries.C ϖ)
    (h𝔓_ht1 : (Ideal.comap qInf (Ideal.span {PowerSeries.C ϖ})).height = 1)
    (h : L) (m : ℕ) (b : A)
    (hmh : algebraMap A L (algebraMap O A ϖ ^ m) * h = algebraMap A L b)
    (q_h : PowerSeries O) (hqb : qInf b = PowerSeries.C ϖ ^ m * q_h)
    (hqh1 : q_h - 1 ∈ Ideal.span {PowerSeries.C ϖ}) :
    ∃ s a : A, qInf s ∉ Ideal.span {PowerSeries.C ϖ} ∧
      algebraMap A L s * h = algebraMap A L a ∧
      qInf (a - s) ∈ Ideal.span {PowerSeries.C ϖ} := by
  classical
  let 𝔓 := Ideal.comap qInf (Ideal.span {PowerSeries.C ϖ})
  have hCϖ_prime : (Ideal.span {PowerSeries.C ϖ} : Ideal (PowerSeries O)).IsPrime :=
    isPrime_span_C_uniformizer hϖ
  have : 𝔓.IsPrime := hCϖ_prime.comap qInf
  let Aₚ := Localization.AtPrime 𝔓
  have : IsDomain Aₚ := IsLocalization.isDomain_of_le_nonZeroDivisors Aₚ 𝔓.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔓_ht1 Aₚ
  let algL : Algebra Aₚ L :=
    (IsLocalization.lift (M := 𝔓.primeCompl) (g := algebraMap A L) fun x ↦
      IsUnit.mk0 _ (fun h0 ↦ (mem_nonZeroDivisors_iff_ne_zero.mp (𝔓.primeCompl_le_nonZeroDivisors x.2))
        (FaithfulSMul.algebraMap_injective A L (h0.trans (map_zero _).symm)))).toAlgebra
  have : IsScalarTower A Aₚ L :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change algebraMap A L a = (IsLocalization.lift (M := 𝔓.primeCompl) (g := algebraMap A L) _) (algebraMap A Aₚ a)
      rw [IsLocalization.lift_eq]
  have : IsFractionRing Aₚ L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔓.primeCompl Aₚ L
  have hh_mem : h ∈ Set.range (algebraMap Aₚ L) := by
    by_contra hnot
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible Aₚ
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hpq⟩ := IsLocalization.surj Aₚ⁰ h
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hp0 : p ≠ 0 := fun hp0 ↦ hnot ⟨0, by
      have hqL : algebraMap Aₚ L q ≠ 0 :=
        fun h0 ↦ hq0 (IsFractionRing.injective Aₚ L (h0.trans (map_zero _).symm))
      rw [hp0, map_zero] at hpq
      exact (map_zero _).trans ((mul_eq_zero.mp hpq).resolve_right hqL).symm⟩
    obtain ⟨np, up, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hπ
    obtain ⟨nq, uq, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hπ
    have hlt : np < nq := by
      by_contra hle; push Not at hle
      apply hnot
      refine ⟨((up * uq⁻¹ : Aₚˣ) : Aₚ) * π ^ (np - nq), ?_⟩
      have hqL : algebraMap Aₚ L ((uq : Aₚ) * π ^ nq) ≠ 0 :=
        fun h0 ↦ hq0 (IsFractionRing.injective Aₚ L (h0.trans (map_zero _).symm))
      apply mul_right_cancel₀ hqL
      rw [hpq, ← map_mul]
      congr 1
      calc ((up * uq⁻¹ : Aₚˣ) : Aₚ) * π ^ (np - nq) * ((uq : Aₚ) * π ^ nq)
          = (up : Aₚ) * ((uq⁻¹ : Aₚˣ) * (uq : Aₚ)) * (π ^ (np - nq) * π ^ nq) := by
              simp only [Units.val_mul]; ring
        _ = (up : Aₚ) * π ^ np := by
              rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel hle]
    let y : Aₚ := ((uq * up⁻¹ : Aₚˣ) : Aₚ) * π ^ (nq - np)
    have hy_max : y ∈ maximalIdeal Aₚ := by
      have hπ_mem : π ∈ maximalIdeal Aₚ := (mem_maximalIdeal π).mpr hπ.not_isUnit
      have hpow_mem : π ^ (nq - np) ∈ maximalIdeal Aₚ := by
        rw [show nq - np = (nq - np - 1) + 1 by omega, pow_succ]
        exact Ideal.mul_mem_left _ _ hπ_mem
      exact Ideal.mul_mem_left _ _ hpow_mem
    have hyh : algebraMap Aₚ L y * h = 1 := by
      have hpL : algebraMap Aₚ L ((up : Aₚ) * π ^ np) ≠ 0 :=
        fun h0 ↦ hp0 (IsFractionRing.injective Aₚ L (h0.trans (map_zero _).symm))
      apply mul_right_cancel₀ hpL
      have hq_mul : algebraMap Aₚ L y * algebraMap Aₚ L ((up : Aₚ) * π ^ np) =
          algebraMap Aₚ L ((uq : Aₚ) * π ^ nq) := by
        rw [← map_mul]
        congr 1
        calc ((uq * up⁻¹ : Aₚˣ) : Aₚ) * π ^ (nq - np) * ((up : Aₚ) * π ^ np)
            = (uq : Aₚ) * ((up⁻¹ : Aₚˣ) * (up : Aₚ)) * (π ^ (nq - np) * π ^ np) := by
                simp only [Units.val_mul]; ring
          _ = (uq : Aₚ) * π ^ nq := by
                rw [Units.inv_mul, mul_one, ← pow_add, Nat.sub_add_cancel hlt.le]
      rw [one_mul, mul_right_comm, hq_mul, mul_comm]
      exact hpq
    obtain ⟨⟨u, ⟨v, hv⟩⟩, huv⟩ := IsLocalization.surj 𝔓.primeCompl y
    have hvu : algebraMap A Aₚ u = y * algebraMap A Aₚ v := by
      simpa [mul_comm] using huv.symm
    have hu_mem : u ∈ 𝔓 := by
      have hu_map : algebraMap A Aₚ u ∈ maximalIdeal Aₚ := by
        rw [hvu]; exact Ideal.mul_mem_right _ _ hy_max
      by_contra hu_not
      exact (IsLocalRing.notMem_maximalIdeal.mpr (IsLocalization.map_units Aₚ (⟨u, hu_not⟩ : 𝔓.primeCompl))) hu_map
    have huvL : algebraMap A L u * h = algebraMap A L v := by
      have h1 : algebraMap Aₚ L (algebraMap A Aₚ u) * h = algebraMap Aₚ L (y * algebraMap A Aₚ v) * h := by
        rw [hvu]
      rw [← IsScalarTower.algebraMap_apply A Aₚ L] at h1
      rw [map_mul, mul_assoc, mul_comm (algebraMap Aₚ L (algebraMap A Aₚ v)) h, ← mul_assoc, hyh,
        one_mul, ← IsScalarTower.algebraMap_apply A Aₚ L] at h1
      exact h1
    have hub_eq : u * b = algebraMap O A ϖ ^ m * v := by
      apply FaithfulSMul.algebraMap_injective A L
      rw [map_mul, map_mul, ← hmh, ← huvL]; ring
    have hq_eq : qInf u * qInf b = PowerSeries.C ϖ ^ m * qInf v := by
      have := congrArg qInf hub_eq
      simpa [map_mul, map_pow, hqInf_ϖ] using this
    rw [hqb, mul_comm (PowerSeries.C ϖ ^ m) q_h, ← mul_assoc] at hq_eq
    have hCϖm : (PowerSeries.C ϖ : PowerSeries O) ^ m ≠ 0 := by
      apply pow_ne_zero
      intro h0; exact hϖ.ne_zero (by simpa using congrArg PowerSeries.constantCoeff h0)
    have hcancel : qInf u * q_h = qInf v := by
      have hdiff : PowerSeries.C ϖ ^ m * (qInf u * q_h - qInf v) = 0 := by
        linear_combination (mul_comm (PowerSeries.C ϖ ^ m) (qInf u * q_h)).trans hq_eq
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact absurd h0 hCϖm
      · exact sub_eq_zero.mp h0
    have hv_mem : v ∈ 𝔓 := by
      change qInf v ∈ Ideal.span {PowerSeries.C ϖ}
      rw [← hcancel]
      exact Ideal.mul_mem_right _ _ hu_mem
    exact hv hv_mem
  obtain ⟨z, hz⟩ := hh_mem
  obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj 𝔓.primeCompl z
  have hsh : algebraMap A L s * h = algebraMap A L a := by
    have h1 := congrArg (algebraMap Aₚ L) has
    rw [map_mul, ← IsScalarTower.algebraMap_apply A Aₚ L, ← IsScalarTower.algebraMap_apply A Aₚ L,
      hz, mul_comm] at h1
    exact h1
  refine ⟨s, a, hs, hsh, ?_⟩
  have hsb : s * b = algebraMap O A ϖ ^ m * a := by
    apply FaithfulSMul.algebraMap_injective A L
    rw [map_mul, map_mul, ← hmh, ← hsh]; ring
  have hsb_inf : qInf s * qInf b = PowerSeries.C ϖ ^ m * qInf a := by
    have := congrArg qInf hsb
    simpa [map_mul, map_pow, hqInf_ϖ] using this
  rw [hqb] at hsb_inf
  have hCϖm : (PowerSeries.C ϖ : PowerSeries O) ^ m ≠ 0 := by
    apply pow_ne_zero
    intro h0; exact hϖ.ne_zero (by simpa using congrArg PowerSeries.constantCoeff h0)
  have hsq : qInf s * q_h = qInf a := by
    have hdiff : PowerSeries.C ϖ ^ m * (qInf s * q_h - qInf a) = 0 := by
      linear_combination (by ring : PowerSeries.C ϖ ^ m * (qInf s * q_h) = qInf s * (PowerSeries.C ϖ ^ m * q_h)).trans hsb_inf
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 hCϖm
    · exact sub_eq_zero.mp h0
  rw [map_sub, ← hsq, ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ hqh1

end PrimeEqualityContradiction

end Lib.HilbertModularForms.Silliman.Dyadic
