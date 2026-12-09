module

public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dedekind-domain ideal prime-power extraction helpers

Provides `v0_ideal_power_gen` and `dedekind_prime_power_div` for `FinSplitField`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace Lib.HilbertGalois.SJL

private lemma multiset_prod_le_prime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (S : Multiset (Ideal R))
    (hS : ∀ Q ∈ S, Q.IsPrime ∧ Q ≠ ⊥) (hle : S.prod ≤ P) : P ∈ S := by
  have h_ex : ∃ Q ∈ S, Q ≤ P := by
    clear hS
    induction S using Multiset.induction with
    | empty => simp [hP.ne_top] at hle
    | cons Q s ih =>
      rw [Multiset.prod_cons] at hle
      rcases hP.mul_le.mp hle with hQ | hs
      · exact ⟨Q, Multiset.mem_cons_self _ _, hQ⟩
      · obtain ⟨Q', hQ's, hQ'le⟩ := ih hs
        exact ⟨Q', Multiset.mem_cons_of_mem hQ's, hQ'le⟩
  obtain ⟨Q, hQ_mem, hQ_le⟩ := h_ex
  have ⟨hQp, hQne⟩ := hS Q hQ_mem
  have hQ_eq : Q = P := (Ring.DimensionLEOne.maximalOfPrime hQne hQp).eq_of_le hP.ne_top hQ_le
  exact hQ_eq ▸ hQ_mem

private lemma pow_le_prime_of_pos {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : P.IsPrime) : ∀ {n : ℕ}, 0 < n → J ^ n ≤ P → J ≤ P
  | 0, hn, _ => absurd hn (lt_irrefl 0)
  | 1, _, hle => by simpa using hle
  | n + 2, _, hle => by
    rw [pow_succ] at hle
    rcases hP.mul_le.mp hle with h1 | h2
    · exact pow_le_prime_of_pos hP (Nat.succ_pos n) h1
    · exact h2

/-- Given a nonzero prime ideal `P` of a Dedekind domain `R` with `P^h = (π)` (`0 < h`), every
nonzero `y : R` satisfies `y^h = π^k * u` with `u ∉ P` (and `0 < k` when `y ∈ P`). -/
theorem dedekind_prime_power_div {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP_prime : P.IsPrime) (hP_ne : P ≠ ⊥)
    {h : ℕ} (hh : 0 < h) {π : R} (hπ_eq : P ^ h = Ideal.span {π})
    {y : R} (hy0 : y ≠ 0) :
    ∃ (k : ℕ) (u : R), u ∉ P ∧ y ^ h = π ^ k * u ∧ (y ∈ P → 0 < k) := by
  let Iy : Ideal R := Ideal.span {y}
  have hIy0 : Iy ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hy0
  let fac := UniqueFactorizationMonoid.normalizedFactors Iy
  have hfac_prod : fac.prod = Iy := Ideal.prod_normalizedFactors_eq_self hIy0
  have hfac_prime : ∀ Q ∈ fac, Q.IsPrime ∧ Q ≠ ⊥ := fun Q hQ ↦
    ⟨((Ideal.mem_normalizedFactors_iff hIy0).mp hQ).1,
      UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ⟩
  let k := fac.count P
  let rest := fac.filter (· ≠ P)
  have hfac_split : fac = Multiset.replicate k P + rest := by
    ext Q; by_cases hQ : Q = P
    · subst hQ; simp [k, rest]
    · have hrep0 : Multiset.count Q (Multiset.replicate k P) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hQ (Multiset.mem_replicate.mp hmem).2
      rw [Multiset.count_add, hrep0, zero_add]
      simp [rest, hQ]
  have hIy_eq : Iy = P ^ k * rest.prod := by
    rw [← hfac_prod, hfac_split, Multiset.prod_add, Multiset.prod_replicate]
  have hrest_nle : ¬ (rest.prod ≤ P) := fun hle ↦
    (Multiset.mem_filter.mp (multiset_prod_le_prime hP_prime rest
      (fun Q hQ ↦ hfac_prime Q (Multiset.mem_of_mem_filter hQ)) hle)).2 rfl
  have hIy_pow : Ideal.span {y ^ h} = Ideal.span {π ^ k} * rest.prod ^ h := by
    conv_lhs => rw [← Ideal.span_singleton_pow]
    change Iy ^ h = _
    rw [hIy_eq, mul_pow, ← pow_mul, mul_comm k h, pow_mul, hπ_eq, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ : π ^ k ∣ y ^ h := by
    rw [← Ideal.span_singleton_le_span_singleton, hIy_pow]
    exact Ideal.mul_le_left
  refine ⟨k, u, ?_, hu, ?_⟩
  · intro huP
    have hle1 : P ^ (k * h) * rest.prod ^ h ≤ P ^ (k * h) * P := by
      calc P ^ (k * h) * rest.prod ^ h
          = Ideal.span {π ^ k} * rest.prod ^ h := by
            rw [← Ideal.span_singleton_pow, ← hπ_eq, ← pow_mul, mul_comm h k]
        _ = Ideal.span {y ^ h} := hIy_pow.symm
        _ = Ideal.span {π ^ k} * Ideal.span {u} := by rw [hu, Ideal.span_singleton_mul_span_singleton]
        _ = P ^ (k * h) * Ideal.span {u} := by
            rw [← Ideal.span_singleton_pow, ← hπ_eq, ← pow_mul, mul_comm h k]
        _ ≤ P ^ (k * h) * P := Ideal.mul_mono_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huP))
    have hPk0 : P ^ (k * h) ≠ ⊥ := pow_ne_zero _ hP_ne
    have hle3 : rest.prod ^ h ≤ P :=
      Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPk0).mp (Ideal.dvd_iff_le.mpr hle1))
    exact hrest_nle (pow_le_prime_of_pos hP_prime hh hle3)
  · intro hyP
    have hle : fac.prod ≤ P := by
      rw [hfac_prod]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyP)
    exact Multiset.count_pos.mpr (multiset_prod_le_prime hP_prime fac hfac_prime hle)

end Lib.HilbertGalois.SJL
