module

public import Lib.HilbertGalois.Rational.SplittingPrimes
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Splitting trichotomy of a rational prime in `K_d = ℚ(√d)`

For `d` prime (so `[K_d : ℚ] = 2`) and a prime `w` of `𝓞 K_d` above a rational prime `q`, exactly
one of: `(q) = w w'` with `w' ≠ w` and `N w = N w' = q` (split); `(q) = w` with `N w = q²` (inert);
`(q) = w²` with `N w = q` (ramified).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace Lib.HilbertGalois.Rational

/-- **Splitting trichotomy** for a prime `w ∋ q` of `𝓞 K_d`, `d` prime (`∑ e_i f_i = 2`). -/
theorem quadPrime_trichotomy {d q : ℕ} (hd : d.Prime) (hq : q.Prime)
    (w : HeightOneSpectrum (𝓞 (realQuadField d))) (hqw : (q : 𝓞 (realQuadField d)) ∈ w.asIdeal) :
    (∃ w' : HeightOneSpectrum (𝓞 (realQuadField d)), w' ≠ w ∧
        Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal * w'.asIdeal ∧
        Ideal.absNorm w.asIdeal = q ∧ Ideal.absNorm w'.asIdeal = q) ∨
      (Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal ∧ Ideal.absNorm w.asIdeal = q ^ 2) ∨
      (Ideal.span {(q : 𝓞 (realQuadField d))} = w.asIdeal ^ 2 ∧ Ideal.absNorm w.asIdeal = q) := by
  let K := realQuadField d
  have : Fact q.Prime := ⟨hq⟩
  let pZ : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hpZ_prime : pZ.IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  have hpZ_ne : pZ ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hq.ne_zero)
  have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal hpZ_ne
  have liesOver_of_mem : ∀ {Q : Ideal (𝓞 K)}, Q.IsPrime → ((q : ℕ) : 𝓞 K) ∈ Q → Q.LiesOver pZ := by
    intro Q hQp hqQ
    rw [Ideal.liesOver_iff, Ideal.under_def]
    have hle : pZ ≤ Q.comap (algebraMap ℤ (𝓞 K)) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using hqQ))
    exact hpZ_max.eq_of_le (hQp.comap _).ne_top hle
  have hw_over : w.asIdeal.LiesOver pZ := liesOver_of_mem w.isPrime hqw
  let I : Ideal (𝓞 K) := Ideal.span {(q : 𝓞 K)}
  have hI_ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hq.ne_zero)
  have hpZ_map : Ideal.map (algebraMap ℤ (𝓞 K)) pZ = I := by
    simp [pZ, I, Ideal.map_span]
  have hpZ_map_ne : Ideal.map (algebraMap ℤ (𝓞 K)) pZ ≠ ⊥ := by rwa [hpZ_map]
  have hfin : (pZ.primesOver (𝓞 K)).Finite := by
    rw [← IsDedekindDomain.coe_primesOverFinset hpZ_ne]; exact Finset.finite_toSet _
  let _ : Fintype (pZ.primesOver (𝓞 K)) := hfin.fintype
  have hsum : ∑ Q : pZ.primesOver (𝓞 K), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ = 2 := by
    have h := Ideal.sum_ramification_inertia_eq_finrank pZ (𝓞 K)
    rwa [NumberField.RingOfIntegers.rank K, finrank_realQuadField_of_prime hd] at h
  have hef_pos : ∀ Q : pZ.primesOver (𝓞 K), 1 ≤ Q.1.ramificationIdx ℤ ∧ 1 ≤ Q.1.inertiaDeg ℤ := by
    intro Q
    have := Q.2.1; have := Q.2.2
    exact ⟨Ideal.ramificationIdx_pos_of_isDedekindDomain' Q.1 hpZ_ne, Ideal.inertiaDeg_pos Q.1 ℤ⟩
  have hprod_I : ∏ Q : pZ.primesOver (𝓞 K), Q.1 ^ Q.1.ramificationIdx ℤ = I := by
    let F := UniqueFactorizationMonoid.normalizedFactors I
    have hF_count : ∀ Q : pZ.primesOver (𝓞 K), F.count Q.1 = Q.1.ramificationIdx ℤ := by
      intro Q
      have := Q.2.1; have := Q.2.2
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pZ Q.1 hpZ_map_ne, hpZ_map]
    have hmem_F : ∀ Q ∈ F.toFinset, Q ∈ pZ.primesOver (𝓞 K) := by
      intro Q hQ
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)
      have hQp : Q.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
      have hdvd : Q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hQ)
      have hqQ : (q : 𝓞 K) ∈ Q := Ideal.dvd_iff_le.mp hdvd (Ideal.subset_span rfl)
      exact ⟨hQp, liesOver_of_mem hQp hqQ⟩
    have hF_mem : ∀ Q : pZ.primesOver (𝓞 K), Q.1 ∈ F.toFinset := by
      intro Q
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hF_count Q]
      exact (hef_pos Q).1
    calc ∏ Q : pZ.primesOver (𝓞 K), Q.1 ^ Q.1.ramificationIdx ℤ
        = ∏ Q : pZ.primesOver (𝓞 K), Q.1 ^ F.count Q.1 := by
          refine Finset.prod_congr rfl fun Q _ ↦ by rw [hF_count Q]
      _ = ∏ Q ∈ F.toFinset, Q ^ F.count Q := by
          symm
          refine Finset.prod_bij (fun Q hQ ↦ ⟨Q, hmem_F Q hQ⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun Q _ ↦ ⟨Q.1, hF_mem Q, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = F.prod := by
          have h1 : ∏ Q ∈ F.toFinset, id Q ^ F.count Q = (F.map id).prod :=
            (Finset.prod_multiset_map_count F id).symm
          simpa using h1
      _ = I := Ideal.prod_normalizedFactors_eq_self hI_ne
  have hnorm_Q : ∀ Q : pZ.primesOver (𝓞 K), Ideal.absNorm Q.1 = q ^ Q.1.inertiaDeg ℤ := by
    intro Q
    have := Q.2.1; have := Q.2.2
    exact (Ideal.pow_inertiaDeg q Q.1).symm
  let w₀ : pZ.primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hw_over⟩
  have hef_ge1 : ∀ Q : pZ.primesOver (𝓞 K), 1 ≤ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
    fun Q ↦ Nat.mul_pos (hef_pos Q).1 (hef_pos Q).2
  have hrest_eq : w₀.1.ramificationIdx ℤ * w₀.1.inertiaDeg ℤ +
      ∑ Q ∈ Finset.univ.erase w₀, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ = 2 := by
    rw [Finset.add_sum_erase Finset.univ
      (fun Q : pZ.primesOver (𝓞 K) ↦ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ)
      (Finset.mem_univ w₀), hsum]
  have hle2 : w₀.1.ramificationIdx ℤ * w₀.1.inertiaDeg ℤ ≤ 2 := by omega
  have hcases : (w₀.1.ramificationIdx ℤ = 1 ∧ w₀.1.inertiaDeg ℤ = 1) ∨
      (w₀.1.ramificationIdx ℤ = 1 ∧ w₀.1.inertiaDeg ℤ = 2) ∨
      (w₀.1.ramificationIdx ℤ = 2 ∧ w₀.1.inertiaDeg ℤ = 1) := by
    rcases hef_pos w₀ with ⟨he, hf⟩
    have : w₀.1.ramificationIdx ℤ ≤ 2 := by nlinarith
    have : w₀.1.inertiaDeg ℤ ≤ 2 := by nlinarith
    interval_cases w₀.1.ramificationIdx ℤ <;> interval_cases w₀.1.inertiaDeg ℤ <;> simp_all
  have uniq_of_prod2 : w₀.1.ramificationIdx ℤ * w₀.1.inertiaDeg ℤ = 2 →
      (Finset.univ : Finset (pZ.primesOver (𝓞 K))) = {w₀} := fun hprod2 ↦ by
    rw [← Finset.insert_erase (Finset.mem_univ w₀)]
    have hempty : Finset.univ.erase w₀ = ∅ := by
      by_contra h
      obtain ⟨Q, hQ⟩ := Finset.ne_empty_iff_nonempty.mp h
      have hpos := hef_ge1 Q
      have hle := Finset.single_le_sum (f := fun R : pZ.primesOver (𝓞 K) ↦
        R.1.ramificationIdx ℤ * R.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _) hQ
      omega
    simp [hempty]
  rcases hcases with ⟨he1, hf1⟩ | ⟨he1, hf2⟩ | ⟨he2, hf1⟩
  · -- Case 1: e = 1, f = 1 -> split
    left
    have hrest : ∑ Q ∈ Finset.univ.erase w₀, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ = 1 := by
      rw [he1, hf1, mul_one] at hrest_eq; omega
    have hcard1 : (Finset.univ.erase w₀).card = 1 := by
      have hge : (Finset.univ.erase w₀).card ≤
          ∑ Q ∈ Finset.univ.erase w₀, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
        calc (Finset.univ.erase w₀).card = ∑ _Q ∈ Finset.univ.erase w₀, 1 := by simp
          _ ≤ ∑ Q ∈ Finset.univ.erase w₀, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
            Finset.sum_le_sum fun Q _ ↦ hef_ge1 Q
      have hne : (Finset.univ.erase w₀).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hrest
      have hpos : 0 < (Finset.univ.erase w₀).card := Finset.Nonempty.card_pos hne
      omega
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have hw₁_mem : w₁ ∈ Finset.univ.erase w₀ := hw₁_eq ▸ Finset.mem_singleton_self w₁
    have hw₁_ne : w₁ ≠ w₀ := (Finset.mem_erase.mp hw₁_mem).1
    have hw₁_ef : w₁.1.ramificationIdx ℤ * w₁.1.inertiaDeg ℤ = 1 := by
      rw [hw₁_eq, Finset.sum_singleton] at hrest; exact hrest
    have he₁ : w₁.1.ramificationIdx ℤ = 1 := Nat.eq_one_of_mul_eq_one_right hw₁_ef
    have hf₁ : w₁.1.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_left hw₁_ef
    have hw₁_ne_bot : w₁.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ_ne w₁.1
    let w' : HeightOneSpectrum (𝓞 K) := ⟨w₁.1, w₁.2.1, hw₁_ne_bot⟩
    refine ⟨w', fun h ↦ hw₁_ne (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)), ?_, ?_, ?_⟩
    · have hpair : (Finset.univ : Finset (pZ.primesOver (𝓞 K))) = {w₀, w₁} := by
        rw [← Finset.insert_erase (Finset.mem_univ w₀), hw₁_eq]
      change I = w.asIdeal * w'.asIdeal
      rw [← hprod_I, hpair, Finset.prod_pair hw₁_ne.symm, he1, he₁, pow_one, pow_one]
    · simpa [w₀, hf1] using hnorm_Q w₀
    · simpa [w', hf₁] using hnorm_Q w₁
  · -- Case 2: e = 1, f = 2 -> inert
    right; left
    have heq := uniq_of_prod2 (by rw [he1, hf2])
    refine ⟨?_, ?_⟩
    · change I = w.asIdeal
      rw [← hprod_I, heq, Finset.prod_singleton, he1, pow_one]
    · simpa [w₀, hf2] using hnorm_Q w₀
  · -- Case 3: e = 2, f = 1 -> ramified
    right; right
    have heq := uniq_of_prod2 (by rw [he2, hf1])
    refine ⟨?_, ?_⟩
    · change I = w.asIdeal ^ 2
      rw [← hprod_I, heq, Finset.prod_singleton, he2]
    · simpa [w₀, hf1] using hnorm_Q w₀

end Lib.HilbertGalois.Rational
