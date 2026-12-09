module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.NormGaussSumPrime
import Lib.HilbertGalois.Rational.QuadGaussSumSign
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Global quadratic norm Gauss sum for all `B ≥ 1`

* `normGaussSum_d_pow`: for `j ≥ 1` and `d ∤ s`, `normGaussSum d (d^j) s = (s / d) · √d · d^j`
  (diagonalizing `4 N = (2p + q)² - d q²` into `quadExpSum_d_pow` at `d^j` and `d^{j-1}`).
* `normGaussSum_eq_of_not_dvd`: for `1 ≤ B`, `d ∤ B`, `gcd(B, s) = 1`,
  `normGaussSum d B s = (B / d) · B`.
* `normGaussSum_eq_of_dvd`: for `1 ≤ B`, `d ∣ B`, `gcd(B, s) = 1`,
  `normGaussSum d B s = (s / d) · √d · B`.
-/

@[expose] public section

noncomputable section

open Complex

namespace Lib.HilbertGalois.Rational

private lemma cexp_norm_mod (M : ℕ) (hM : M ≠ 0) {x y : ℤ} (h : (M : ℤ) ∣ x - y) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (M : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / (M : ℂ)) := by
  obtain ⟨k, hk⟩ := h
  have hx : x = y + k * M := by linarith
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have harg : 2 * Real.pi * Complex.I * (x : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * (y : ℂ) / (M : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hx]; push_cast; field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_range_periodic (t M : ℕ) (g : ℕ → ℂ) (hg : ∀ x, g (x + M) = g x) :
    ∑ q ∈ Finset.range (t * M), g q = (t : ℂ) * ∑ r ∈ Finset.range M, g r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hper : ∀ k x, g (k * M + x) = g x := by
      intro k x
      induction k with
      | zero => simp
      | succ k ihk => rw [Nat.succ_mul, add_assoc, add_comm M x, ← add_assoc, hg, ihk]
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have h2 : ∑ r ∈ Finset.range M, g (t * M + r) = ∑ r ∈ Finset.range M, g r :=
      Finset.sum_congr rfl fun r _ ↦ hper t r
    rw [h2]; push_cast; ring

private lemma sum_range_affine_zmod (M : ℕ) (hM : M ≠ 0) (hcop : Nat.Coprime 2 M) (q : ℕ)
    (f : ℤ → ℂ) (hf : ∀ x y : ℤ, (M : ℤ) ∣ x - y → f x = f y) :
    ∑ p ∈ Finset.range M, f (2 * (p : ℤ) + (q : ℤ)) = ∑ u ∈ Finset.range M, f (u : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
  have hu : IsUnit (2 : ZMod (m + 1)) := (ZMod.isUnit_iff_coprime 2 (m + 1)).mpr hcop
  let φ : ZMod (m + 1) → ZMod (m + 1) := fun p ↦ (2 : ZMod (m + 1)) * p + (q : ZMod (m + 1))
  have hφ : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, rfl⟩
    exact hu.mul_left_cancel (add_right_cancel hab)
  have hL : ∑ p ∈ Finset.range (m + 1), f (2 * (p : ℤ) + (q : ℤ)) =
      ∑ p : ZMod (m + 1), f (2 * (p.val : ℤ) + (q : ℤ)) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  have hR : ∑ u ∈ Finset.range (m + 1), f (u : ℤ) = ∑ u : ZMod (m + 1), f (u.val : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [hL, hR]
  have hcongr : ∑ p : ZMod (m + 1), f (2 * (p.val : ℤ) + (q : ℤ)) =
      ∑ p : ZMod (m + 1), f ((φ p).val : ℤ) := by
    refine Finset.sum_congr rfl fun p _ ↦ hf _ _ ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [φ]
  rw [hcongr]
  exact Fintype.sum_bijective φ hφ _ _ fun _ ↦ rfl

private lemma legendreSym_neg_one_of_mod_eight {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) :
    legendreSym d (-1) = 1 := by
  have hd2 : d ≠ 2 := by omega
  rw [legendreSym.at_neg_one hd2]
  have hd4 : (d : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod, show d % 4 = 1 by omega]; rfl
  rw [hd4]
  rfl

private lemma legendreSym_two_of_mod_eight {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) :
    legendreSym d 2 = 1 := by
  have hd2 : d ≠ 2 := by omega
  rw [legendreSym.at_two hd2]
  have hd8' : (d : ZMod 8) = 1 := by
    rw [← ZMod.natCast_mod, hd8]; rfl
  rw [hd8']
  rfl

private lemma not_dvd_of_isCoprime {p : ℕ} (hp : p.Prime) {B : ℕ} (hpB : p ∣ B)
    {s : ℤ} (hs : IsCoprime (B : ℤ) s) : ¬ (p : ℤ) ∣ s := by
  intro hps
  obtain ⟨u, v, huv⟩ := hs
  have hpB' : (p : ℤ) ∣ (B : ℤ) := Int.natCast_dvd_natCast.mpr hpB
  have h1 : (p : ℤ) ∣ (1 : ℕ) := by
    change (p : ℤ) ∣ 1
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hpB' u) (dvd_mul_of_dvd_right hps v)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

private lemma isCoprime_of_dvd_left {A B : ℕ} (hAB : A ∣ B) {s : ℤ} (hs : IsCoprime (B : ℤ) s) :
    IsCoprime (A : ℤ) s := by
  obtain ⟨u, v, huv⟩ := hs
  obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hAB
  exact ⟨u * k, v, by linear_combination huv - u * hk⟩

/-- Ramified prime powers `d^j` (`j ≥ 1`, `d ∤ s`): `normGaussSum d (d^j) s = (s / d) · √d · d^j`. -/
theorem normGaussSum_d_pow {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) {j : ℕ} (hj : 1 ≤ j)
    {s : ℤ} (hs : ¬ (d : ℤ) ∣ s) :
    normGaussSum d (d ^ j) s =
      (legendreSym d s : ℂ) * (Real.sqrt d : ℂ) * ((d ^ j : ℕ) : ℂ) := by
  obtain ⟨r, hr⟩ : ∃ r, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  subst hr
  have hd_prime : d.Prime := Fact.out
  have hd_ne : d ≠ 0 := hd_prime.ne_zero
  have hdr_ne : d ^ r ≠ 0 := pow_ne_zero r hd_ne
  have hdj_ne : d ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hd_ne
  have hodd_d : Odd d := Nat.odd_iff.mpr (by omega)
  have hcop2 : Nat.Coprime 2 (d ^ (r + 1)) := Nat.Coprime.pow_right (r + 1) (by simpa using hodd_d)
  have hcop4 : IsCoprime (4 : ℤ) ((d ^ (r + 1) : ℕ) : ℤ) := by
    have h4 : Nat.Coprime 4 (d ^ (r + 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact hcop2.pow_left 2
    exact_mod_cast h4.isCoprime
  obtain ⟨c, m, hcm⟩ := hcop4
  have hcm' : 4 * c + (d : ℤ) ^ (r + 1) * m = 1 := by push_cast at hcm; linarith
  have hk0 : 4 * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1 := by omega
  have hd_dvd_dj : (d : ℤ) ∣ (d : ℤ) ^ (r + 1) := dvd_pow_self (d : ℤ) (Nat.succ_ne_zero r)
  have hdc : ¬ (d : ℤ) ∣ c := by
    intro h
    have h1 : (d : ℤ) ∣ (1 : ℕ) := by
      change (d : ℤ) ∣ 1
      rw [← hcm']
      exact dvd_add (dvd_mul_of_dvd_right h 4) (dvd_mul_of_dvd_left hd_dvd_dj m)
    exact hd_prime.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hleg_c : legendreSym d c = 1 := by
    have h4c_mod : ((4 * c : ℤ) : ZMod d) = 1 := by
      rw [← sub_eq_zero]
      have hdvd : (d : ℤ) ∣ 4 * c - 1 := ⟨-m * (d : ℤ) ^ r, by
        have hdj_eq : (d : ℤ) ^ (r + 1) = (d : ℤ) * (d : ℤ) ^ r := pow_succ' (d : ℤ) r
        linear_combination hcm' - m * hdj_eq⟩
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * c - 1) d).mpr hdvd
    have hleg_4c : legendreSym d (4 * c) = 1 := by
      have : legendreSym d (4 * c) = legendreSym d 1 := by
        simp only [legendreSym]; congr 1; exact_mod_cast h4c_mod
      rw [this]; simp
    rw [show (4 * c : ℤ) = 2 * 2 * c by ring, legendreSym.mul, legendreSym.mul,
      legendreSym_two_of_mod_eight hd8] at hleg_4c
    simpa using hleg_4c
  have hleg_sc : legendreSym d (s * c) = legendreSym d s := by
    rw [legendreSym.mul, hleg_c, mul_one]
  have hleg_nsc : legendreSym d (-(s * c)) = legendreSym d s := by
    rw [show -(s * c) = (-1) * (s * c) by ring, legendreSym.mul,
      legendreSym_neg_one_of_mod_eight hd8, one_mul, hleg_sc]
  have hd_primeZ : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd_prime
  have hd_sc : ¬ (d : ℤ) ∣ s * c := hd_primeZ.dvd_mul.not.mpr (not_or.mpr ⟨hs, hdc⟩)
  have hd_nsc : ¬ (d : ℤ) ∣ -(s * c) := fun h ↦ hd_sc (Int.dvd_neg.mp h)
  have hsplit : ∀ p q : ℕ,
      Complex.exp (2 * Real.pi * Complex.I *
        (((s * ((p : ℤ) ^ 2 + (p : ℤ) * (q : ℤ) - ((d : ℤ) - 1) / 4 * (q : ℤ) ^ 2)) : ℤ) : ℂ) /
          ((d ^ (r + 1) : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((s * c * (2 * (p : ℤ) + (q : ℤ)) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) := by
    intro p q
    rw [← Complex.exp_add]
    have hadd : 2 * Real.pi * Complex.I *
        (((s * c * (2 * (p : ℤ) + (q : ℤ)) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ) +
        2 * Real.pi * Complex.I *
        (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ) =
        2 * Real.pi * Complex.I *
        (((s * c * (2 * (p : ℤ) + (q : ℤ)) ^ 2 + -(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) /
        ((d ^ (r + 1) : ℕ) : ℂ) := by push_cast; ring
    rw [hadd]
    refine cexp_norm_mod (d ^ (r + 1)) hdj_ne ⟨s * ((p : ℤ) ^ 2 + (p : ℤ) * (q : ℤ) -
      ((d : ℤ) - 1) / 4 * (q : ℤ) ^ 2) * m, ?_⟩
    push_cast
    linear_combination -(s * c * (q : ℤ) ^ 2) * hk0 -
      (s * ((p : ℤ) ^ 2 + (p : ℤ) * (q : ℤ) - ((d : ℤ) - 1) / 4 * (q : ℤ) ^ 2)) * hcm'
  have hinner : ∀ q : ℕ,
      ∑ p ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
        (((s * c * (2 * (p : ℤ) + (q : ℤ)) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) =
      ∑ u ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
        (((s * c * (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) := fun q ↦ by
    refine sum_range_affine_zmod (d ^ (r + 1)) hdj_ne hcop2 q
      (fun x ↦ Complex.exp (2 * Real.pi * Complex.I *
        (((s * c * x ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)))
      fun x y hxy ↦ cexp_norm_mod (d ^ (r + 1)) hdj_ne ?_
    obtain ⟨k, hk⟩ := hxy
    exact ⟨s * c * (x + y) * k, by linear_combination (s * c * (x + y)) * hk⟩
  have hsum_q :
      ∑ q ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
        (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) =
      (d : ℂ) * ∑ q ∈ Finset.range (d ^ r), Complex.exp (2 * Real.pi * Complex.I *
        (((-(s * c) * (q : ℤ) ^ 2 : ℤ) : ℂ) / ((d ^ r : ℕ) : ℂ))) := by
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    have hdrC : ((d ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdr_ne
    have hsimp : ∀ q : ℕ,
        Complex.exp (2 * Real.pi * Complex.I *
          (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((-(s * c) * (q : ℤ) ^ 2 : ℤ) : ℂ) / ((d ^ r : ℕ) : ℂ))) := fun q ↦ by
      congr 1; push_cast; field_simp; ring
    simp_rw [hsimp]
    rw [pow_succ']
    refine sum_range_periodic d (d ^ r) _ fun q ↦ ?_
    simp_rw [← mul_div_assoc]
    refine cexp_norm_mod (d ^ r) hdr_ne ⟨-(s * c) * (2 * (q : ℤ) + ((d ^ r : ℕ) : ℤ)), ?_⟩
    push_cast; ring
  have hsum_u :
      ∑ u ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
        (((s * c * (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) =
      (legendreSym d s : ℂ) ^ (r + 1) * (d : ℂ) ^ ((r + 1) / 2) *
        (if Odd (r + 1) then (Real.sqrt d : ℂ) else 1) := by
    simp_rw [mul_div_assoc]
    rw [quadExpSum_d_pow hd8 (r + 1) hd_sc, hleg_sc]
  have hprod_eq : normGaussSum d (d ^ (r + 1)) s =
      (∑ u ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
        (((s * c * (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ))) *
      ∑ q ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
        (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) := by
    unfold normGaussSum
    rw [Finset.sum_comm]
    calc ∑ q ∈ Finset.range (d ^ (r + 1)), ∑ p ∈ Finset.range (d ^ (r + 1)), _
        = ∑ q ∈ Finset.range (d ^ (r + 1)), ∑ p ∈ Finset.range (d ^ (r + 1)),
            (Complex.exp (2 * Real.pi * Complex.I *
              (((s * c * (2 * (p : ℤ) + (q : ℤ)) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ))) :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ hsplit p q
      _ = ∑ q ∈ Finset.range (d ^ (r + 1)),
            (∑ u ∈ Finset.range (d ^ (r + 1)), Complex.exp (2 * Real.pi * Complex.I *
              (((s * c * (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((-(s * c) * (d : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℂ)) / ((d ^ (r + 1) : ℕ) : ℂ)) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.sum_mul, hinner q]
      _ = _ := by rw [← Finset.mul_sum]
  rw [hprod_eq, hsum_u, hsum_q, quadExpSum_d_pow hd8 r hd_nsc, hleg_nsc]
  have hleg_sq : (legendreSym d s : ℂ) * (legendreSym d s : ℂ) = 1 := by
    rcases legendreSym.eq_one_or_neg_one d (by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hs) with h | h <;> simp [h]
  have hleg_pow : ∀ n : ℕ, (legendreSym d s : ℂ) ^ (n + 1) * (legendreSym d s : ℂ) ^ n =
      (legendreSym d s : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      calc (legendreSym d s : ℂ) ^ (n + 2) * (legendreSym d s : ℂ) ^ (n + 1)
          = ((legendreSym d s : ℂ) * (legendreSym d s : ℂ)) *
              ((legendreSym d s : ℂ) ^ (n + 1) * (legendreSym d s : ℂ) ^ n) := by ring
        _ = (legendreSym d s : ℂ) := by rw [hleg_sq, one_mul, ihn]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hodd1 : Odd (k + k + 1) := ⟨k, by omega⟩
    have hnot : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
    have hdiv1 : (k + k + 1) / 2 = k := by omega
    have hdiv2 : (k + k) / 2 = k := by omega
    simp only [hodd1, hnot, ↓reduceIte, hdiv1, hdiv2]
    calc (legendreSym d s : ℂ) ^ (k + k + 1) * (d : ℂ) ^ k * (Real.sqrt d : ℂ) *
          ((d : ℂ) * ((legendreSym d s : ℂ) ^ (k + k) * (d : ℂ) ^ k * 1))
        = ((legendreSym d s : ℂ) ^ (k + k + 1) * (legendreSym d s : ℂ) ^ (k + k)) *
            (Real.sqrt d : ℂ) * ((d : ℂ) ^ (k + k + 1)) := by ring
      _ = (legendreSym d s : ℂ) * (Real.sqrt d : ℂ) * ((d ^ (k + k + 1) : ℕ) : ℂ) := by
        rw [hleg_pow]; push_cast; ring
  · have hnot1 : ¬ Odd (2 * k + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩
    have hodd2 : Odd (2 * k + 1) := ⟨k, by omega⟩
    have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    simp only [hnot1, hodd2, ↓reduceIte, hdiv1, hdiv2]
    calc (legendreSym d s : ℂ) ^ (2 * k + 1 + 1) * (d : ℂ) ^ (k + 1) * 1 *
          ((d : ℂ) * ((legendreSym d s : ℂ) ^ (2 * k + 1) * (d : ℂ) ^ k * (Real.sqrt d : ℂ)))
        = ((legendreSym d s : ℂ) ^ (2 * k + 1 + 1) * (legendreSym d s : ℂ) ^ (2 * k + 1)) *
            (Real.sqrt d : ℂ) * ((d : ℂ) ^ (2 * k + 1 + 1)) := by ring
      _ = (legendreSym d s : ℂ) * (Real.sqrt d : ℂ) * ((d ^ (2 * k + 1 + 1) : ℕ) : ℂ) := by
        rw [hleg_pow]; push_cast; ring

/-- Global norm Gauss sum for `d ∤ B`, `gcd(B, s) = 1`: `normGaussSum d B s = (B / d) · B`. -/
theorem normGaussSum_eq_of_not_dvd {d B : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hB : 1 ≤ B) (hdB : ¬ d ∣ B) {s : ℤ} (hs : IsCoprime (B : ℤ) s) :
    normGaussSum d B s = (legendreSym d (B : ℤ) : ℂ) * (B : ℂ) := by
  induction B using Nat.strong_induction_on generalizing s with
  | ind B ih =>
    rcases eq_or_lt_of_le hB with rfl | hB1
    · simp [normGaussSum]
    · set p := B.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have hpB : p ∣ B := Nat.minFac_dvd B
      have hpd : p ≠ d := fun h ↦ hdB (h ▸ hpB)
      set j := B.factorization p
      have hj : 1 ≤ j := hp.factorization_pos_of_dvd (by omega) hpB
      set A := B / p ^ j
      have hBA : p ^ j * A = B := Nat.ordProj_mul_ordCompl_eq_self B p
      have hB_ne : B ≠ 0 := Nat.ne_of_gt hB
      have hcop : Nat.Coprime (p ^ j) A := (Nat.coprime_ordCompl hp hB_ne).pow_left j
      have hA_ne : A ≠ 0 := by intro h; rw [h, mul_zero] at hBA; omega
      have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero hA_ne
      have hpj_gt1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
      have hA_lt : A < B := by nlinarith
      have hAB : A ∣ B := ⟨p ^ j, by linarith⟩
      have hdA : ¬ d ∣ A := fun h ↦ hdB (dvd_trans h hAB)
      have hcop_As : IsCoprime (A : ℤ) (s * ((p ^ j : ℕ) : ℤ)) :=
        (isCoprime_of_dvd_left hAB hs).mul_right (by exact_mod_cast hcop.symm.isCoprime)
      have hp_not_s : ¬ (p : ℤ) ∣ s := not_dvd_of_isCoprime hp hpB hs
      have hp_not_A : ¬ (p : ℤ) ∣ (A : ℤ) := by
        intro h
        have hpA : p ∣ A := Int.natCast_dvd_natCast.mp h
        have h1 : p ∣ (p ^ j).gcd A := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpA
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hp_not_sA : ¬ (p : ℤ) ∣ s * (A : ℤ) :=
        (Nat.prime_iff_prime_int.mp hp).dvd_mul.not.mpr (not_or.mpr ⟨hp_not_s, hp_not_A⟩)
      have hfirst : normGaussSum d (p ^ j) (s * (A : ℤ)) =
          (legendreSym d ((p ^ j : ℕ) : ℤ) : ℂ) * ((p ^ j : ℕ) : ℂ) := by
        by_cases hp2 : p = 2
        · have hodd : Odd (s * (A : ℤ)) := Int.not_even_iff_odd.mp fun hev ↦ by
            rw [hp2] at hp_not_sA
            exact hp_not_sA (even_iff_two_dvd.mp hev)
          rw [hp2, normGaussSum_two_pow hd8 j hodd]
          have hleg2j : legendreSym d ((2 ^ j : ℕ) : ℤ) = 1 := by
            induction j with
            | zero => simp
            | succ k ihk =>
              push_cast at ihk ⊢
              rw [pow_succ, legendreSym.mul, ihk, legendreSym_two_of_mod_eight hd8, mul_one]
          rw [hleg2j, Int.cast_one, one_mul]
        · exact normGaussSum_odd_prime_pow hd8 hp2 hpd j hp_not_sA
      have hsecond : normGaussSum d A (s * ((p ^ j : ℕ) : ℤ)) =
          (legendreSym d (A : ℤ) : ℂ) * (A : ℂ) := ih A hA_lt hA_pos hdA hcop_As
      rw [← hBA, normGaussSum_mul_coprime hcop, hfirst, hsecond]
      push_cast
      rw [legendreSym.mul]
      push_cast
      ring

/-- Global norm Gauss sum for `d ∣ B`, `gcd(B, s) = 1`: `normGaussSum d B s = (s / d) · √d · B`. -/
theorem normGaussSum_eq_of_dvd {d B : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hB : 1 ≤ B) (hdB : d ∣ B) {s : ℤ} (hs : IsCoprime (B : ℤ) s) :
    normGaussSum d B s = (legendreSym d s : ℂ) * (Real.sqrt d : ℂ) * (B : ℂ) := by
  have hd_prime : d.Prime := Fact.out
  set j := B.factorization d
  have hj : 1 ≤ j := hd_prime.factorization_pos_of_dvd (by omega) hdB
  set A := B / d ^ j
  have hBA : d ^ j * A = B := Nat.ordProj_mul_ordCompl_eq_self B d
  have hB_ne : B ≠ 0 := Nat.ne_of_gt hB
  have hcop : Nat.Coprime (d ^ j) A := (Nat.coprime_ordCompl hd_prime hB_ne).pow_left j
  have hA_ne : A ≠ 0 := by intro h; rw [h, mul_zero] at hBA; omega
  have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero hA_ne
  have hAB : A ∣ B := ⟨d ^ j, by linarith⟩
  have hdA : ¬ d ∣ A := by
    intro h
    have h1 : d ∣ (d ^ j).gcd A := Nat.dvd_gcd (dvd_pow_self d (by omega)) h
    rw [hcop.gcd_eq_one] at h1
    exact hd_prime.not_dvd_one h1
  have hd_not_s : ¬ (d : ℤ) ∣ s := not_dvd_of_isCoprime hd_prime hdB hs
  have hd_not_A : ¬ (d : ℤ) ∣ (A : ℤ) := fun h ↦ hdA (Int.natCast_dvd_natCast.mp h)
  have hd_not_sA : ¬ (d : ℤ) ∣ s * (A : ℤ) :=
    (Nat.prime_iff_prime_int.mp hd_prime).dvd_mul.not.mpr (not_or.mpr ⟨hd_not_s, hd_not_A⟩)
  have hcop_As : IsCoprime (A : ℤ) (s * ((d ^ j : ℕ) : ℤ)) :=
    (isCoprime_of_dvd_left hAB hs).mul_right (by exact_mod_cast hcop.symm.isCoprime)
  have hfirst := normGaussSum_d_pow hd8 hj hd_not_sA
  have hsecond := normGaussSum_eq_of_not_dvd hd8 hA_pos hdA hcop_As
  rw [← hBA, normGaussSum_mul_coprime hcop, hfirst, hsecond]
  have hlegA_sq : (legendreSym d (A : ℤ) : ℂ) * (legendreSym d (A : ℤ) : ℂ) = 1 := by
    rcases legendreSym.eq_one_or_neg_one d (by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd_not_A) with h | h <;> simp [h]
  rw [legendreSym.mul]
  push_cast
  calc ((legendreSym d s : ℂ) * (legendreSym d (A : ℤ) : ℂ)) * (Real.sqrt d : ℂ) * (d : ℂ) ^ j *
        ((legendreSym d (A : ℤ) : ℂ) * (A : ℂ))
      = (legendreSym d s : ℂ) * ((legendreSym d (A : ℤ) : ℂ) * (legendreSym d (A : ℤ) : ℂ)) *
          (Real.sqrt d : ℂ) * ((d : ℂ) ^ j * (A : ℂ)) := by ring
    _ = (legendreSym d s : ℂ) * (Real.sqrt d : ℂ) * ((d : ℂ) ^ j * (A : ℂ)) := by
      rw [hlegA_sq, mul_one]

end Lib.HilbertGalois.Rational
