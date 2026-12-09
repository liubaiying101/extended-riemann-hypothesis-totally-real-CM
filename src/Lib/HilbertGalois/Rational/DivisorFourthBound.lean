module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lemma

/-!
# Elementary fourth-power divisor bound `(Nat.divisors n).card ^ 4 ≤ 20000 * n`

* `pow_four_le_prime_pow`: for `17 ≤ p` and all `e : ℕ`, `(e + 1) ^ 4 ≤ p ^ e`.
* `card_divisors_pow_four_le`: for all `n ≥ 1`, `(Nat.divisors n).card ^ 4 ≤ 20000 * n` (from
  multiplicativity of `d(n)` and explicit finite maxima at `p ∈ {2, 3, 5, 7, 11, 13}`, whose
  product is `≤ 5091 ≤ 20000`).
* `card_divisors_le_twelve_rpow`: real corollary
  `((Nat.divisors n).card : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ)` (since `12 ^ 4 = 20736 ≥ 20000`).
-/

@[expose] public section

namespace Lib.HilbertGalois.Rational

/-- For every `p ≥ 17` and `e : ℕ`, `(e + 1) ^ 4 ≤ p ^ e`. -/
theorem pow_four_le_prime_pow {p : ℕ} (hp : 17 ≤ p) (e : ℕ) : (e + 1) ^ 4 ≤ p ^ e := by
  suffices h : (e + 1) ^ 4 ≤ 17 ^ e from h.trans (Nat.pow_le_pow_left hp e)
  match e with
  | 0 => norm_num
  | e + 1 =>
    induction e with
    | zero => norm_num
    | succ e ih =>
      calc (e + 1 + 1 + 1) ^ 4 ≤ (2 * (e + 1 + 1)) ^ 4 := by gcongr; omega
        _ = 16 * (e + 1 + 1) ^ 4 := by ring
        _ ≤ 17 * 17 ^ (e + 1) := by gcongr; norm_num
        _ = 17 ^ (e + 1 + 1) := by ring

private lemma pow_four_le_mul_pow_of_small {p C e₀ : ℕ}
    (hbase : ∀ e ≤ e₀, (e + 1) ^ 4 ≤ C * p ^ e)
    (hstep : (e₀ + 2) ^ 4 ≤ p * (e₀ + 1) ^ 4) :
    ∀ e, (e + 1) ^ 4 ≤ C * p ^ e := by
  intro e
  induction e with
  | zero => exact hbase 0 (Nat.zero_le _)
  | succ e ih =>
    by_cases he : e + 1 ≤ e₀
    · exact hbase (e + 1) he
    · have he₀ : e₀ ≤ e := by omega
      have hlin : (e₀ + 1) * (e + 2) ≤ (e₀ + 2) * (e + 1) := by nlinarith
      have hpow : (e₀ + 1) ^ 4 * (e + 2) ^ 4 ≤ (e₀ + 1) ^ 4 * (p * (e + 1) ^ 4) := by
        calc (e₀ + 1) ^ 4 * (e + 2) ^ 4
            = ((e₀ + 1) * (e + 2)) ^ 4 := by ring
          _ ≤ ((e₀ + 2) * (e + 1)) ^ 4 := by gcongr
          _ = (e₀ + 2) ^ 4 * (e + 1) ^ 4 := by ring
          _ ≤ p * (e₀ + 1) ^ 4 * (e + 1) ^ 4 := by gcongr
          _ = (e₀ + 1) ^ 4 * (p * (e + 1) ^ 4) := by ring
      have hstep_e : (e + 2) ^ 4 ≤ p * (e + 1) ^ 4 :=
        Nat.le_of_mul_le_mul_left hpow (by positivity)
      calc (e + 1 + 1) ^ 4 = (e + 2) ^ 4 := by ring
        _ ≤ p * (e + 1) ^ 4 := hstep_e
        _ ≤ p * (C * p ^ e) := by gcongr
        _ = C * p ^ (e + 1) := by ring

private def primeConst (p : ℕ) : ℕ :=
  if p = 2 then 41
  else if p = 3 then 10
  else if p = 5 then 4
  else if p = 7 then 3
  else if p = 11 then 2
  else if p = 13 then 2
  else 1

private lemma primeConst_pos (p : ℕ) : 0 < primeConst p := by
  unfold primeConst
  split_ifs <;> norm_num

private lemma pow_four_le_primeConst_mul_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e + 1) ^ 4 ≤ primeConst p * p ^ e := by
  by_cases hp17 : 17 ≤ p
  · have hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 13 := by omega
    simp only [primeConst, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
      ↓reduceIte, one_mul]
    exact pow_four_le_prime_pow hp17 e
  · have hp_le : p ≤ 16 := by omega
    interval_cases p
    all_goals try exact absurd hp (by decide)
    · exact pow_four_le_mul_pow_of_small (e₀ := 5)
        (fun e he => by interval_cases e <;> norm_num [primeConst]) (by norm_num) e
    · exact pow_four_le_mul_pow_of_small (e₀ := 3)
        (fun e he => by interval_cases e <;> norm_num [primeConst]) (by norm_num) e
    · exact pow_four_le_mul_pow_of_small (e₀ := 2)
        (fun e he => by interval_cases e <;> norm_num [primeConst]) (by norm_num) e
    · exact pow_four_le_mul_pow_of_small (e₀ := 1)
        (fun e he => by interval_cases e <;> norm_num [primeConst]) (by norm_num) e
    · exact pow_four_le_mul_pow_of_small (e₀ := 1)
        (fun e he => by interval_cases e <;> norm_num [primeConst]) (by norm_num) e
    · exact pow_four_le_mul_pow_of_small (e₀ := 1)
        (fun e he => by interval_cases e <;> norm_num [primeConst]) (by norm_num) e

private lemma card_divisors_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have himg : (a.divisors ×ˢ b.divisors).image (fun xy : ℕ × ℕ => xy.1 * xy.2) =
      (a * b).divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hx hy, mul_ne_zero ha hb⟩
    · rintro ⟨hd, _⟩
      let x := d.gcd a
      have hx_pos : 0 < x := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
      have hxd : x ∣ d := Nat.gcd_dvd_left d a
      have hxa : x ∣ a := Nat.gcd_dvd_right d a
      have hcop : (d / x).Coprime (a / x) := Nat.coprime_div_gcd_div_gcd hx_pos
      have hmul : x * (d / x) ∣ x * ((a / x) * b) := by
        rwa [Nat.mul_div_cancel' hxd, ← mul_assoc, Nat.mul_div_cancel' hxa]
      have hyb : d / x ∣ b := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hx_pos hmul)
      exact ⟨x, d / x, ⟨⟨hxa, ha⟩, ⟨hyb, hb⟩⟩, Nat.mul_div_cancel' hxd⟩
  rw [← himg, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at h₁ h₂
  have hx1_pos : 0 < x₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pos_of_ne_zero ha)
  have hx12 : x₁ ∣ x₂ :=
    (hab.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right
      ⟨y₁, by linarith⟩
  have hx21 : x₂ ∣ x₁ :=
    (hab.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right
      ⟨y₂, by linarith⟩
  have hx : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
  subst hx
  exact Prod.ext rfl (mul_left_cancel₀ hx1_pos.ne' hxy)

private lemma card_divisors_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (Nat.divisors n).card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [Nat.multiplicative_factorization (fun m => (Nat.divisors m).card)
    (fun _ _ hxy => card_divisors_mul_of_coprime hxy) (by simp) hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.card_map, Finset.card_range]

/-- Elementary multiplicative divisor bound: `(Nat.divisors n).card ^ 4 ≤ 20000 * n` for all
`n ≥ 1`. -/
theorem card_divisors_pow_four_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.divisors n).card ^ 4 ≤ 20000 * n := by
  have hn0 : n ≠ 0 := by omega
  have hprod : ∏ p ∈ n.primeFactors, primeConst p ≤ 20000 := by
    let S₀ : Finset ℕ := {2, 3, 5, 7, 11, 13}
    calc ∏ p ∈ n.primeFactors, primeConst p
        ≤ ∏ p ∈ S₀ ∪ n.primeFactors, primeConst p := by
          rw [← Finset.prod_sdiff (Finset.subset_union_right : n.primeFactors ⊆ S₀ ∪ n.primeFactors)]
          exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun p _ => primeConst_pos p)
      _ = ∏ p ∈ S₀, primeConst p := by
          refine (Finset.prod_subset Finset.subset_union_left fun p _ hp => ?_).symm
          have hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 ∧ p ≠ 13 := by
            simpa [S₀] using hp
          simp [primeConst, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
      _ ≤ 20000 := by norm_num [S₀, primeConst]
  calc (Nat.divisors n).card ^ 4
      = (∏ p ∈ n.primeFactors, (n.factorization p + 1)) ^ 4 := by
        rw [card_divisors_eq_prod_primeFactors hn0]
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 4 := by rw [Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (primeConst p * p ^ n.factorization p) := by
        gcongr with p hp
        exact pow_four_le_primeConst_mul_pow (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, primeConst p) * (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
        Finset.prod_mul_distrib
    _ = (∏ p ∈ n.primeFactors, primeConst p) * n := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn0]
    _ ≤ 20000 * n := by gcongr

/-- Real fourth-root divisor bound: `d(n) ≤ 12 * n ^ (1 / 4)` for all `n ≥ 1`. -/
theorem card_divisors_le_twelve_rpow {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.divisors n).card : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : ((Nat.divisors n).card : ℝ) ^ 4 ≤ (12 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    have hnat : ((Nat.divisors n).card : ℝ) ^ 4 ≤ 20000 * (n : ℝ) := by
      exact_mod_cast card_divisors_pow_four_le hn
    have hrpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
      norm_num
    calc ((Nat.divisors n).card : ℝ) ^ 4
        ≤ 20000 * (n : ℝ) := hnat
      _ ≤ 20736 * (n : ℝ) := by nlinarith
      _ = 12 ^ 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by rw [hrpow]; norm_num
      _ = (12 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

end Lib.HilbertGalois.Rational
