module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Local Hecke recursions for base-change coefficients

For a sequence `B : ℕ → ℂ` with `B 1 = x B 0` and `B (n + 2) + y B n = x B (n + 1)` (the
coefficients `B n = b(q^n m₀)` of a `T_q`-eigenform, `x = a_q`, `y = ψ(q) q^{k-1}`), the local
base-change sums at a split prime (`∑_{j ≤ min(a, a')} y^j B(a + a' - 2j)`) and at an inert prime
(`∑_{j ≤ a} (-y)^j B(2a - 2j)`) satisfy the `T_w`-eigen recursions with eigenvalues `x` and
`x² - 2y` respectively.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Rational

/-- Local base-change sum at a split prime `q = w w'`, with `a = v_w(𝔪)`, `a' = v_{w'}(𝔪)`. -/
def splitLocalSum (B : ℕ → ℂ) (y : ℂ) (a a' : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (min a a' + 1), y ^ j * B (a + a' - 2 * j)

/-- Local base-change sum at an inert prime `q = w`, with `a = v_w(𝔪)`. -/
def inertLocalSum (B : ℕ → ℂ) (y : ℂ) (a : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (a + 1), (-y) ^ j * B (2 * a - 2 * j)

/-- Split-prime `T_w` recursion with eigenvalue `x`. -/
theorem splitLocalSum_rec (B : ℕ → ℂ) (x y : ℂ) (h0 : B 1 = x * B 0)
    (h : ∀ n, B (n + 2) + y * B n = x * B (n + 1)) (a a' : ℕ) :
    splitLocalSum B y (a + 1) a' + (if 1 ≤ a then y * splitLocalSum B y (a - 1) a' else 0) =
      x * splitLocalSum B y a a' := by
  have hterm : ∀ c k, 2 * k ≤ c + a' →
      y ^ k * B (c + 2 + a' - 2 * k) + y * (y ^ k * B (c + a' - 2 * k)) =
        x * (y ^ k * B (c + 1 + a' - 2 * k)) := by
    intro c k hk
    have h1 : c + 2 + a' - 2 * k = (c + a' - 2 * k) + 2 := by omega
    have h2 : c + 1 + a' - 2 * k = (c + a' - 2 * k) + 1 := by omega
    rw [h1, h2]
    linear_combination y ^ k * h (c + a' - 2 * k)
  have h0le : ¬ (1 ≤ 0) := by omega
  cases a with
  | zero =>
    simp only [splitLocalSum, h0le, ↓reduceIte, add_zero, zero_add]
    cases a' with
    | zero =>
      simp [h0]
    | succ b =>
      have hm1 : min 1 (b + 1) = 1 := by omega
      have hm0 : min 0 (b + 1) = 0 := by omega
      rw [hm1, hm0]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, one_mul, pow_one, mul_zero, Nat.sub_zero]
      have hb : 1 + (b + 1) - 2 = b := by omega
      have hb2 : 1 + (b + 1) = b + 2 := by omega
      rw [hb, hb2]
      linear_combination h b
  | succ c =>
    have hle : 1 ≤ c + 1 := by omega
    simp only [splitLocalSum, hle, ↓reduceIte, Nat.add_sub_cancel]
    rcases le_or_gt a' c with hac | hac
    · have hm2 : min (c + 2) a' = a' := by omega
      have hm1 : min (c + 1) a' = a' := by omega
      have hm0 : min c a' = a' := by omega
      rw [hm2, hm1, hm0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact hterm c k (by omega)
    · by_cases ha' : a' = c + 1
      · subst ha'
        have hm2 : min (c + 2) (c + 1) = c + 1 := by omega
        have hm1 : min (c + 1) (c + 1) = c + 1 := by omega
        have hm0 : min c (c + 1) = c := by omega
        rw [hm2, hm1, hm0]
        rw [Finset.sum_range_succ (n := c + 1), Finset.sum_range_succ (n := c + 1)]
        rw [mul_add x, Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ k ∈ Finset.range (c + 1), y ^ k * B (c + 2 + (c + 1) - 2 * k) +
            ∑ k ∈ Finset.range (c + 1), y * (y ^ k * B (c + (c + 1) - 2 * k)) =
            ∑ k ∈ Finset.range (c + 1), x * (y ^ k * B (c + 1 + (c + 1) - 2 * k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact hterm c k (by omega)
        have hextra : y ^ (c + 1) * B (c + 2 + (c + 1) - 2 * (c + 1)) =
            x * (y ^ (c + 1) * B (c + 1 + (c + 1) - 2 * (c + 1))) := by
          have e1 : c + 2 + (c + 1) - 2 * (c + 1) = 1 := by omega
          have e0 : c + 1 + (c + 1) - 2 * (c + 1) = 0 := by omega
          rw [e1, e0, h0]
          ring
        linear_combination hsum + hextra
      · have hm2 : min (c + 2) a' = c + 2 := by omega
        have hm1 : min (c + 1) a' = c + 1 := by omega
        have hm0 : min c a' = c := by omega
        rw [hm2, hm1, hm0]
        rw [Finset.sum_range_succ (n := c + 2), Finset.sum_range_succ (n := c + 1),
          Finset.sum_range_succ (n := c + 1)]
        rw [mul_add x, Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ k ∈ Finset.range (c + 1), y ^ k * B (c + 2 + a' - 2 * k) +
            ∑ k ∈ Finset.range (c + 1), y * (y ^ k * B (c + a' - 2 * k)) =
            ∑ k ∈ Finset.range (c + 1), x * (y ^ k * B (c + 1 + a' - 2 * k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact hterm c k (by omega)
        have hextra : y ^ (c + 1) * B (c + 2 + a' - 2 * (c + 1)) +
            y ^ (c + 2) * B (c + 2 + a' - 2 * (c + 2)) =
            x * (y ^ (c + 1) * B (c + 1 + a' - 2 * (c + 1))) := by
          have e2 : c + 2 + a' - 2 * (c + 1) = (a' - c - 2) + 2 := by omega
          have e0 : c + 2 + a' - 2 * (c + 2) = a' - c - 2 := by omega
          have e1 : c + 1 + a' - 2 * (c + 1) = (a' - c - 2) + 1 := by omega
          rw [e2, e0, e1]
          linear_combination y ^ (c + 1) * h (a' - c - 2)
        linear_combination hsum + hextra

/-- Inert-prime `T_w` recursion with eigenvalue `x² - 2y` (and `ψ(N w) N(w)^{k-1} = y²`). -/
theorem inertLocalSum_rec (B : ℕ → ℂ) (x y : ℂ) (h0 : B 1 = x * B 0)
    (h : ∀ n, B (n + 2) + y * B n = x * B (n + 1)) (a : ℕ) :
    inertLocalSum B y (a + 1) + (if 1 ≤ a then y ^ 2 * inertLocalSum B y (a - 1) else 0) =
      (x ^ 2 - 2 * y) * inertLocalSum B y a := by
  have hbase : B 2 - y * B 0 = (x ^ 2 - 2 * y) * B 0 := by
    linear_combination h 0 + x * h0
  have hstep2 : ∀ n, B (n + 4) + y ^ 2 * B n = (x ^ 2 - 2 * y) * B (n + 2) := by
    intro n
    linear_combination h (n + 2) + x * h (n + 1) + y * h n
  have h0le : ¬ (1 ≤ 0) := by omega
  cases a with
  | zero =>
    simp only [inertLocalSum, h0le, ↓reduceIte, add_zero, zero_add]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_mul, pow_one, mul_zero, Nat.sub_zero, mul_one, Nat.sub_self]
    linear_combination hbase
  | succ c =>
    have hle : 1 ≤ c + 1 := by omega
    simp only [inertLocalSum, hle, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (n := c + 2), Finset.sum_range_succ (n := c + 1),
      Finset.sum_range_succ (n := c + 1)]
    rw [mul_add (x ^ 2 - 2 * y), Finset.mul_sum, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range (c + 1), (-y) ^ j * B (2 * (c + 2) - 2 * j) +
        ∑ j ∈ Finset.range (c + 1), y ^ 2 * ((-y) ^ j * B (2 * c - 2 * j)) =
        ∑ j ∈ Finset.range (c + 1), (x ^ 2 - 2 * y) * ((-y) ^ j * B (2 * (c + 1) - 2 * j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have e4 : 2 * (c + 2) - 2 * j = (2 * c - 2 * j) + 4 := by omega
      have e2 : 2 * (c + 1) - 2 * j = (2 * c - 2 * j) + 2 := by omega
      rw [e4, e2]
      linear_combination (-y) ^ j * hstep2 (2 * c - 2 * j)
    have hextra : (-y) ^ (c + 1) * B (2 * (c + 2) - 2 * (c + 1)) +
        (-y) ^ (c + 2) * B (2 * (c + 2) - 2 * (c + 2)) =
        (x ^ 2 - 2 * y) * ((-y) ^ (c + 1) * B (2 * (c + 1) - 2 * (c + 1))) := by
      have e2 : 2 * (c + 2) - 2 * (c + 1) = 2 := by omega
      have e0 : 2 * (c + 2) - 2 * (c + 2) = 0 := by omega
      have e0' : 2 * (c + 1) - 2 * (c + 1) = 0 := by omega
      rw [e2, e0, e0']
      linear_combination (-y) ^ (c + 1) * hbase
    linear_combination hsum + hextra

end Lib.HilbertGalois.Rational
