module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Core of the Zero-Duality Koszul Key Formula

Proves:
1. `alt_binom_pow_eq_zero_general` and `koszul_key_formula_algebraic_core`: exact alternating
   binomial cancellation for `m = d` (`E₂ = 0`) and `m = d - 1` (`E₁ = (-1)^(g+1) · 2 P`).
2. `exists_pos_nsmul_eq_zero_of_iterFwdDelta_eq_zero`: any sequence `h : ℕ → V` in an `AddCommGroup`
   killed by the `d`-th forward difference operator on `r ≥ 1` and vanishing at `d` distinct
   positive integer nodes `x 0, ..., x (d - 1)` is uniformly killed by a positive integer `M > 0`
   on all `r ≥ 1` (via Newton forward differences + integer Vandermonde adjugate).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Exact Koszul Binomial Cancellation -/

lemma alt_binom_pow_eq_zero_general {d : ℕ} :
    ∀ {k : ℕ}, k < d → ∀ a b : ℤ,
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * (a * (j : ℤ) + b) ^ k = 0 := by
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk a b
    have hsplit (f : ℕ → ℤ) :
        ∑ j ∈ Finset.range (d + 2), (-1 : ℤ) ^ j * ((d + 1).choose j : ℤ) * f j =
        ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * (f j - f (j + 1)) := by
      have h1 : ∑ j ∈ Finset.range (d + 2), (-1 : ℤ) ^ j * ((d + 1).choose j : ℤ) * f j =
          f 0 + ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℤ) * f (j + 1) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      rw [h1]
      have h2 : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℤ) * f (j + 1) =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * (d.choose j : ℤ) * f (j + 1) +
          ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * (d.choose (j + 1) : ℤ) * f (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [h2]
      have h3 : f 0 + ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * (d.choose (j + 1) : ℤ) * f (j + 1) =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * f j := by
        have hlast : (-1 : ℤ) ^ (d + 1) * (d.choose (d + 1) : ℤ) * f (d + 1) = 0 := by simp
        rw [Finset.sum_range_succ, hlast, add_zero]
        rw [Finset.sum_range_succ']; simp [add_comm]
      have h4 : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * (f j - f (j + 1)) =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * f j +
          ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (j + 1) * (d.choose j : ℤ) * f (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; ring
      linarith
    rw [hsplit]
    cases k with
    | zero => simp
    | succ k' =>
      have hdiff (j : ℕ) :
          (a * (j : ℤ) + b) ^ (k' + 1) - (a * ((j + 1 : ℕ) : ℤ) + b) ^ (k' + 1) =
          ∑ i ∈ Finset.range (k' + 1), (-(((k' + 1).choose i : ℤ) * a ^ (k' + 1 - i))) *
            (a * (j : ℤ) + b) ^ i := by
        have hbin : (a * ((j + 1 : ℕ) : ℤ) + b) ^ (k' + 1) =
            ∑ i ∈ Finset.range (k' + 2), ((a * (j : ℤ) + b) ^ i * a ^ (k' + 1 - i) * ((k' + 1).choose i : ℤ)) := by
          have : a * ((j + 1 : ℕ) : ℤ) + b = (a * (j : ℤ) + b) + a := by push_cast; ring
          rw [this, add_pow]
        rw [hbin, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      simp_rw [hdiff, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < d := by have := Finset.mem_range.mp hi; omega
      have hfac : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) *
            (-(((k' + 1).choose i : ℤ) * a ^ (k' + 1 - i)) * (a * (j : ℤ) + b) ^ i) =
          (-(((k' + 1).choose i : ℤ) * a ^ (k' + 1 - i))) *
            ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * (a * (j : ℤ) + b) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hfac, ih hi' a b, mul_zero]

/-- Exact Koszul `m = d` and `m = d - 1` identities in any `AddCommGroup V`:
for `g ≥ 1`, `d > g + 1`, and `Q(r) = (r^g - r^(g+1)) • P`:
1. `E₂ = ∑_{j=0}^{d-1} (-1)^j C(d, j) Q(d - j) = 0`,
2. `E₁ = ∑_{r=1}^{d-1} (-1)^(r-1) C(d, r+1) Q(r) = (-1)^(g+1) * 2 • P`. -/
theorem koszul_key_formula_algebraic_core
    {V : Type*} [AddCommGroup V]
    {g d : ℕ} (hg : 1 ≤ g) (hd : g + 1 < d) (P : V) :
    let Q : ℤ → V := fun r ↦ (r ^ g - r ^ (g + 1)) • P
    (∑ j ∈ Finset.range d, ((-1 : ℤ) ^ j * (d.choose j : ℤ)) • Q (d - j) = 0) ∧
    (∑ r ∈ Finset.Ico 1 d, ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ)) • Q r =
      ((-1 : ℤ) ^ (g + 1) * 2) • P) := by
  have h_diff : ∀ k < d,
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((j : ℤ) - 1) ^ k = 0 :=
    fun k hk ↦ by simpa [sub_eq_add_neg] using alt_binom_pow_eq_zero_general hk 1 (-1)
  have h_diff_rev : ∀ k < d,
      ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((d : ℤ) - j) ^ k = 0 :=
    fun k hk ↦ by
      simpa [sub_eq_add_neg, add_comm] using alt_binom_pow_eq_zero_general hk (-1) (d : ℤ)
  intro Q
  constructor
  · have hsum_Q : ∑ j ∈ Finset.range (d + 1), ((-1 : ℤ) ^ j * (d.choose j : ℤ)) • Q (d - j) = 0 := by
      have hrewrite :
          ∑ j ∈ Finset.range (d + 1), ((-1 : ℤ) ^ j * (d.choose j : ℤ)) • Q (d - j) =
          (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((d : ℤ) - j) ^ g -
           ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((d : ℤ) - j) ^ (g + 1)) • P := by
        rw [← Finset.sum_sub_distrib, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Q, smul_smul]; congr 1; ring
      rw [hrewrite, h_diff_rev g (by omega), h_diff_rev (g + 1) hd, sub_self, zero_smul]
    rw [Finset.sum_range_succ] at hsum_Q
    have hlast : Q 0 = 0 := by
      simp only [Q, zero_pow (by omega : g ≠ 0), zero_pow (Nat.succ_ne_zero g), sub_self, zero_smul]
    simpa [hlast, zsmul_zero] using hsum_Q
  · have h_shift : ∀ k : ℕ, 1 ≤ k → k < d →
        ∑ r ∈ Finset.Ico 1 d, (-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ) * (r : ℤ) ^ k =
        -((-1 : ℤ) ^ k) := by
      intro k hk1 hkd
      have h0 := h_diff k hkd
      have hsplit : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((j : ℤ) - 1) ^ k =
          (-1 : ℤ) ^ k +
          ∑ r ∈ Finset.Ico 1 d, (-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ) * (r : ℤ) ^ k := by
        rw [show Finset.range (d + 1) = insert 0 (insert 1 (Finset.Ico 2 (d + 1))) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h1term : (-1 : ℤ) ^ 1 * (d.choose 1 : ℤ) * (((1 : ℕ) : ℤ) - 1) ^ k = 0 := by
          simp [zero_pow (by omega : k ≠ 0)]
        have h0term : (-1 : ℤ) ^ 0 * (d.choose 0 : ℤ) * (((0 : ℕ) : ℤ) - 1) ^ k = (-1 : ℤ) ^ k := by
          simp
        rw [h0term, h1term, zero_add]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
          (fun r hr ↦ ⟨r + 1, by simp only [Finset.mem_Ico] at hr ⊢; omega, by omega⟩)
          (fun j hj ↦ ?_)
        simp only [Finset.mem_Ico] at hj
        have hj1 : j - 1 + 1 = j := by omega
        have hj2 : (j - 1 : ℕ) = (j : ℤ) - 1 := by omega
        have hsign : (-1 : ℤ) ^ j = (-1 : ℤ) ^ (j - 1 - 1) := by
          rw [show j = (j - 1 - 1) + 2 by omega, pow_add]; norm_num
        rw [hj1, hj2, hsign]
      linarith
    have hrewrite :
        ∑ r ∈ Finset.Ico 1 d, ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ)) • Q r =
        (∑ r ∈ Finset.Ico 1 d, (-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ) * (r : ℤ) ^ g -
         ∑ r ∈ Finset.Ico 1 d, (-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ) * (r : ℤ) ^ (g + 1)) • P := by
      rw [← Finset.sum_sub_distrib, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Q, smul_smul]; congr 1; ring
    rw [hrewrite, h_shift g hg (by omega), h_shift (g + 1) (by omega) hd]
    congr 1
    rw [pow_succ]; ring

/-! ### 2. Forward Differences and Integer Vandermonde Uniqueness -/

/-- Forward difference operator `(Δ f)(n) = f(n + 1) - f(n)`. -/
def fwdDelta {V : Type*} [AddCommGroup V] (f : ℕ → V) (n : ℕ) : V :=
  f (n + 1) - f n

/-- Iterated forward difference `Δ^k f`. -/
def iterFwdDelta {V : Type*} [AddCommGroup V] : ℕ → (ℕ → V) → ℕ → V
  | 0, f, n => f n
  | k + 1, f, n => iterFwdDelta k (fwdDelta f) n

lemma iterFwdDelta_succ_left {V : Type*} [AddCommGroup V] (k : ℕ) (f : ℕ → V) (n : ℕ) :
    iterFwdDelta (k + 1) f n = iterFwdDelta k f (n + 1) - iterFwdDelta k f n := by
  induction k generalizing f n with
  | zero => rfl
  | succ k ih => exact ih (fwdDelta f) n

/-- Closed binomial formula for the `k`-th forward difference:
`(Δ^k f)(n) = ∑_{j=0}^k (-1)^(k - j) C(k, j) f(n + j)`. -/
theorem iterFwdDelta_eq_sum {V : Type*} [AddCommGroup V] (k : ℕ) (f : ℕ → V) (n : ℕ) :
    iterFwdDelta k f n =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (n + j) := by
  induction k generalizing n with
  | zero => simp [iterFwdDelta]
  | succ k ih =>
    rw [iterFwdDelta_succ_left, ih (n + 1), ih n]
    have hshift : ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (n + 1 + j) =
        ∑ j ∈ Finset.Ico 1 (k + 2), ((-1 : ℤ) ^ (k + 1 - j) * (k.choose (j - 1) : ℤ)) • f (n + j) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega, by
          simp only [Finset.mem_Ico] at hj; omega⟩)
        (fun j hj ↦ ?_)
      simp only [Finset.mem_range] at hj
      have h1 : n + 1 + j = n + (j + 1) := by omega
      have h2 : k + 1 - (j + 1) = k - j := by omega
      have h3 : j + 1 - 1 = j := by omega
      rw [h1, h2, h3]
    rw [hshift]
    have hsub :
        ∑ j ∈ Finset.Ico 1 (k + 2), ((-1 : ℤ) ^ (k + 1 - j) * (k.choose (j - 1) : ℤ)) • f (n + j) -
        ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (n + j) =
        ∑ j ∈ Finset.range (k + 2), ((-1 : ℤ) ^ (k + 1 - j) * ((k + 1).choose j : ℤ)) • f (n + j) := by
      rw [show Finset.range (k + 2) = insert 0 (Finset.Ico 1 (k + 2)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [show Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [show Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hmid :
          ∑ j ∈ Finset.Ico 1 (k + 1), ((-1 : ℤ) ^ (k + 1 - j) * (k.choose (j - 1) : ℤ)) • f (n + j) -
          ∑ j ∈ Finset.Ico 1 (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • f (n + j) =
          ∑ j ∈ Finset.Ico 1 (k + 1), ((-1 : ℤ) ^ (k + 1 - j) * ((k + 1).choose j : ℤ)) • f (n + j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        rw [← sub_smul]
        congr 1
        have hch : (k + 1).choose j = k.choose (j - 1) + k.choose j := by
          cases j with
          | zero => omega
          | succ j' => simpa using Nat.choose_succ_succ k j'
        have hp : (-1 : ℤ) ^ (k + 1 - j) = -((-1 : ℤ) ^ (k - j)) := by
          rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
        rw [hch, hp]; push_cast; ring
      have h0 : -(((-1 : ℤ) ^ (k - 0) * (k.choose 0 : ℤ)) • f (n + 0)) =
          ((-1 : ℤ) ^ (k + 1 - 0) * ((k + 1).choose 0 : ℤ)) • f (n + 0) := by
        rw [← neg_smul]; congr 1; simp [pow_succ]
      have htop : ((-1 : ℤ) ^ (k + 1 - (k + 1)) * (k.choose (k + 1 - 1) : ℤ)) • f (n + (k + 1)) =
          ((-1 : ℤ) ^ (k + 1 - (k + 1)) * ((k + 1).choose (k + 1) : ℤ)) • f (n + (k + 1)) := by
        simp
      rw [← hmid, ← h0, ← htop]; abel
    exact hsub

/-- Newton forward-difference expansion: if `Δ^d f` vanishes on all `n ≥ 1`, then
`f (1 + m) = ∑_{j=0}^{d-1} C(m, j) • (Δ^j f)(1)` for all `m : ℕ`. -/
theorem newton_expansion_of_iterFwdDelta_eq_zero {V : Type*} [AddCommGroup V]
    {d : ℕ} {f : ℕ → V} (hΔ : ∀ n ≥ 1, iterFwdDelta d f n = 0) :
    ∀ m : ℕ, f (1 + m) = ∑ j ∈ Finset.range d, (m.choose j : ℤ) • iterFwdDelta j f 1 := by
  induction d generalizing f with
  | zero =>
    intro m
    have h0 := hΔ (1 + m) (by omega)
    simpa [iterFwdDelta] using h0
  | succ d ih =>
    have ih' := ih (f := fwdDelta f) (fun n hn ↦ hΔ n hn)
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_succ']
      simp [iterFwdDelta]
    | succ m ihm =>
      have hstep : f (1 + (m + 1)) = f (1 + m) + fwdDelta f (1 + m) := by
        simp [fwdDelta, add_assoc]
      rw [hstep, ihm, ih' m]
      rw [Finset.sum_range_succ' (fun j ↦ ((m + 1).choose j : ℤ) • iterFwdDelta j f 1)]
      rw [Finset.sum_range_succ' (fun j ↦ (m.choose j : ℤ) • iterFwdDelta j f 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_zsmul, iterFwdDelta]
      have hadd :
          (∑ k ∈ Finset.range d, (m.choose (k + 1) : ℤ) • iterFwdDelta k (fwdDelta f) 1) +
          (∑ k ∈ Finset.range d, (m.choose k : ℤ) • iterFwdDelta k (fwdDelta f) 1) =
          ∑ k ∈ Finset.range d, ((m + 1).choose (k + 1) : ℤ) • iterFwdDelta k (fwdDelta f) 1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
      rw [← hadd]; abel

private lemma prod_sub_eq_descFactorial (m j : ℕ) :
    ∏ i ∈ Finset.range j, (((m + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) =
      ((m.descFactorial j : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ihj =>
    rw [Finset.prod_range_succ, ihj, Nat.descFactorial_succ]
    by_cases hmj : m < j
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmj]; simp
    · have : ((m - j : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) := by omega
      push_cast; rw [this]; push_cast; ring

/-- For each `j < d`, `(d - 1)! * C(m, j)` is a `ℤ`-linear combination of `1, (m+1), ..., (m+1)^(d-1)`. -/
private lemma factorial_mul_choose_poly {d j : ℕ} (hj : j < d) :
    ∃ c : Fin d → ℤ, ∀ m : ℕ,
      (((d - 1).factorial : ℤ) * (m.choose j : ℤ)) =
        ∑ k : Fin d, c k * ((m + 1 : ℕ) : ℤ) ^ (k : ℕ) := by
  have hdiv : j.factorial ∣ (d - 1).factorial := Nat.factorial_dvd_factorial (by omega)
  obtain ⟨q, hq⟩ := hdiv
  let P : Polynomial ℤ :=
    Polynomial.C (q : ℤ) * ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C ((i + 1 : ℕ) : ℤ))
  have hdeg : P.natDegree < d := by
    let flin : ℕ → Polynomial ℤ := fun i ↦ Polynomial.X - Polynomial.C ((i + 1 : ℕ) : ℤ)
    have h1 : (∏ i ∈ Finset.range j, flin i).natDegree ≤ j := by
      calc (∏ i ∈ Finset.range j, flin i).natDegree
          ≤ ∑ i ∈ Finset.range j, (flin i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ Finset.range j, (1 : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_X_sub_C ((i + 1 : ℕ) : ℤ)).le
        _ = j := by simp
    have h2 : P.natDegree ≤ (∏ i ∈ Finset.range j, flin i).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    omega
  refine ⟨fun k ↦ P.coeff k, fun m ↦ ?_⟩
  have heval : P.eval ((m + 1 : ℕ) : ℤ) = ((d - 1).factorial : ℤ) * (m.choose j : ℤ) := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [prod_sub_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, hq]
    push_cast; ring
  rw [← heval, Polynomial.eval_eq_sum_range' hdeg]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * ((m + 1 : ℕ) : ℤ) ^ k) d]

/-- **Integer Vandermonde uniqueness**: if `h : ℕ → V` (`V` an `AddCommGroup`) is killed by `Δ^d`
on `n ≥ 1` and vanishes at `d` distinct positive integers `x 0, ..., x (d - 1)`, then there exists
`M > 0` such that `M • h r = 0` for EVERY `r ≥ 1`! -/
theorem exists_pos_nsmul_eq_zero_of_iterFwdDelta_eq_zero {V : Type*} [AddCommGroup V]
    {d : ℕ} (_hd : 1 ≤ d) {h : ℕ → V} (hΔ : ∀ n ≥ 1, iterFwdDelta d h n = 0)
    (x : Fin d → ℕ) (hx_pos : ∀ i, 1 ≤ x i) (hx_inj : Function.Injective x)
    (hvan : ∀ i : Fin d, h (x i) = 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ r ≥ 1, M • h r = 0 := by
  have hpoly : ∃ v : Fin d → V, ∀ r ≥ 1,
      ((d - 1).factorial : ℤ) • h r = ∑ k : Fin d, ((r : ℤ) ^ (k : ℕ)) • v k := by
    choose c hc using fun j : Fin d ↦ factorial_mul_choose_poly j.isLt
    refine ⟨fun k ↦ ∑ j : Fin d, c j k • iterFwdDelta j h 1, fun r hr ↦ ?_⟩
    have hnewt := newton_expansion_of_iterFwdDelta_eq_zero hΔ (r - 1)
    rw [show 1 + (r - 1) = r by omega] at hnewt
    rw [hnewt, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]
    have hrew : ∑ j : Fin d, ((d - 1).factorial : ℤ) • ((r - 1).choose j : ℤ) • iterFwdDelta j h 1 =
        ∑ j : Fin d, ∑ k : Fin d, (c j k * (r : ℤ) ^ (k : ℕ)) • iterFwdDelta j h 1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, hc j (r - 1), show r - 1 + 1 = r by omega, Finset.sum_smul]
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm]
  obtain ⟨v, hv⟩ := hpoly
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.vandermonde (fun i ↦ (x i : ℤ))
  have hdet_ne : A.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (by exact_mod_cast hx_inj.ne (ne_of_gt hj))
  have hv_kill : ∀ k : Fin d, A.det • v k = 0 := by
    intro k
    have hsum0 : ∑ i : Fin d, A.adjugate k i • (∑ l : Fin d, A i l • v l) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := hv (x i) (hx_pos i)
      rw [hvan i, smul_zero] at hi
      change A.adjugate k i • (∑ l : Fin d, ((x i : ℤ) ^ (l : ℕ)) • v l) = 0
      rw [← hi, smul_zero]
    have hswap : ∑ i : Fin d, A.adjugate k i • (∑ l : Fin d, A i l • v l) =
        ∑ l : Fin d, (A.adjugate * A) k l • v l := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
    rw [hswap, Matrix.adjugate_mul] at hsum0
    simpa [Matrix.smul_apply, Matrix.one_apply] using hsum0
  refine ⟨A.det.natAbs * (d - 1).factorial,
    Nat.mul_pos (Int.natAbs_pos.mpr hdet_ne) (Nat.factorial_pos _), fun r hr ↦ ?_⟩
  have h1 : (A.det * ((d - 1).factorial : ℤ)) • h r = 0 := by
    rw [mul_smul, hv r hr, Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_comm, hv_kill k, smul_zero]
  rcases Int.natAbs_eq A.det with hpos | hneg
  · rw [← natCast_zsmul, Nat.cast_mul, ← hpos]; exact h1
  · rw [← natCast_zsmul, Nat.cast_mul, show (A.det.natAbs : ℤ) = -A.det by omega,
      neg_mul, neg_smul, h1, neg_zero]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
