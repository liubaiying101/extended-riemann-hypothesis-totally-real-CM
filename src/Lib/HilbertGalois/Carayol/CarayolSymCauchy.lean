module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Carayol `Sym^n` traces, Morita multiplicity-2 Cauchy expansion, and Hodge extraction

1. `carayolCompleteHomog4_cauchy_ramified`: Morita multiplicity-2 Cauchy decomposition
   `hₙ(a, b, a, b) = ∑_{k=0}^{n/2} (n + 1 - 2k) · (a b)^k · h_{n - 2k}(a, b)`.
2. `split_poly_coeff_top`: top-Hodge-weight extraction `(C μ₁ * X - C μ₂) * hₙ(μ₁ X, μ₁ X, μ₂, μ₂)`
   vanishes in degree `k₀ + 1` for `n < k₀` and equals `(k₀ + 1) μ₁^{k₀ + 1}` for `n = k₀`.
3. `trace_symMatrix_eq_completeHomog2` & `trace_indefWeightRep_eq`: relates `Sym^n` and
   `D.indefWeightRep τ₀ w γ` traces to `carayolCompleteHomog2`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Polynomial Finset
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section CompleteHomog

/-- `2`-variable complete homogeneous symmetric polynomial `hₙ(a, b) = ∑_{i=0}^n a^{n-i} b^i`. -/
def carayolCompleteHomog2 {R : Type*} [CommRing R] (a b : R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), a ^ (n - i) * b ^ i

/-- `4`-variable complete homogeneous symmetric polynomial `hₙ(r₀,r₁,r₂,r₃) = ∑ hᵢ(r₀,r₁) h_{n-i}(r₂,r₃)`. -/
def carayolCompleteHomog4 {R : Type*} [CommRing R] (r : Fin 4 → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), carayolCompleteHomog2 (r 0) (r 1) i * carayolCompleteHomog2 (r 2) (r 3) (n - i)

lemma carayolCompleteHomog2_comm {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    carayolCompleteHomog2 a b n = carayolCompleteHomog2 b a n := by
  unfold carayolCompleteHomog2; rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_; have hi' := mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega, mul_comm]

private lemma carayolCompleteHomog2_succ {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    carayolCompleteHomog2 a b (n + 1) = a * carayolCompleteHomog2 a b n + b ^ (n + 1) := by
  unfold carayolCompleteHomog2; rw [sum_range_succ, mul_sum]; simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1; refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi; rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ']; ring

private lemma carayolCompleteHomog4_diag_eq {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    carayolCompleteHomog4 ![a, b, a, b] n =
      ∑ p ∈ range (n + 1), (((p + 1) * (n - p + 1) : ℕ) : R) * (a ^ p * b ^ (n - p)) := by
  let F (m : ℕ) : R := ∑ p ∈ range (m + 1), (((p + 1) * (m - p + 1) : ℕ) : R) * (a ^ p * b ^ (m - p))
  induction n with
  | zero => simp [carayolCompleteHomog4, carayolCompleteHomog2]
  | succ n ih =>
    have hL : carayolCompleteHomog4 ![a, b, a, b] (n + 1) - a * carayolCompleteHomog4 ![a, b, a, b] n =
        ∑ p ∈ range (n + 2), ((n + 2 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p)) := by
      unfold carayolCompleteHomog4; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [sum_range_succ, mul_sum, Nat.sub_self, add_sub_right_comm]
      have hsub : ∑ i ∈ range (n + 1), carayolCompleteHomog2 a b i * carayolCompleteHomog2 a b (n + 1 - i) -
          ∑ i ∈ range (n + 1), a * (carayolCompleteHomog2 a b i * carayolCompleteHomog2 a b (n - i)) =
          ∑ i ∈ range (n + 1), carayolCompleteHomog2 a b i * b ^ (n + 1 - i) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun i hi ↦ ?_
        have hi' := mem_range.mp hi; rw [show n + 1 - i = (n - i) + 1 by omega, carayolCompleteHomog2_succ]; ring
      rw [hsub]
      have hswap : ∑ i ∈ range (n + 1), carayolCompleteHomog2 a b i * b ^ (n + 1 - i) =
          ∑ p ∈ range (n + 1), ((n + 1 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p)) := by
        have h1 : ∀ i ∈ range (n + 1), carayolCompleteHomog2 a b i * b ^ (n + 1 - i) =
            ∑ p ∈ range (n + 1), (if p ≤ i then a ^ p * b ^ (n + 1 - p) else 0) := fun i hi ↦ by
          have hi' := mem_range.mp hi
          rw [carayolCompleteHomog2_comm, carayolCompleteHomog2, sum_mul, ← sum_filter]
          rw [show (range (n + 1)).filter (· ≤ i) = range (i + 1) by ext p; simp only [mem_filter, mem_range]; omega]
          refine sum_congr rfl fun p hp ↦ ?_; have hp' := mem_range.mp hp
          rw [mul_assoc, mul_left_comm (b ^ (i - p)), ← pow_add, show i - p + (n + 1 - i) = n + 1 - p by omega]
        rw [sum_congr rfl h1, Finset.sum_comm]
        refine sum_congr rfl fun p hp ↦ ?_; have hp' := mem_range.mp hp
        rw [← sum_filter, show (range (n + 1)).filter (p ≤ ·) = Ico p (n + 1) by ext i; simp only [mem_filter, mem_range, mem_Ico]; omega,
          sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hhead : carayolCompleteHomog2 a b (n + 1) * carayolCompleteHomog2 a b 0 =
          ∑ p ∈ range (n + 1), a ^ p * b ^ (n + 1 - p) + a ^ (n + 1) := by
        rw [show carayolCompleteHomog2 a b 0 = 1 by unfold carayolCompleteHomog2; simp, mul_one,
          carayolCompleteHomog2_comm, carayolCompleteHomog2, sum_range_succ]
        simp only [Nat.sub_self, pow_zero, one_mul]
        exact congrArg (· + a ^ (n + 1)) (sum_congr rfl fun _ _ ↦ mul_comm _ _)
      have hlhs : ∑ p ∈ range (n + 1), a ^ p * b ^ (n + 1 - p) + a ^ (n + 1) +
          ∑ p ∈ range (n + 1), ((n + 1 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p)) =
          (∑ p ∈ range (n + 1), ((n + 2 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p))) + a ^ (n + 1) := by
        rw [add_right_comm _ (a ^ (n + 1)), ← sum_add_distrib]
        refine congrArg (· + a ^ (n + 1)) (sum_congr rfl fun p hp ↦ ?_)
        have hp' := mem_range.mp hp; rw [show n + 2 - p = (n + 1 - p) + 1 by omega]; push_cast; ring
      rw [add_comm (∑ i ∈ range (n + 1), carayolCompleteHomog2 a b i * b ^ (n + 1 - i)), hhead, hswap, hlhs]
      conv_rhs => rw [sum_range_succ (f := fun p ↦ ((n + 2 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p)))]
      simp only [Nat.sub_self, show n + 2 - (n + 1) = 1 by omega, Nat.cast_one, one_mul, pow_zero, mul_one]
    have hR : F (n + 1) - a * F n = ∑ p ∈ range (n + 2), ((n + 2 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p)) := by
      dsimp only [F]
      rw [sum_range_succ' (fun p ↦ (((p + 1) * (n + 1 - p + 1) : ℕ) : R) * (a ^ p * b ^ (n + 1 - p))),
        sum_range_succ' (fun p ↦ ((n + 2 - p : ℕ) : R) * (a ^ p * b ^ (n + 1 - p))), mul_sum]
      simp only [Nat.zero_add, Nat.sub_zero, pow_zero, one_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [add_sub_right_comm, ← sum_sub_distrib]; congr 1
      · refine sum_congr rfl fun p hp ↦ ?_; have hp' := mem_range.mp hp
        rw [show n + 1 - (p + 1) = n - p by omega, show n + 2 - (p + 1) = n - p + 1 by omega]; push_cast; ring
      · push_cast; ring
    exact sub_left_injective (hL.trans hR.symm |>.trans (by rw [ih]))

/-- **Morita multiplicity-2 Cauchy expansion** at a ramified place `τ ≠ τ₀`:
`hₙ(a, b, a, b) = ∑_{k=0}^{n/2} (n + 1 - 2k) · (ab)^k · h_{n - 2k}(a, b)`. -/
theorem carayolCompleteHomog4_cauchy_ramified {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    carayolCompleteHomog4 ![a, b, a, b] n =
      ∑ k ∈ range (n / 2 + 1), ((n + 1 - 2 * k : ℕ) : R) * (a * b) ^ k * carayolCompleteHomog2 a b (n - 2 * k) := by
  have hstep (m : ℕ) : carayolCompleteHomog4 ![a, b, a, b] (m + 2) - a * b * carayolCompleteHomog4 ![a, b, a, b] m =
      ((m + 3 : ℕ) : R) * carayolCompleteHomog2 a b (m + 2) := by
    rw [carayolCompleteHomog4_diag_eq, carayolCompleteHomog4_diag_eq, mul_sum,
      sum_range_succ' (fun p ↦ (((p + 1) * (m + 2 - p + 1) : ℕ) : R) * (a ^ p * b ^ (m + 2 - p))),
      sum_range_succ (fun p ↦ (((p + 1 + 1) * (m + 2 - (p + 1) + 1) : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 2 - (p + 1))))]
    simp only [Nat.zero_add, Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.sub_self]
    have hmul : ∑ p ∈ range (m + 1), a * b * ((((p + 1) * (m - p + 1) : ℕ) : R) * (a ^ p * b ^ (m - p))) =
        ∑ p ∈ range (m + 1), (((p + 1) * (m - p + 1) : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 1 - p)) :=
      sum_congr rfl fun p hp ↦ by have hp' := mem_range.mp hp; rw [show m + 1 - p = (m - p) + 1 by omega]; ring
    have hd : ∑ p ∈ range (m + 1), (((p + 1 + 1) * (m + 2 - (p + 1) + 1) : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 2 - (p + 1))) -
        ∑ p ∈ range (m + 1), (((p + 1) * (m - p + 1) : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 1 - p)) =
        ∑ p ∈ range (m + 1), ((m + 3 : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 1 - p)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun p hp ↦ ?_
      have hp' := mem_range.mp hp
      have hpm : (p : R) + ((m - p : ℕ) : R) = (m : R) := by rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hp')]
      rw [show m + 2 - (p + 1) = (m - p) + 1 by omega, show m + 1 - p = (m - p) + 1 by omega]
      push_cast; linear_combination a * a ^ p * b * b ^ (m - p) * hpm
    have hL' : (∑ p ∈ range (m + 1), (((p + 1 + 1) * (m + 2 - (p + 1) + 1) : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 2 - (p + 1)))) +
        ((m + 1 + 1 + 1 : ℕ) : R) * a ^ (m + 1 + 1) + ((m + 2 + 1 : ℕ) : R) * b ^ (m + 2) -
        ∑ p ∈ range (m + 1), (((p + 1) * (m - p + 1) : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 1 - p)) =
      (∑ p ∈ range (m + 1), ((m + 3 : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 1 - p))) +
        ((m + 3 : ℕ) : R) * a ^ (m + 2) + ((m + 3 : ℕ) : R) * b ^ (m + 2) := by
      have h1 : ∀ A B C D : R, A + C + D - B = (A - B) + C + D := fun A B C D ↦ by ring
      rw [h1, hd]
    rw [hmul, hL', carayolCompleteHomog2_comm, carayolCompleteHomog2, mul_sum]
    conv_rhs => rw [sum_range_succ, sum_range_succ']
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, one_mul]
    have hs : ∑ p ∈ range (m + 1), ((m + 3 : ℕ) : R) * (a ^ (p + 1) * b ^ (m + 1 - p)) =
        ∑ x ∈ range (m + 1), ((m + 3 : ℕ) : R) * (b ^ (m + 2 - (x + 1)) * a ^ (x + 1)) :=
      sum_congr rfl fun x _ ↦ by rw [show m + 2 - (x + 1) = m + 1 - x by omega, mul_comm (a ^ (x + 1))]
    rw [hs]; ring
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | _ | m
  · simp [carayolCompleteHomog4, carayolCompleteHomog2]
  · simp [carayolCompleteHomog4, carayolCompleteHomog2, sum_range_succ]; ring
  · rw [eq_add_of_sub_eq (hstep m), ih m (by omega)]
    conv_rhs => rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, sum_range_succ']
    simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one, mul_sum]
    rw [add_comm (((m + 3 : ℕ) : R) * carayolCompleteHomog2 a b (m + 2))]; congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show m + 2 + 1 - 2 * (k + 1) = m + 1 - 2 * k by omega,
      show m + 2 - 2 * (k + 1) = m - 2 * k by omega, pow_succ']; ring

lemma carayolCompleteHomog4_split_poly (μ₁ μ₂ : ℂ) (n : ℕ) :
    carayolCompleteHomog4 ![C μ₁ * X, C μ₁ * X, C μ₂, C μ₂] n =
      ∑ i ∈ range (n + 1), C ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) * X ^ i := by
  unfold carayolCompleteHomog4 carayolCompleteHomog2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine sum_congr rfl fun i hi ↦ ?_; have hi' := mem_range.mp hi
  have h1 : ∑ j ∈ range (i + 1), (C μ₁ * X) ^ (i - j) * (C μ₁ * X) ^ j = C (((i + 1 : ℕ) : ℂ) * μ₁ ^ i) * X ^ i := by
    have ht : ∀ j ∈ range (i + 1), (C μ₁ * X) ^ (i - j) * (C μ₁ * X) ^ j = C (μ₁ ^ i) * X ^ i := fun j hj ↦ by
      have hj' := mem_range.mp hj; rw [← pow_add, show i - j + j = i by omega, mul_pow, map_pow]
    rw [sum_congr rfl ht, sum_const, card_range, nsmul_eq_mul, map_mul, map_natCast]; ring
  have h2 : ∑ j ∈ range (n - i + 1), C μ₂ ^ (n - i - j) * C μ₂ ^ j = C (((n - i + 1 : ℕ) : ℂ) * μ₂ ^ (n - i)) := by
    have ht : ∀ j ∈ range (n - i + 1), C μ₂ ^ (n - i - j) * C μ₂ ^ j = C (μ₂ ^ (n - i)) := fun j hj ↦ by
      have hj' := mem_range.mp hj; rw [← pow_add, show n - i - j + j = n - i by omega, map_pow]
    rw [sum_congr rfl ht, sum_const, card_range, nsmul_eq_mul, map_mul, map_natCast]
  rw [h1, h2, mul_assoc, mul_comm (X ^ i), ← mul_assoc, ← map_mul]; congr 1; apply congrArg C; push_cast; ring

lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical exact Finset.induction_on s (by simp) fun a s ha ih ↦ by rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

lemma split_poly_coeff_top (μ₁ μ₂ : ℂ) (k₀ n : ℕ) (hn : n ≤ k₀) :
    ((C μ₁ * X - C μ₂) * carayolCompleteHomog4 ![C μ₁ * X, C μ₁ * X, C μ₂, C μ₂] n).coeff (k₀ + 1) =
      if n = k₀ then ((k₀ + 1 : ℕ) : ℂ) * μ₁ ^ (k₀ + 1) else 0 := by
  rw [carayolCompleteHomog4_split_poly, sub_mul, mul_sum, mul_sum, coeff_sub, poly_sum_coeff, poly_sum_coeff]
  have hs1 : ∑ i ∈ range (n + 1), (C μ₁ * X * (C ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) * X ^ i)).coeff (k₀ + 1) =
      if n = k₀ then ((k₀ + 1 : ℕ) : ℂ) * μ₁ ^ (k₀ + 1) else 0 := by
    have ht (i : ℕ) : (C μ₁ * X * (C ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) * X ^ i)).coeff (k₀ + 1) =
        if k₀ + 1 = i + 1 then μ₁ * ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) else 0 := by
      have hmul : C μ₁ * X * (C ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) * X ^ i) =
          C (μ₁ * ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i))) * X ^ (i + 1) := by
        rw [mul_assoc (C μ₁), mul_left_comm X, ← mul_assoc (C μ₁), ← map_mul, ← pow_succ', mul_assoc]
      rw [hmul, coeff_C_mul_X_pow]
    simp_rw [ht]; by_cases hnk : n = k₀
    · subst hnk; rw [ite_eq_left rfl, sum_eq_single n]
      · simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte]; ring
      · intro i _ hi; exact ite_eq_right (by omega)
      · intro hn'; exact (hn' (mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hnk]; exact sum_eq_zero fun i hi ↦ ite_eq_right (by have := mem_range.mp hi; omega)
  have hs2 : ∑ i ∈ range (n + 1), (C μ₂ * (C ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) * X ^ i)).coeff (k₀ + 1) = 0 :=
    sum_eq_zero fun i hi ↦ by have hi' := mem_range.mp hi; rw [← mul_assoc, ← map_mul, coeff_C_mul_X_pow]; exact ite_eq_right (by omega)
  rw [hs1, hs2, sub_zero]

end CompleteHomog

section SymTrace

private lemma symMatrix_upper_diag (n : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ} (h10 : U 1 0 = 0)
    (i : Fin (n + 1)) : symMatrix n U i i = U 0 0 ^ (n - i.1) * U 1 1 ^ i.1 := by
  have hlin : symLinHom U (MvPolynomial.monomial (symExp n i) (1 : ℂ)) =
      (MvPolynomial.C (U 0 0) * MvPolynomial.X 0) ^ (n - i.1) *
        (MvPolynomial.C (U 0 1) * MvPolynomial.X 0 + MvPolynomial.C (U 1 1) * MvPolynomial.X 1) ^ i.1 := by
    have hmon : MvPolynomial.monomial (symExp n i) (1 : ℂ) = MvPolynomial.X (0 : Fin 2) ^ (n - i.1) * MvPolynomial.X 1 ^ i.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rw [hmon, map_mul, map_pow, map_pow]; simp [symLinHom, h10]
  have hterm (a b k : ℕ) (c d e : ℂ) : (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2)) ^ a *
      ((MvPolynomial.C d * MvPolynomial.X 0) ^ k * (MvPolynomial.C e * MvPolynomial.X 1) ^ b) =
      MvPolynomial.monomial (Finsupp.single 0 (a + k) + Finsupp.single 1 b) (c ^ a * d ^ k * e ^ b) := by
    rw [mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow]
    simp only [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    congr 1; ext j; simp [add_assoc]; ring
  change (symLinHom U (MvPolynomial.monomial (symExp n i) 1)).coeff (symExp n i) = _
  rw [hlin, add_pow, mul_sum, MvPolynomial.coeff_sum, sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, one_mul]
    have h0 : (MvPolynomial.C (U 0 0) * MvPolynomial.X (0 : Fin 2)) ^ (n - i.1) *
        (MvPolynomial.C (U 1 1) * MvPolynomial.X 1) ^ i.1 =
        MvPolynomial.monomial (symExp n i) (U 0 0 ^ (n - i.1) * U 1 1 ^ i.1) := by
      have h' := hterm (n - i.1) i.1 0 (U 0 0) 1 (U 1 1)
      simp only [pow_zero, mul_one, one_mul, add_zero] at h'; exact h'
    rw [h0, MvPolynomial.coeff_monomial]; exact ite_eq_left rfl
  · intro k hk hk0
    have hk' := mem_range.mp hk
    have hsm : (MvPolynomial.C (U 0 0) * MvPolynomial.X 0) ^ (n - i.1) *
        ((MvPolynomial.C (U 0 1) * MvPolynomial.X 0) ^ k * (MvPolynomial.C (U 1 1) * MvPolynomial.X 1) ^ (i.1 - k) *
          (i.1.choose k : MvPolynomial (Fin 2) ℂ)) =
        (i.1.choose k : ℂ) • MvPolynomial.monomial (Finsupp.single 0 (n - i.1 + k) + Finsupp.single 1 (i.1 - k))
          (U 0 0 ^ (n - i.1) * U 0 1 ^ k * U 1 1 ^ (i.1 - k)) := by
      rw [← hterm, MvPolynomial.smul_eq_C_mul]; simp only [map_natCast]; ring
    rw [hsm]; change (((i.1.choose k : ℂ) • MvPolynomial.monomial (Finsupp.single 0 (n - i.1 + k) + Finsupp.single 1 (i.1 - k))
      (U 0 0 ^ (n - i.1) * U 0 1 ^ k * U 1 1 ^ (i.1 - k)) : MvPolynomial (Fin 2) ℂ)).coeff (symExp n i) = 0
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, MvPolynomial.coeff_monomial, ite_eq_right]
    · exact smul_zero _
    · intro heq; have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simp [symExp] at h1; omega
  · intro h0; exact (h0 (mem_range.mpr (Nat.zero_lt_succ _))).elim

/-- For any `M : M₂(ℂ)` with eigenvalue pair `(r₁, r₂)` (`r₁ + r₂ = tr M`, `r₁ r₂ = det M`),
`tr(Sym^n M) = hₙ(r₁, r₂)`. -/
theorem trace_symMatrix_eq_completeHomog2 {M : Matrix (Fin 2) (Fin 2) ℂ} {r₁ r₂ : ℂ}
    (htr : r₁ + r₂ = M.trace) (hdet : r₁ * r₂ = M.det) (n : ℕ) :
    (symMatrix n M).trace = carayolCompleteHomog2 r₁ r₂ n := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hv_mul : M *ᵥ v = a • v := hv.apply_eq_smul
  have hv_ne : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  let w : Fin 2 → ℂ := if v 0 ≠ 0 then ![0, 1] else ![1, 0]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then v i else w i
  have hP_det : P.det ≠ 0 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> [exact hv0; exact h1])
      simp [P, w, hv0, hv1, Matrix.det_fin_two]
    · simp [P, w, hv0, Matrix.det_fin_two]
  have hPd : IsUnit P.det := Ne.isUnit hP_det
  let U : Matrix (Fin 2) (Fin 2) ℂ := P⁻¹ * M * P
  have hP0 : P *ᵥ ![1, 0] = v := by ext i; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hU10 : U 1 0 = 0 := by
    have hinv : P⁻¹ *ᵥ (P *ᵥ ![1, 0]) = ![1, 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPd, Matrix.one_mulVec]
    have hUvec : U *ᵥ ![1, 0] = a • ![1, 0] := by
      calc (P⁻¹ * M * P) *ᵥ ![1, 0] = (P⁻¹ * M) *ᵥ (P *ᵥ ![1, 0]) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = P⁻¹ *ᵥ (M *ᵥ v) := by rw [hP0, Matrix.mulVec_mulVec]
        _ = a • (P⁻¹ *ᵥ (P *ᵥ ![1, 0])) := by rw [hv_mul, hP0, Matrix.mulVec_smul]
        _ = a • ![1, 0] := congrArg (a • ·) hinv
    have h1 := congrFun hUvec 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hU_tr : U.trace = M.trace := by rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv P hPd, one_mul]
  have hU_det : U.det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      mul_comm _ M.det, mul_assoc, inv_mul_cancel₀ hP_det, mul_one]
  have hdiag_tr : U 0 0 + U 1 1 = r₁ + r₂ := by rw [htr, ← hU_tr, Matrix.trace, Fin.sum_univ_two]; rfl
  have hdiag_det : U 0 0 * U 1 1 = r₁ * r₂ := by rw [hdet, ← hU_det, Matrix.det_fin_two, hU10]; ring
  have hfact : (U 0 0 - r₁) * (U 0 0 - r₂) = 0 := by linear_combination U 0 0 * hdiag_tr - hdiag_det
  have hroots : (U 0 0 = r₁ ∧ U 1 1 = r₂) ∨ (U 0 0 = r₂ ∧ U 1 1 = r₁) := by
    rcases mul_eq_zero.mp hfact with h | h
    · left; refine ⟨sub_eq_zero.mp h, ?_⟩; linear_combination hdiag_tr - h
    · right; refine ⟨sub_eq_zero.mp h, ?_⟩; linear_combination hdiag_tr - h
  have hM_eq : M = P * U * P⁻¹ := by
    simp only [U, mul_assoc, Matrix.mul_nonsing_inv P hPd, mul_one]; rw [← mul_assoc, Matrix.mul_nonsing_inv P hPd, one_mul]
  have htr_sym : (symMatrix n M).trace = (symMatrix n U).trace := by
    rw [hM_eq, symMatrix_mul, symMatrix_mul, Matrix.trace_mul_comm, ← mul_assoc, ← symMatrix_mul,
      Matrix.nonsing_inv_mul P hPd, symMatrix_one, one_mul]
  have hU_sym_tr : (symMatrix n U).trace = carayolCompleteHomog2 (U 0 0) (U 1 1) n := by
    change ∑ i : Fin (n + 1), symMatrix n U i i = _
    simp_rw [symMatrix_upper_diag n hU10]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ U 0 0 ^ (n - k) * U 1 1 ^ k) (n + 1)]; rfl
  rw [htr_sym, hU_sym_tr]
  rcases hroots with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, carayolCompleteHomog2_comm]]

/-- Weight obtained by Cauchy lowering by `2 b τ` and twisting determinant by `b τ` at `τ ≠ τ₀`. -/
def carayolCauchyWeight {F : Type} [Field F] (w : QuatWeight F) (τ₀ : InfinitePlace F)
    (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) : QuatWeight F where
  k τ := open scoped Classical in if h : τ = τ₀ then w.k τ₀ else w.k τ - 2 * b ⟨τ, h⟩
  detPow τ := open scoped Classical in if h : τ = τ₀ then w.detPow τ₀ else w.detPow τ + (b ⟨τ, h⟩ : ℤ)

/-- Trace of `D.indefWeightRep τ₀ w γ` equals `(∏ τ ≠ τ₀, det(γ_τ)^{detPow τ}) * ∏ τ ≠ τ₀, h_{k_τ - 2}(r₁ τ, r₂ τ)`. -/
theorem trace_indefWeightRep_eq {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F) (γ : D.Carrierˣ)
    {r₁ r₂ : {τ : InfinitePlace F // τ ≠ τ₀} → ℂ}
    (htr : ∀ τ, r₁ τ + r₂ τ = (D.toGL2Complex τ.1 γ).val.trace)
    (hdet : ∀ τ, r₁ τ * r₂ τ = (D.toGL2Complex τ.1 γ).val.det) :
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ) =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ).det.val ^ w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, carayolCompleteHomog2 (r₁ τ) (r₂ τ) (w.k τ.1 - 2) := by
  open scoped Classical in
  let mat : Matrix (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1))
      (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) ℂ := fun idx idx' ↦
    (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 γ).det.val ^ w.detPow τ.1) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)
  have hrep : D.indefWeightRep τ₀ w γ = Matrix.toLin' mat := (Matrix.toLin'_apply' mat).symm
  rw [hrep, Matrix.trace_toLin'_eq]; change (∑ idx, mat idx idx) = _
  simp only [mat, ← mul_sum]; congr 1
  have hps : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ∑ i : Fin (w.k τ.1 - 2 + 1),
      symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i i) =
      ∑ idx : (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)),
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx τ) :=
    Fintype.prod_sum (fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) i ↦
      symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i i)
  rw [← hps]
  refine Fintype.prod_congr _ _ fun τ ↦ ?_
  change (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val).trace = _
  rw [trace_symMatrix_eq_completeHomog2 (htr τ) (hdet τ)]

end SymTrace

end Lib.HilbertGalois.Carayol
