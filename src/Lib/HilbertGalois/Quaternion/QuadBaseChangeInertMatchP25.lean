module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP24
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma ell_sum_neg1_pow (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j) = if n % 2 = 0 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) % 2 = 0 := by omega
      have h2 : (k + k + 1) % 2 ≠ 0 := by omega
      have hp : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [h1, h2, ↓reduceIte, pow_succ, hp]; ring
    · have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
      have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, zero_add, pow_add, pow_mul]; norm_num

lemma ell_double_sum_eval (q : ℂ) (m s₀ : ℕ) :
    (∑ d ∈ Finset.range (m + s₀ + 1), q ^ d *
      ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-q) ^ j else 0) =
      if m % 2 = 1 then ∑ r ∈ Finset.range (m / 2 + 1), q ^ (2 * r)
      else ∑ r ∈ Finset.range (m / 2 + 1), q ^ (2 * r) +
        ∑ r ∈ Finset.Ico (m + 1) (m + s₀ + 1), q ^ r := by
  induction s₀ with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    induction m with
    | zero => simp
    | succ m ih =>
      have h_split : (∑ d ∈ Finset.range (m + 1 + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1 + 1), if j + d ≤ m + 1 then (-q) ^ j else 0) =
          (∑ d ∈ Finset.range (m + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1), if j + d ≤ m then (-q) ^ j else 0) +
          ∑ d ∈ Finset.range (m + 1 + 1), q ^ d * (-q) ^ (m + 1 - d) := by
        rw [Finset.sum_range_succ (f := fun d ↦ q ^ d *
            ∑ j ∈ Finset.range (m + 1 + 1), if j + d ≤ m + 1 then (-q) ^ j else 0)]
        have hlast : q ^ (m + 1) * ∑ j ∈ Finset.range (m + 1 + 1),
              (if j + (m + 1) ≤ m + 1 then (-q) ^ j else 0) =
            q ^ (m + 1) * (-q) ^ (m + 1 - (m + 1)) := by
          rw [Finset.sum_range_succ', Nat.sub_self, pow_zero]
          have h0 : (∑ x ∈ Finset.range (m + 1),
              if x + 1 + (m + 1) ≤ m + 1 then (-q) ^ (x + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          simp only [h0, zero_add, le_refl, ↓reduceIte, mul_one]
        rw [hlast]
        have h_prev : (∑ d ∈ Finset.range (m + 1), q ^ d *
              ∑ j ∈ Finset.range (m + 1 + 1), if j + d ≤ m + 1 then (-q) ^ j else 0) =
            (∑ d ∈ Finset.range (m + 1), q ^ d *
              ∑ j ∈ Finset.range (m + 1), if j + d ≤ m then (-q) ^ j else 0) +
            ∑ d ∈ Finset.range (m + 1), q ^ d * (-q) ^ (m + 1 - d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Finset.mem_range] at hd
          rw [← mul_add]; congr 1
          have hsub : Finset.range (m + 1 - d + 1) ⊆ Finset.range (m + 1 + 1) :=
            fun x hx ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega)
          rw [← Finset.sum_subset hsub fun j hj1 hj2 ↦ by
            rw [Finset.mem_range] at hj1 hj2; exact ite_eq_right_iff.mpr fun h ↦ by omega]
          rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ by omega]
          have hsub0 : Finset.range (m + 1 - d) ⊆ Finset.range (m + 1) :=
            fun x hx ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega)
          rw [← Finset.sum_subset hsub0 fun j hj1 hj2 ↦ by
            rw [Finset.mem_range] at hj1 hj2; exact ite_eq_right_iff.mpr fun h ↦ by omega]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          split_ifs <;> [rfl; omega; omega; rfl]
        rw [h_prev, add_assoc, ← Finset.sum_range_succ (f := fun d ↦ q ^ d * (-q) ^ (m + 1 - d))]
      have hdiag : (∑ d ∈ Finset.range (m + 1 + 1), q ^ d * (-q) ^ (m + 1 - d)) =
          if (m + 1) % 2 = 0 then q ^ (m + 1) else 0 := by
        have hterm (d : ℕ) (hd : d ∈ Finset.range (m + 1 + 1)) :
            q ^ d * (-q) ^ (m + 1 - d) = q ^ (m + 1) * (-1 : ℂ) ^ (m + 1 - d) := by
          rw [Finset.mem_range] at hd
          rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_right_comm (q ^ d), ← pow_add,
            show d + (m + 1 - d) = m + 1 by omega]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hrev : (∑ d ∈ Finset.range (m + 1 + 1), (-1 : ℂ) ^ (m + 1 - d)) =
            ∑ j ∈ Finset.range (m + 1 + 1), (-1 : ℂ) ^ j :=
          Finset.sum_range_reflect (fun j ↦ (-1 : ℂ) ^ j) (m + 1 + 1)
        rw [hrev, ell_sum_neg1_pow (m + 1)]
        split_ifs <;> simp
      rw [h_split, ih, hdiag]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hm1 : (k + k) % 2 ≠ 1 := by omega
        have hm2 : (k + k + 1) % 2 = 1 := by omega
        have hm3 : (k + k + 1) % 2 ≠ 0 := by omega
        have hd1 : (k + k + 1) / 2 = (k + k) / 2 := by omega
        simp only [hm1, hm2, one_ne_zero, ↓reduceIte, add_zero, hd1]
      · have hm1 : (2 * k + 1) % 2 = 1 := by omega
        have hm2 : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
        have hm3 : (2 * k + 1 + 1) % 2 = 0 := by omega
        have hd1 : (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 := by omega
        have hd2 : 2 * ((2 * k + 1) / 2 + 1) = 2 * k + 2 := by omega
        simp only [hm1, hm3, zero_ne_one, ↓reduceIte, hd1, Finset.sum_range_succ, hd2,
          show 2 * k + 1 + 1 = 2 * k + 2 by omega, add_zero]
  | succ s₀ ih =>
    have h_split : (∑ d ∈ Finset.range (m + (s₀ + 1) + 1), q ^ d *
          ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + (s₀ + 1) then (-q) ^ j else 0) =
        (∑ d ∈ Finset.range (m + s₀ + 1), q ^ d *
          ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-q) ^ j else 0) +
        ∑ j ∈ Finset.range (m + 1), q ^ (m + s₀ + 1 - j) * (-q) ^ j := by
      have hsum_top : (∑ d ∈ Finset.range (m + (s₀ + 1) + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + (s₀ + 1) then (-q) ^ j else 0) =
          (∑ d ∈ Finset.range (m + s₀ + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + (s₀ + 1) then (-q) ^ j else 0) +
          q ^ (m + s₀ + 1) * (-q) ^ 0 := by
        rw [show m + (s₀ + 1) + 1 = (m + s₀ + 1) + 1 by omega, Finset.sum_range_succ]
        congr 2
        rw [Finset.sum_range_succ', add_comm]
        have hzero : (∑ j ∈ Finset.range m,
            if j + 1 + (m + s₀ + 1) ≤ m + (s₀ + 1) then (-q) ^ (j + 1) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        simp [hzero]
      have h_prev : (∑ d ∈ Finset.range (m + s₀ + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + (s₀ + 1) then (-q) ^ j else 0) =
          (∑ d ∈ Finset.range (m + s₀ + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-q) ^ j else 0) +
          ∑ d ∈ Finset.range (m + s₀ + 1),
            if s₀ + 1 ≤ d then q ^ d * (-q) ^ (m + s₀ + 1 - d) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        by_cases hds : s₀ + 1 ≤ d
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hds h, ← mul_add]; congr 1
          have hsub : Finset.range (m + s₀ + 1 - d + 1) ⊆ Finset.range (m + 1) :=
            fun x hx ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega)
          rw [← Finset.sum_subset hsub fun j hj1 hj2 ↦ by
            rw [Finset.mem_range] at hj1 hj2; exact ite_eq_right_iff.mpr fun h ↦ by omega]
          rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ by omega]
          have hsub0 : Finset.range (m + s₀ + 1 - d) ⊆ Finset.range (m + 1) :=
            fun x hx ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega)
          rw [← Finset.sum_subset hsub0 fun j hj1 hj2 ↦ by
            rw [Finset.mem_range] at hj1 hj2; exact ite_eq_right_iff.mpr fun h ↦ by omega]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          split_ifs <;> [rfl; omega; omega; rfl]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hds, add_zero]; congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          split_ifs <;> [rfl; omega; omega; rfl]
      have hdiag_bij : (∑ d ∈ Finset.range (m + s₀ + 1),
              if s₀ + 1 ≤ d then q ^ d * (-q) ^ (m + s₀ + 1 - d) else 0) +
            q ^ (m + s₀ + 1) * (-q) ^ 0 =
          ∑ j ∈ Finset.range (m + 1), q ^ (m + s₀ + 1 - j) * (-q) ^ j := by
        have h1 : (∑ d ∈ Finset.range (m + s₀ + 1),
              if s₀ + 1 ≤ d then q ^ d * (-q) ^ (m + s₀ + 1 - d) else 0) =
            ∑ i ∈ Finset.range m, q ^ (s₀ + 1 + i) * (-q) ^ (m - i) := by
          have hsub : Finset.Ico (s₀ + 1) (m + s₀ + 1) ⊆ Finset.range (m + s₀ + 1) := by
            intro x hx; rw [Finset.mem_Ico] at hx; exact Finset.mem_range.mpr hx.2
          rw [← Finset.sum_subset hsub fun d hd1 hd2 ↦ by
            rw [Finset.mem_range] at hd1; rw [Finset.mem_Ico] at hd2
            exact ite_eq_right_iff.mpr fun hle ↦ (hd2 ⟨hle, hd1⟩).elim]
          have hall : ∀ d ∈ Finset.Ico (s₀ + 1) (m + s₀ + 1),
              (if s₀ + 1 ≤ d then q ^ d * (-q) ^ (m + s₀ + 1 - d) else 0) =
                q ^ d * (-q) ^ (m + s₀ + 1 - d) := fun d hd ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hd).1 h
          rw [Finset.sum_congr rfl hall]
          rw [show Finset.Ico (s₀ + 1) (m + s₀ + 1) = Finset.Ico (0 + (s₀ + 1)) (m + (s₀ + 1)) by
            congr 1; omega]
          rw [← Finset.sum_Ico_add' (f := fun d ↦ q ^ d * (-q) ^ (m + s₀ + 1 - d)) 0 m (s₀ + 1),
            Nat.Ico_zero_eq_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2; all_goals omega
        rw [h1, Finset.sum_range_succ' (f := fun j ↦ q ^ (m + s₀ + 1 - j) * (-q) ^ j), Nat.sub_zero]
        congr 1
        have hrev := Finset.sum_range_reflect (fun i ↦ q ^ (s₀ + 1 + i) * (-q) ^ (m - i)) m
        rw [← hrev]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        congr 2 <;> omega
      rw [hsum_top, h_prev, add_assoc, hdiag_bij]
    have hdiag : (∑ j ∈ Finset.range (m + 1), q ^ (m + s₀ + 1 - j) * (-q) ^ j) =
        if m % 2 = 0 then q ^ (m + s₀ + 1) else 0 := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
          q ^ (m + s₀ + 1 - j) * (-q) ^ j = q ^ (m + s₀ + 1) * (-1 : ℂ) ^ j := by
        rw [Finset.mem_range] at hj
        rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_right_comm (q ^ (m + s₀ + 1 - j)),
          ← pow_add, show m + s₀ + 1 - j + j = m + s₀ + 1 by omega]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ell_sum_neg1_pow m]
      split_ifs <;> simp
    rw [h_split, ih, hdiag]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hm2 : (k + k) % 2 = 0 := by omega
      have hico : (∑ r ∈ Finset.Ico (k + k + 1) (k + k + (s₀ + 1) + 1), q ^ r) =
          (∑ r ∈ Finset.Ico (k + k + 1) (k + k + s₀ + 1), q ^ r) + q ^ (k + k + s₀ + 1) := by
        rw [show k + k + (s₀ + 1) + 1 = (k + k + s₀ + 1) + 1 by omega]
        exact Finset.sum_Ico_succ_top (by omega : k + k + 1 ≤ k + k + s₀ + 1) (fun r ↦ q ^ r)
      simp only [hm2, zero_ne_one, ↓reduceIte, hico]; ring
    · have hm1 : (2 * k + 1) % 2 = 1 := by omega
      simp only [hm1, one_ne_zero, ↓reduceIte, add_zero]

lemma ell_double_sum_shift (q : ℂ) (m s₀ : ℕ) :
    (∑ d ∈ Finset.range (m + s₀ + 1), (if d = 0 then (0 : ℂ) else q ^ (d - 1)) *
      ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-q) ^ j else 0) =
      if m % 2 = 1 then ∑ r ∈ Finset.range (m / 2 + 1), q ^ (2 * r)
      else if s₀ = 0 then ∑ r ∈ Finset.range (m / 2), q ^ (2 * r)
      else ∑ r ∈ Finset.range (m / 2 + 1), q ^ (2 * r) +
        ∑ r ∈ Finset.Ico (m + 1) (m + s₀), q ^ r := by
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  cases s₀ with
  | zero =>
    simp only [Nat.add_zero, ↓reduceIte]
    cases m with
    | zero => simp
    | succ m =>
      have heq : (∑ d ∈ Finset.range (m + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1 + 1), if j + (d + 1) ≤ m + 1 then (-q) ^ j else 0) =
          ∑ d ∈ Finset.range (m + 0 + 1), q ^ d *
            ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + 0 then (-q) ^ j else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        congr 1
        rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [Nat.add_zero]
        congr 1; exact propext (by omega)
      rw [heq, ell_double_sum_eval q m 0]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (k + k + 1) % 2 = 1 := by omega
        have h2 : (k + k) % 2 ≠ 1 := by omega
        have hd : (k + k + 1) / 2 = (k + k) / 2 := by omega
        simp [h1, h2, hd]
      · have h1 : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        have hd : (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 := by omega
        simp [h1, h2, hd]
  | succ s₀ =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have heq : (∑ d ∈ Finset.range (m + (s₀ + 1)), q ^ d *
          ∑ j ∈ Finset.range (m + 1), if j + (d + 1) ≤ m + (s₀ + 1) then (-q) ^ j else 0) =
        ∑ d ∈ Finset.range (m + s₀ + 1), q ^ d *
          ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-q) ^ j else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; exact propext (by omega)
    rw [heq, ell_double_sum_eval q m s₀]
    split_ifs <;> simp [Nat.add_assoc]

lemma mat2_mul_diag {E : Type*} [CommRing E] (A : Matrix (Fin 2) (Fin 2) E) (u v : E) :
    A * Matrix.diagonal ![u, v] = !![A 0 0 * u, A 0 1 * v; A 1 0 * u, A 1 1 * v] := by
  refine Matrix.ext fun i j ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diag_mul_mat2 {E : Type*} [CommRing E] (u v : E) (A : Matrix (Fin 2) (Fin 2) E) :
    Matrix.diagonal ![u, v] * A = !![u * A 0 0, u * A 0 1; v * A 1 0, v * A 1 1] := by
  refine Matrix.ext fun i j ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
