module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertGalois.Quaternion.QuatCuspidalTypeP02
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma projNeat_quadAlg_contra (v₀ : New.FinPlace F)
    {p : ℕ} (hp_mem : (p : 𝓞 F) ∈ v₀.asIdeal) (hp_prime : Nat.Prime p)
    {d : New.LocField v₀}
    (hd_lt_p : Valued.v d < Valued.v (p : New.LocField v₀))
    (hd_lt_2 : Valued.v d < Valued.v (2 : New.LocField v₀))
    (hd_lt_1 : Valued.v d < 1)
    {N : ℕ} (hN : 0 < N)
    (hpow_eq : (1 + (QuadraticAlgebra.omega : QuadraticAlgebra (New.LocField v₀) d 0)) ^ N =
      (1 - (QuadraticAlgebra.omega : QuadraticAlgebra (New.LocField v₀) d 0)) ^ N) :
    False := by
  let K := New.LocField v₀
  let ω₀ : QuadraticAlgebra K d 0 := QuadraticAlgebra.omega
  have h1d_ne : 1 - d ≠ 0 := sub_ne_zero.mpr (by
    intro h1
    rw [← h1, map_one] at hd_lt_1
    exact lt_irrefl 1 hd_lt_1)
  have hω2 : ω₀ * ω₀ = algebraMap K (QuadraticAlgebra K d 0) d := by
    dsimp only [ω₀]
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  let inv_minus : QuadraticAlgebra K d 0 := algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 + ω₀)
  have hinv_minus : (1 - ω₀) * inv_minus = 1 := by
    calc (1 - ω₀) * (algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 + ω₀))
        = algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 - ω₀ * ω₀) := by ring
      _ = algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ *
            algebraMap K (QuadraticAlgebra K d 0) (1 - d) := by
          rw [hω2, map_sub, map_one]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h1d_ne, map_one]
  let u_minus : (QuadraticAlgebra K d 0)ˣ :=
    ⟨1 - ω₀, inv_minus, hinv_minus, by rw [mul_comm, hinv_minus]⟩
  let u_plus : (QuadraticAlgebra K d 0)ˣ :=
    ⟨1 + ω₀, algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 - ω₀), by
      calc (1 + ω₀) * (algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 - ω₀))
          = algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 - ω₀ * ω₀) := by ring
        _ = algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ *
              algebraMap K (QuadraticAlgebra K d 0) (1 - d) := by
            rw [hω2, map_sub, map_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h1d_ne, map_one],
      by
      calc algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 - ω₀) * (1 + ω₀)
          = algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ * (1 - ω₀ * ω₀) := by ring
        _ = algebraMap K (QuadraticAlgebra K d 0) (1 - d)⁻¹ *
              algebraMap K (QuadraticAlgebra K d 0) (1 - d) := by
            rw [hω2, map_sub, map_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h1d_ne, map_one]⟩
  let ζ : (QuadraticAlgebra K d 0)ˣ := u_plus * u_minus⁻¹
  have hζ_pow : ζ ^ N = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, Units.val_one]
    have hu_inv : ((u_minus⁻¹ : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) * (1 - ω₀) = 1 := by
      change ((u_minus⁻¹ : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) *
        (u_minus : QuadraticAlgebra K d 0) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv : ((u_minus⁻¹ : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) ^ N *
        (1 - ω₀) ^ N = 1 := by
      rw [← mul_pow, hu_inv, one_pow]
    calc (u_plus : QuadraticAlgebra K d 0) ^ N *
          ((u_minus⁻¹ : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) ^ N
        = (1 - ω₀) ^ N *
          ((u_minus⁻¹ : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) ^ N := by
            dsimp only [u_plus]; rw [hpow_eq]
      _ = 1 := by rw [mul_comm]; exact hinv
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have h1L : (1 + ω₀ : QuadraticAlgebra K d 0) = 1 - ω₀ := by
      calc (1 + ω₀ : QuadraticAlgebra K d 0)
          = (u_plus : QuadraticAlgebra K d 0) * ((u_minus⁻¹ : (QuadraticAlgebra K d 0)ˣ) :
              QuadraticAlgebra K d 0) * (u_minus : QuadraticAlgebra K d 0) := by
            rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (ζ : QuadraticAlgebra K d 0) * (1 - ω₀) := rfl
        _ = 1 - ω₀ := by rw [h1, Units.val_one, one_mul]
    have him := congrArg QuadraticAlgebra.im h1L
    simp [ω₀] at him
    exact two_ne_zero (by linear_combination him : (2 : K) = 0)
  have hfin_ord : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hζ_pow⟩
  have hord_gt : 1 < orderOf ζ := by
    have hpos : 0 < orderOf ζ := hfin_ord.orderOf_pos
    have hne1 : orderOf ζ ≠ 1 := fun h1 ↦ hζ_ne (by simpa [h1] using pow_orderOf_eq_one ζ)
    omega
  let r : ℕ := (orderOf ζ).minFac
  have hr_prime : Nat.Prime r := Nat.minFac_prime hord_gt.ne'
  have hr_dvd : r ∣ orderOf ζ := Nat.minFac_dvd _
  let m_ord : ℕ := orderOf ζ / r
  have hm_ord_pos : 0 < m_ord := Nat.div_pos (Nat.le_of_dvd hfin_ord.orderOf_pos hr_dvd) hr_prime.pos
  have hm_ord_lt : m_ord < orderOf ζ := Nat.div_lt_self hfin_ord.orderOf_pos hr_prime.one_lt
  let ζ' : (QuadraticAlgebra K d 0)ˣ := ζ ^ m_ord
  have hζ'_pow : ζ' ^ r = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hr_dvd, pow_orderOf_eq_one]
  have hζ'_ne : ζ' ≠ 1 := pow_ne_one_of_lt_orderOf hm_ord_pos.ne' hm_ord_lt
  have hζ_val : (ζ : QuadraticAlgebra K d 0) = inv_minus * (1 + ω₀) := mul_comm (1 + ω₀) inv_minus
  have hζ_small : Valued.v ((ζ : QuadraticAlgebra K d 0).re - 1) ≤ Valued.v d ∧
      Valued.v (ζ : QuadraticAlgebra K d 0).im ≤ 1 := by
    have hre_ζ : (ζ : QuadraticAlgebra K d 0).re = (1 + d) / (1 - d) := by
      rw [hζ_val]
      simp only [inv_minus, ω₀, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, div_eq_inv_mul]
      ring
    have him_ζ : (ζ : QuadraticAlgebra K d 0).im = 2 / (1 - d) := by
      rw [hζ_val]
      simp only [inv_minus, ω₀, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, div_eq_inv_mul]
      ring
    have hv1d : Valued.v (1 - d) = 1 :=
      (Valuation.map_sub_eq_of_lt_left _ (by simpa using hd_lt_1)).trans (map_one _)
    have hv2 : Valued.v (2 : K) ≤ 1 := by
      simpa using v_natCast_le_one v₀ 2
    refine ⟨?_, ?_⟩
    · rw [hre_ζ, show (1 + d) / (1 - d) - 1 = 2 * d / (1 - d) by field_simp [h1d_ne]; ring,
        map_div₀, map_mul, hv1d, div_one]
      exact mul_le_of_le_one_left' hv2
    · rw [him_ζ, map_div₀, hv1d, div_one]; exact hv2
  have hpow_small (n : ℕ) :
      Valued.v (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re - 1) ≤ Valued.v d ∧
        Valued.v ((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).im ≤ 1 := by
    induction n with
    | zero => rw [pow_zero, Units.val_one]; simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | succ n ih =>
      rw [pow_succ, Units.val_mul]
      have hre_eq : (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0) *
            (ζ : QuadraticAlgebra K d 0)).re - 1 =
          ((((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re - 1) *
            (ζ : QuadraticAlgebra K d 0).re + ((ζ : QuadraticAlgebra K d 0).re - 1)) +
            d * (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).im *
              (ζ : QuadraticAlgebra K d 0).im) := by
        simp; ring
      have hv_re1 : Valued.v ((ζ : QuadraticAlgebra K d 0).re) ≤ 1 := by
        rw [show (ζ : QuadraticAlgebra K d 0).re = 1 + ((ζ : QuadraticAlgebra K d 0).re - 1) by ring]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp) (hζ_small.1.trans hd_lt_1.le))
      have hv_ren : Valued.v (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re) ≤ 1 := by
        rw [show ((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re =
          1 + (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re - 1) by ring]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp) (ih.1.trans hd_lt_1.le))
      refine ⟨?_, ?_⟩
      · rw [hre_eq]
        have ht_a : Valued.v ((((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re - 1) *
            (ζ : QuadraticAlgebra K d 0).re) ≤ Valued.v d := by
          rw [map_mul]; exact (mul_le_of_le_one_right' hv_re1).trans ih.1
        have ht_b : Valued.v (d * (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).im *
            (ζ : QuadraticAlgebra K d 0).im)) ≤ Valued.v d := by
          have him_le : Valued.v (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).im *
              (ζ : QuadraticAlgebra K d 0).im) ≤ 1 := by
            rw [map_mul]; exact mul_le_one' ih.2 hζ_small.2
          rw [map_mul]
          exact mul_le_of_le_one_right' him_le
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le
          ((Valuation.map_add_le_max' _ _ _).trans (max_le ht_a hζ_small.1)) ht_b)
      · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]
        have hi_a : Valued.v (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).re *
            (ζ : QuadraticAlgebra K d 0).im) ≤ 1 := by
          rw [map_mul]; exact mul_le_one' hv_ren hζ_small.2
        have hi_b : Valued.v (((ζ ^ n : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).im *
            (ζ : QuadraticAlgebra K d 0).re) ≤ 1 := by
          rw [map_mul]; exact mul_le_one' ih.2 hv_re1
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le hi_a hi_b)
  let x : K := (ζ' : QuadraticAlgebra K d 0).re
  let y : K := (ζ' : QuadraticAlgebra K d 0).im
  have hx_sub : Valued.v (x - 1) ≤ Valued.v d := (hpow_small m_ord).1
  have hy_le : Valued.v y ≤ 1 := (hpow_small m_ord).2
  have hx_val : Valued.v x = 1 := by
    rw [show x = 1 + (x - 1) by ring]
    exact (Valuation.map_add_eq_of_lt_left _ (by simpa using hx_sub.trans_lt hd_lt_1)).trans (map_one _)
  have hζ'_eq : (ζ' : QuadraticAlgebra K d 0) =
      algebraMap K (QuadraticAlgebra K d 0) x + algebraMap K (QuadraticAlgebra K d 0) y * ω₀ := by
    ext <;> simp [x, y, ω₀]
  have hnorm_ζ : QuadraticAlgebra.norm (ζ : QuadraticAlgebra K d 0) = 1 := by
    rw [hζ_val, map_mul]
    dsimp only [inv_minus, ω₀]
    rw [map_mul, QuadraticAlgebra.norm_algebraMap, QuadraticAlgebra.norm_def]
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      add_zero, mul_one]
    field_simp [h1d_ne]; ring
  have hnorm_ζ' : x ^ 2 - d * y ^ 2 = 1 := by
    have hn : QuadraticAlgebra.norm (ζ' : QuadraticAlgebra K d 0) = 1 := by
      change QuadraticAlgebra.norm ((ζ : QuadraticAlgebra K d 0) ^ m_ord) = 1
      rw [map_pow, hnorm_ζ, one_pow]
    rw [QuadraticAlgebra.norm_def] at hn
    simp only [zero_mul, add_zero] at hn
    linear_combination hn
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow two_ne_zero, mul_zero, sub_zero] at hnorm_ζ'
    rcases sq_eq_one_iff.mp hnorm_ζ' with hx1 | hx1
    · apply hζ'_ne; apply Units.ext
      rw [hζ'_eq, hx1, hy0, map_one, map_zero, zero_mul, add_zero]; rfl
    · rw [hx1, show (-1 : K) - 1 = -2 by ring, Valuation.map_neg] at hx_sub
      exact not_le_of_gt hd_lt_2 hx_sub
  have hω_pow_even (j : ℕ) : (algebraMap K (QuadraticAlgebra K d 0) y * ω₀) ^ (2 * j) =
      algebraMap K (QuadraticAlgebra K d 0) (y ^ (2 * j) * d ^ j) := by
    rw [mul_pow, pow_mul ω₀ 2 j,
      show ω₀ ^ 2 = algebraMap K (QuadraticAlgebra K d 0) d by rw [sq, hω2],
      ← map_pow, ← map_pow, ← map_mul]
  have hω_pow (j : ℕ) : (algebraMap K (QuadraticAlgebra K d 0) y * ω₀) ^ (2 * j + 1) =
      algebraMap K (QuadraticAlgebra K d 0) (y ^ (2 * j + 1) * d ^ j) * ω₀ := by
    rw [pow_succ, hω_pow_even, pow_succ]
    simp only [← mul_assoc, ← map_mul]
    ring_nf
  have him_pow : (∑ j ∈ Finset.range (r + 1),
      if Odd j then (r.choose j : K) * x ^ (r - j) * y ^ j * d ^ ((j - 1) / 2) else 0) = 0 := by
    have h1 : ((ζ' : QuadraticAlgebra K d 0) ^ r).im = 0 := by
      change ((ζ' ^ r : (QuadraticAlgebra K d 0)ˣ) : QuadraticAlgebra K d 0).im = 0
      rw [hζ'_pow, Units.val_one]; rfl
    have h2 : (ζ' : QuadraticAlgebra K d 0) ^ r = ∑ j ∈ Finset.range (r + 1),
        (algebraMap K (QuadraticAlgebra K d 0) (r.choose j : K) *
          algebraMap K (QuadraticAlgebra K d 0) (x ^ (r - j))) *
          (algebraMap K (QuadraticAlgebra K d 0) y * ω₀) ^ j := by
      rw [hζ'_eq, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_pow, ← map_natCast (algebraMap K (QuadraticAlgebra K d 0))]
      ring
    rw [h2] at h1
    have h3 : ∀ j ∈ Finset.range (r + 1), ((algebraMap K (QuadraticAlgebra K d 0) (r.choose j : K) *
          algebraMap K (QuadraticAlgebra K d 0) (x ^ (r - j))) *
          (algebraMap K (QuadraticAlgebra K d 0) y * ω₀) ^ j).im =
        if Odd j then (r.choose j : K) * x ^ (r - j) * y ^ j * d ^ ((j - 1) / 2) else 0 := by
      intro j _
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hnot : ¬ Odd (t + t) := by simp
        simp only [hnot, ↓reduceIte]
        rw [show t + t = 2 * t by ring, hω_pow_even, ← map_mul, ← map_mul]
        simp only [QuadraticAlgebra.algebraMap_im]
      · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
        simp only [hodd, ↓reduceIte]
        rw [hω_pow, ← mul_assoc, ← map_mul, ← map_mul,
          show ((2 * t + 1 - 1) / 2) = t by omega]
        simp only [ω₀, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        ring
    have him_sum : ∀ s : Finset ℕ, ∀ f : ℕ → QuadraticAlgebra K d 0,
        (∑ j ∈ s, f j).im = ∑ j ∈ s, (f j).im := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp only [Finset.sum_insert ha, QuadraticAlgebra.im_add, ih]
    rw [him_sum] at h1
    have h4 : ∑ j ∈ Finset.range (r + 1), ((algebraMap K (QuadraticAlgebra K d 0) (r.choose j : K) *
          algebraMap K (QuadraticAlgebra K d 0) (x ^ (r - j))) *
          (algebraMap K (QuadraticAlgebra K d 0) y * ω₀) ^ j).im =
        ∑ j ∈ Finset.range (r + 1),
          if Odd j then (r.choose j : K) * x ^ (r - j) * y ^ j * d ^ ((j - 1) / 2) else 0 :=
      Finset.sum_congr rfl h3
    rw [← h4, h1]
  have hsplit_sum : (r : K) * x ^ (r - 1) * y +
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ Odd j ∧ 3 ≤ j),
        (r.choose j : K) * x ^ (r - j) * y ^ j * d ^ ((j - 1) / 2) = 0 := by
    have hr2 : 2 ≤ r := hr_prime.two_le
    have h1_mem : 1 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1_mem] at him_pow
    simp only [odd_one, ↓reduceIte] at him_pow
    simp only [Nat.choose_one_right, pow_one, Nat.sub_self, Nat.zero_div, pow_zero, mul_one] at him_pow
    convert him_pow using 2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨hj_lt, hj_odd, hj3⟩
      exact ⟨⟨by omega, hj_lt⟩, hj_odd⟩
    · rintro ⟨⟨hne, hj_lt⟩, hj_odd⟩
      refine ⟨hj_lt, hj_odd, ?_⟩
      obtain ⟨t, rfl⟩ := hj_odd
      omega
  have hdiv_y : (r : K) * x ^ (r - 1) =
      - ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ Odd j ∧ 3 ≤ j),
        (r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2) := by
    have hmul_y : ((r : K) * x ^ (r - 1) +
        ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ Odd j ∧ 3 ≤ j),
          (r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2)) * y = 0 := by
      rw [add_mul, Finset.sum_mul]
      convert hsplit_sum using 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj3 := (Finset.mem_filter.mp hj).2.2
      rw [show y ^ j = y ^ (j - 1) * y by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul_y).resolve_right hy_ne)
  have hr_val_lt : ∀ j ∈ (Finset.range (r + 1)).filter (fun j ↦ Odd j ∧ 3 ≤ j),
      Valued.v ((r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2)) <
        Valued.v (r : K) := by
    intro j hj
    obtain ⟨hj_lt, _, hj3⟩ := Finset.mem_filter.mp hj
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_lt)
    have hd_pow : Valued.v (d ^ ((j - 1) / 2)) ≤ Valued.v d := by
      rw [map_pow]
      exact pow_le_of_le_one zero_le hd_lt_1.le (by omega)
    have hxy : Valued.v (x ^ (r - j) * y ^ (j - 1)) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hx_val, one_pow, one_mul]
      exact pow_le_one₀ zero_le hy_le
    have hr_le : Valued.v (p : K) ≤ Valued.v (r : K) ∨ Valued.v (r : K) = 1 := by
      by_cases hrp : r = p
      · left; rw [hrp]
      · right
        have hr_not : (r : 𝓞 F) ∉ v₀.asIdeal := by
          intro hrm
          have hcop : IsCoprime (p : 𝓞 F) (r : 𝓞 F) :=
            (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦
              hrp ((Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hd).symm).cast
          obtain ⟨a, b, hab⟩ := hcop
          have h1 : (1 : 𝓞 F) ∈ v₀.asIdeal :=
            hab ▸ add_mem (Ideal.mul_mem_left _ a hp_mem) (Ideal.mul_mem_left _ b hrm)
          exact v₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        have h := New.v_algebraMap_eq_one hr_not
        simpa [show algebraMap F K ((r : ℕ) : 𝓞 F) = (r : K) by simp] using h
    have hd_lt_r : Valued.v d < Valued.v (r : K) := by
      rcases hr_le with hr_le | hr1
      · exact hd_lt_p.trans_le hr_le
      · rw [hr1]; exact hd_lt_1
    have hr_pos_v : 0 < Valued.v (r : K) := by
      rw [pos_iff_ne_zero, Valued.v.ne_zero_iff]
      exact Nat.cast_ne_zero.mpr hr_prime.ne_zero
    by_cases hjr : j = r
    · subst hjr
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
      have hy_pow : Valued.v (y ^ (r - 1)) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hy_le
      rw [map_mul]
      exact (mul_le_of_le_one_left' hy_pow).trans_lt (hd_pow.trans_lt hd_lt_r)
    · have hj_lt_r : j < r := lt_of_le_of_ne hj_le hjr
      obtain ⟨k_ch, hk_ch⟩ := Nat.Prime.dvd_choose_self hr_prime (by omega) hj_lt_r
      have hch_le : Valued.v (r.choose j : K) ≤ Valued.v (r : K) := by
        rw [hk_ch, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right' (by simpa using v_natCast_le_one v₀ k_ch)
      rw [map_mul, map_mul, map_mul]
      calc Valued.v (r.choose j : K) * Valued.v (x ^ (r - j)) * Valued.v (y ^ (j - 1)) *
            Valued.v (d ^ ((j - 1) / 2))
          = Valued.v (r.choose j : K) * (Valued.v (x ^ (r - j)) * Valued.v (y ^ (j - 1))) *
              Valued.v (d ^ ((j - 1) / 2)) := by rw [mul_assoc (Valued.v (r.choose j : K))]
        _ ≤ Valued.v (r : K) * 1 * Valued.v d := by
            refine mul_le_mul' (mul_le_mul' hch_le ?_) hd_pow
            rw [← map_mul]; exact hxy
        _ = Valued.v (r : K) * Valued.v d := by rw [mul_one]
        _ < Valued.v (r : K) * 1 := mul_lt_mul_of_pos_left hd_lt_1 hr_pos_v
        _ = Valued.v (r : K) := mul_one _
  have hv_sum_lt : ∀ s : Finset ℕ,
      (∀ j ∈ s, Valued.v ((r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2)) <
        Valued.v (r : K)) →
      Valued.v (∑ j ∈ s, (r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2)) <
        Valued.v (r : K) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero, pos_iff_ne_zero, Valued.v.ne_zero_iff]
      exact Nat.cast_ne_zero.mpr hr_prime.ne_zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt (hs a (Finset.mem_insert_self a s))
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)))
  have hcontra : Valued.v (r : K) < Valued.v (r : K) := by
    calc Valued.v (r : K)
        = Valued.v ((r : K) * x ^ (r - 1)) := by rw [map_mul, map_pow, hx_val, one_pow, mul_one]
      _ = Valued.v (- ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ Odd j ∧ 3 ≤ j),
            (r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2)) := by rw [hdiv_y]
      _ = Valued.v (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ Odd j ∧ 3 ≤ j),
            (r.choose j : K) * x ^ (r - j) * y ^ (j - 1) * d ^ ((j - 1) / 2)) := Valuation.map_neg Valued.v _
      _ < Valued.v (r : K) := hv_sum_lt _ hr_val_lt
  exact lt_irrefl _ hcontra

end Lib.HilbertGalois.QCT
