module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shifted Univariate Hensel Lifting Helper

Polynomial non-vanishing on infinite sets and shifted univariate Hensel lifting over a Henselian
DVR, used by `DenseRatPoints.lean`.
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

theorem exists_eval_ne_zero_of_infinite {K : Type*} [Field K] :
    ∀ {n : ℕ} {S : Fin n → Set K} (_ : ∀ i, (S i).Infinite)
      {c : MvPolynomial (Fin n) K} (_ : c ≠ 0),
      ∃ x : Fin n → K, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x c ≠ 0
  | 0, _, _, c, hc => ⟨Fin.elim0, fun i ↦ i.elim0, by
      rw [MvPolynomial.eq_C_of_isEmpty c, MvPolynomial.eval_C]
      exact fun h ↦ hc (by rw [MvPolynomial.eq_C_of_isEmpty c, h, map_zero])⟩
  | n + 1, S, hS, c, hc => by
    let p := MvPolynomial.finSuccEquiv K n c
    have hp : p ≠ 0 := fun h ↦ hc ((MvPolynomial.finSuccEquiv K n).injective (by simp [p, h]))
    obtain ⟨x', hx', hlead⟩ := exists_eval_ne_zero_of_infinite (fun i ↦ hS i.succ)
      (Polynomial.leadingCoeff_ne_zero.mpr hp)
    let q : Polynomial K := p.map (MvPolynomial.eval x')
    have hq : q ≠ 0 := fun h ↦ hlead (by simpa [q] using congrArg (·.coeff p.natDegree) h)
    obtain ⟨x₀, hx₀S, hx₀r⟩ := ((hS 0).sdiff q.roots.finite_toSet).nonempty
    refine ⟨Fin.cons x₀ x', Fin.cons hx₀S hx', fun h0 ↦ hx₀r ((Polynomial.mem_roots hq).mpr ?_)⟩
    exact (MvPolynomial.eval_eq_eval_mv_eval' x' x₀ c).symm.trans h0

lemma dvd_eval_mul_sub_coeff_zero {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (c : R) (y : Fin n → R) :
    c ∣ MvPolynomial.eval (fun i ↦ c * y i) p - p.coeff 0 := by
  classical
  rw [MvPolynomial.eval_eq']
  have hterm : ∀ d : Fin n →₀ ℕ, d ≠ 0 → c ∣ p.coeff d * ∏ i, (c * y i) ^ d i := fun d hd ↦ by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd
    refine dvd_mul_of_dvd_right (dvd_trans ⟨y i * (c * y i) ^ (d i - 1), ?_⟩
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), pow_succ']
    ring
  by_cases h0 : (0 : Fin n →₀ ℕ) ∈ p.support
  · rw [← Finset.add_sum_erase _ _ h0]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
    exact Finset.dvd_sum fun d hd ↦ hterm d (Finset.ne_of_mem_erase hd)
  · rw [MvPolynomial.notMem_support_iff.mp h0, sub_zero]
    exact Finset.dvd_sum fun d hd ↦ hterm d fun heq ↦ h0 (heq ▸ hd)

lemma exists_hensel_root_of_shifted {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R] {π : R} (hπ : Irreducible π)
    {n : ℕ} (F₀ G₀ : Polynomial (MvPolynomial (Fin n) R))
    (hF0 : (F₀.coeff 0).coeff 0 = 0) (hF1 : (F₀.coeff 1).coeff 0 ≠ 0) (hG0 : (G₀.coeff 0).coeff 0 ≠ 0)
    (y : Fin n → R) :
    ∃ s : R,
      (F₀.map (MvPolynomial.eval (fun i ↦ (π ^ 2 * (F₀.coeff 1).coeff 0 ^ 2 * (G₀.coeff 0).coeff 0) * y i))).eval
        ((π * (F₀.coeff 1).coeff 0 * (G₀.coeff 0).coeff 0) * s) = 0 ∧
      (G₀.map (MvPolynomial.eval (fun i ↦ (π ^ 2 * (F₀.coeff 1).coeff 0 ^ 2 * (G₀.coeff 0).coeff 0) * y i))).eval
        ((π * (F₀.coeff 1).coeff 0 * (G₀.coeff 0).coeff 0) * s) ≠ 0 := by
  let c₁ := (F₀.coeff 1).coeff 0; let b₁ := (G₀.coeff 0).coeff 0
  let d := π * c₁ * b₁; let e := π ^ 2 * c₁ ^ 2 * b₁
  let f_y := F₀.map (MvPolynomial.eval (fun i ↦ e * y i))
  let g_y := G₀.map (MvPolynomial.eval (fun i ↦ e * y i))
  obtain ⟨w₀, hw₀⟩ := dvd_eval_mul_sub_coeff_zero (F₀.coeff 0) e y
  obtain ⟨w₁, hw₁⟩ := dvd_eval_mul_sub_coeff_zero (F₀.coeff 1) e y
  have hf0 : f_y.coeff 0 = (π * c₁ ^ 2 * b₁) * (π * w₀) := by rw [Polynomial.coeff_map]; linear_combination hw₀ + hF0
  have hf1 : f_y.coeff 1 = c₁ + e * w₁ := by rw [Polynomial.coeff_map]; linear_combination hw₁
  let c := π * w₀; let u := 1 + π ^ 2 * c₁ * b₁ * w₁; let k := f_y.natDegree
  let gc : ℕ → R := fun i ↦ if i = 1 then u else π * b₁ * d ^ (i - 2) * f_y.coeff i
  let m : Polynomial R := Polynomial.X ^ (k + 1) +
    ∑ i ∈ Finset.range (k + 1), Polynomial.C (gc (i + 1) * c ^ i) * Polynomial.X ^ (k - i)
  have hm_mon : m.Monic := Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (k + 1))).mpr fun i _ ↦
      (Polynomial.degree_C_mul_X_pow_le (k - i) _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.sub_lt_succ k i))))
  have hπm : π ∈ maximalIdeal R := by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
  have hcm : c ∈ maximalIdeal R := (maximalIdeal R).mul_mem_right _ hπm
  have hm_u : π ^ 2 * c₁ * b₁ * w₁ ∈ maximalIdeal R :=
    (maximalIdeal R).mul_mem_right _ ((maximalIdeal R).mul_mem_right _
      ((maximalIdeal R).mul_mem_right _ (pow_two π ▸ (maximalIdeal R).mul_mem_left _ hπm)))
  have hum : IsUnit u := notMem_maximalIdeal.mp fun hmem ↦ Ideal.IsPrime.ne_top'
    ((maximalIdeal R).eq_top_iff_one.mpr (by simpa [u] using (maximalIdeal R).sub_mem hmem hm_u))
  have hcm_pow : ∀ j : ℕ, c ^ (j + 1) ∈ maximalIdeal R := fun j ↦ by
    rw [pow_succ]; exact (maximalIdeal R).mul_mem_left _ hcm
  have hm0 : m.eval (-u) ∈ maximalIdeal R := by
    simp only [m, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero, gc, ite_true]
    rw [add_left_comm, show (-u) ^ (k + 1) + u * (-u) ^ k = 0 by rw [pow_succ']; ring, add_zero]
    exact (maximalIdeal R).sum_mem fun i _ ↦ (maximalIdeal R).mul_mem_right _
      ((maximalIdeal R).mul_mem_left _ (hcm_pow i))
  have hm1 : IsUnit (m.derivative.eval (-u)) := by
    have hres : residue R (m.derivative.eval (-u)) = residue R ((-u) ^ k) := by
      simp only [m, map_add, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        mul_zero, add_zero, Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
        Finset.sum_range_succ', pow_zero, Nat.sub_zero, gc, ite_true, map_mul]
      rw [Finset.sum_eq_zero (fun i _ ↦ by
        simp only [(residue_eq_zero_iff _).mpr (hcm_pow i), zero_mul, mul_zero]), zero_add]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [← map_add, ← map_mul]
        congr 1
        rw [show k' + 1 + 1 - 1 = k' + 1 by omega, show k' + 1 - 1 = k' by omega]
        push_cast; ring
    exact (residue_ne_zero_iff_isUnit _).mp (hres ▸ ((hum.neg.pow k).map (residue R)).ne_zero)
  obtain ⟨U, hU, hUu⟩ := HenselianLocalRing.is_henselian m hm_mon (-u) hm0 hm1
  have hUu_unit : IsUnit U := notMem_maximalIdeal.mp fun hUm ↦ notMem_maximalIdeal.mpr hum.neg
    (by simpa using (maximalIdeal R).sub_mem hUm hUu)
  let s : R := c * ((hUu_unit.unit⁻¹ : Rˣ) : R)
  have hUinv : ((hUu_unit.unit⁻¹ : Rˣ) : R) * U = 1 := by
    calc ((hUu_unit.unit⁻¹ : Rˣ) : R) * U = ((hUu_unit.unit⁻¹ : Rˣ) : R) * (hUu_unit.unit : R) :=
          congrArg _ hUu_unit.unit_spec.symm
      _ = 1 := Units.inv_mul _
  have hf1_ne : f_y.coeff 1 ≠ 0 := by
    rw [hf1, show c₁ + e * w₁ = c₁ * u by dsimp [e, u]; ring]
    exact mul_ne_zero hF1 hum.ne_zero
  have hk_pos : 1 ≤ k := Polynomial.le_natDegree_of_ne_zero hf1_ne
  refine ⟨s, ?_, ?_⟩
  · have hkey : f_y.eval (d * s) * U ^ (k + 1) = (π * c₁ ^ 2 * b₁) * c * m.eval U := by
      have hterm : ∀ i ∈ Finset.range k,
          f_y.coeff (i + 1) * (d * s) ^ (i + 1) * U ^ (k + 1) =
            (π * c₁ ^ 2 * b₁) * c * (gc (i + 1) * c ^ i * U ^ (k - i)) := fun i hi ↦ by
        have hik : U ^ (k + 1) = U ^ (k - i) * U ^ (i + 1) := by
          rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega
        rw [hik]; rcases eq_or_ne i 0 with rfl | hi0
        · simp only [zero_add, gc, ite_true, pow_zero, mul_one, Nat.sub_zero, pow_one, hf1]
          rw [show (c₁ + e * w₁) * (d * s) * (U ^ k * U) = (π * c₁ ^ 2 * b₁) * c * u * U ^ k *
              (((hUu_unit.unit⁻¹ : Rˣ) : R) * U) by dsimp [s, d, e, c, u]; ring,
            hUinv, mul_one]
          ring
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          have hgc : gc (i + 1) = π * b₁ * d ^ (i - 1) * f_y.coeff (i + 1) := by
            dsimp [gc]
            split_ifs
            · omega
            · rw [show i + 1 - 2 = i - 1 by omega]
          have hd_pow : d ^ (i + 1) = (π * c₁ * b₁) ^ 2 * d ^ (i - 1) := by
            rw [show i + 1 = 2 + (i - 1) by omega, pow_add]
          rw [hgc, mul_pow, hd_pow]
          calc f_y.coeff (i + 1) * (((π * c₁ * b₁) ^ 2 * d ^ (i - 1)) * (c * ((hUu_unit.unit⁻¹ : Rˣ) : R)) ^ (i + 1)) *
                (U ^ (k - i) * U ^ (i + 1))
              = (π * c₁ ^ 2 * b₁) * c * (π * b₁ * d ^ (i - 1) * f_y.coeff (i + 1) * c ^ i * U ^ (k - i)) *
                  (((hUu_unit.unit⁻¹ : Rˣ) : R) * U) ^ (i + 1) := by rw [pow_succ]; ring
            _ = _ := by rw [hUinv, one_pow, mul_one]
      have hlast : gc (k + 1) = 0 := by
        dsimp [gc]; split_ifs with hcond
        · omega
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self k), mul_zero]
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      change (∑ i ∈ Finset.range (k + 1), f_y.coeff i * (d * s) ^ i * U ^ (k + 1)) = _
      rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, pow_zero, mul_one, hf0, add_comm]
      simp only [m, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Finset.sum_range_succ, hlast, zero_mul, add_zero, mul_add,
        Finset.mul_sum]
      dsimp only [c]
    rw [hU.eq_zero, mul_zero] at hkey
    dsimp only [f_y, d, e] at hkey
    exact (hUu_unit.pow (k + 1)).mul_left_eq_zero.mp hkey
  · obtain ⟨z₀, hz₀⟩ := dvd_eval_mul_sub_coeff_zero (G₀.coeff 0) e y
    obtain ⟨z₁, hz₁⟩ : b₁ * π ∣ g_y.eval (d * s) - g_y.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos _),
        Finset.sum_range_one, pow_zero, mul_one, add_sub_cancel_left]
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [← Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1, pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ⟨c₁ * s, by dsimp [d]; ring⟩ _) _
    have hg0 : g_y.coeff 0 = b₁ + e * z₀ := by rw [Polynomial.coeff_map]; linear_combination hz₀
    rw [show g_y.eval (d * s) = b₁ * (1 + π * (π * c₁ ^ 2 * z₀ + z₁)) by linear_combination hz₁ + hg0]
    have hm_g : π * (π * c₁ ^ 2 * z₀ + z₁) ∈ maximalIdeal R := (maximalIdeal R).mul_mem_right _ hπm
    exact mul_ne_zero hG0 (IsUnit.ne_zero (notMem_maximalIdeal.mp fun hmem ↦ Ideal.IsPrime.ne_top'
      ((maximalIdeal R).eq_top_iff_one.mpr (by simpa using (maximalIdeal R).sub_mem hmem hm_g))))

end Lib.AlgebraicGeometry.Neron.Existence
