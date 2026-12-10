module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.DiscreteValuationRing.Eisenstein

/-!
# Dyadic Cyclotomic Polynomials `Φ_{2^j}(X) = X^{2^{j-1}} + 1` and DVR Components `R_{Φ_j}`

Constructs the `2`-power cyclotomic polynomials `dyadicCyclotomicPoly j = X^{2^{j-1}} + 1 ∈ ℤ_2[X]`
and their quotient rings `dyadicCompRing j = AdjoinRoot (dyadicCyclotomicPoly j)`, establishing:

* Telescoping factorization `(X^{2^r} - 1) * dyadicHiPoly r N = X^{2^N} - 1` (`r ≤ N`).
* Eisenstein irreducibility of `X^{2^{j-1}} + 1` over `ℤ_2` for `j ≥ 1` (after `X ↦ Y + 1`).
* `IsDomain`, `IsDiscreteValuationRing` (hence `IsPrincipalIdealRing`), and `Infinite` for
  `dyadicCompRing j` (`j ≥ 1`).
* Basic root-of-unity identities `root ^ (2 ^ (j - 1)) = -1` and `root ^ (2 ^ N) = 1` (`1 ≤ j ≤ N`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Lib.BrumerStark

/-- The `2^j`-th cyclotomic polynomial `X^{2^{j-1}} + 1 ∈ ℤ_2[X]` (for `j ≥ 1`). -/
def dyadicCyclotomicPoly (j : ℕ) : Polynomial ℤ_[2] :=
  Polynomial.X ^ (2 ^ (j - 1)) + 1

/-- The high-level cyclotomic product `Φ_hi(X) = ∏_{j ∈ Ioc r N} (X^{2^{j-1}} + 1) ∈ ℤ_2[X]`. -/
def dyadicHiPoly (r N : ℕ) : Polynomial ℤ_[2] :=
  ∏ j ∈ Finset.Ioc r N, dyadicCyclotomicPoly j

/-- The `j`-th cyclotomic component ring `R_{Φ_j} = ℤ_2[X] / (X^{2^{j-1}} + 1)`. -/
abbrev dyadicCompRing (j : ℕ) : Type :=
  AdjoinRoot (dyadicCyclotomicPoly j)

/-- `dyadicCyclotomicPoly j` is monic. -/
theorem dyadicCyclotomicPoly_monic (j : ℕ) : (dyadicCyclotomicPoly j).Monic :=
  monic_X_pow_add_C 1 (pow_ne_zero _ two_ne_zero)

/-- `dyadicCyclotomicPoly j` has degree `2 ^ (j - 1)`. -/
theorem dyadicCyclotomicPoly_natDegree (j : ℕ) :
    (dyadicCyclotomicPoly j).natDegree = 2 ^ (j - 1) :=
  natDegree_X_pow_add_C

/-- Telescoping factorization `(X^{2^r} - 1) * Φ_hi(X) = X^{2^N} - 1` in `ℤ_2[X]`. -/
theorem poly_factor_two_pow {r N : ℕ} (hrN : r ≤ N) :
    (Polynomial.X ^ (2 ^ r) - 1 : Polynomial ℤ_[2]) * dyadicHiPoly r N =
      Polynomial.X ^ (2 ^ N) - 1 := by
  induction N, hrN using Nat.le_induction with
  | base => simp [dyadicHiPoly]
  | succ k hk ih =>
    rw [dyadicHiPoly, Finset.prod_Ioc_succ_top (by omega), ← mul_assoc]
    change ((Polynomial.X ^ (2 ^ r) - 1 : Polynomial ℤ_[2]) * dyadicHiPoly r k) *
      dyadicCyclotomicPoly (k + 1) = Polynomial.X ^ (2 ^ (k + 1)) - 1
    rw [ih, dyadicCyclotomicPoly, Nat.add_sub_cancel]
    have hpow : (Polynomial.X ^ (2 ^ (k + 1)) : Polynomial ℤ_[2]) = (Polynomial.X ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [hpow]
    ring

/-- `dyadicHiPoly r N` is monic. -/
theorem dyadicHiPoly_monic (r N : ℕ) : (dyadicHiPoly r N).Monic :=
  monic_prod_of_monic _ _ fun j _ => dyadicCyclotomicPoly_monic j

private theorem dyadicCyclotomicPoly_comp_isEisensteinAt (j : ℕ) :
    ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)).IsEisensteinAt
      (IsLocalRing.maximalIdeal ℤ_[2]) := by
  have hf_eq : (dyadicCyclotomicPoly j).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) ^ (2 ^ (j - 1)) + 1 := by
    simp [dyadicCyclotomicPoly]
  have hmo : ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)).Monic :=
    (dyadicCyclotomicPoly_monic j).comp (monic_X_add_C 1) (by simp)
  have hdeg : ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)).natDegree = 2 ^ (j - 1) := by
    rw [natDegree_comp, dyadicCyclotomicPoly_natDegree, ← C_1, natDegree_X_add_C, mul_one]
  refine hmo.isEisensteinAt_of_mem_of_notMem (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top
    (fun {n} hn => ?_) ?_
  · rw [hdeg] at hn
    let φ := Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[2])
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hf_eq]
    have h2 : (2 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) = 0 := by
      change φ 2 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span rfl
    have hpow : ∀ k : ℕ, (Polynomial.X + 1 : Polynomial (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) ^
        (2 ^ k) = Polynomial.X ^ (2 ^ k) + 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih]
        calc ((Polynomial.X ^ (2 ^ k) + 1 :
              Polynomial (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2])) ^ 2)
            = (Polynomial.X ^ (2 ^ k)) ^ 2 + C (2 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) *
                Polynomial.X ^ (2 ^ k) + 1 := by
              simp only [map_ofNat]
              ring
          _ = Polynomial.X ^ (2 ^ k * 2) + 1 := by simp [h2, pow_mul]
    have hmap : ((Polynomial.X + 1 : Polynomial ℤ_[2]) ^ (2 ^ (j - 1)) + 1).map φ =
        Polynomial.X ^ (2 ^ (j - 1)) := by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        hpow (j - 1)]
      calc Polynomial.X ^ (2 ^ (j - 1)) + 1 + 1
          = Polynomial.X ^ (2 ^ (j - 1)) + C (2 : ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) := by
            simp only [map_ofNat]
            ring
        _ = Polynomial.X ^ (2 ^ (j - 1)) := by simp [h2]
    rw [hmap, coeff_X_pow, ite_eq_right_iff]
    intro hne
    exact absurd hne hn.ne
  · rw [hf_eq, coeff_zero_eq_eval_zero]
    have heval : ((Polynomial.X + 1 : Polynomial ℤ_[2]) ^ (2 ^ (j - 1)) + 1).eval 0 = 2 := by
      norm_num
    rw [heval, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have h' := (PadicInt.pow_p_dvd_int_iff (p := 2) 2 2).mp (by simpa using h)
    norm_num at h'

/-- For `j ≥ 1`, `X^{2^{j-1}} + 1` is irreducible in `ℤ_2[X]` (Eisenstein after `X ↦ Y + 1`). -/
theorem dyadicCyclotomicPoly_irreducible {j : ℕ} (hj : 1 ≤ j) :
    Irreducible (dyadicCyclotomicPoly j) := by
  refine (fun _ => ?_) hj
  have hmo : ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)).Monic :=
    (dyadicCyclotomicPoly_monic j).comp (monic_X_add_C 1) (by simp)
  have hdeg : ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)).natDegree = 2 ^ (j - 1) := by
    rw [natDegree_comp, dyadicCyclotomicPoly_natDegree, ← C_1, natDegree_X_add_C, mul_one]
  have hirr : Irreducible ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)) :=
    (dyadicCyclotomicPoly_comp_isEisensteinAt j).irreducible
      (IsLocalRing.maximalIdeal.isMaximal _).isPrime hmo.isPrimitive
      (by rw [hdeg]; positivity)
  let e : Polynomial ℤ_[2] ≃+* Polynomial ℤ_[2] :=
    { toFun := fun p => p.comp (Polynomial.X + 1)
      invFun := fun p => p.comp (Polynomial.X - 1)
      left_inv := fun p => by simp [comp_assoc]
      right_inv := fun p => by simp [comp_assoc]
      map_mul' := fun p q => Polynomial.mul_comp p q _
      map_add' := fun _ _ => Polynomial.add_comp }
  refine ⟨fun hu => hirr.not_isUnit (hu.map e), fun a b hab => ?_⟩
  have h := hirr.isUnit_or_isUnit ((congrArg e hab).trans (e.map_mul a b))
  exact h.imp (fun ha => by simpa using ha.map e.symm)
    (fun hb => by simpa using hb.map e.symm)

/-- For `j ≥ 1`, `R_{Φ_j} = ℤ_2[X]/(X^{2^{j-1}} + 1)` is an integral domain. -/
theorem isDomain_dyadicCompRing {j : ℕ} (hj : 1 ≤ j) : IsDomain (dyadicCompRing j) :=
  AdjoinRoot.isDomain_of_prime (dyadicCyclotomicPoly_irreducible hj).prime

/-- For `j ≥ 1`, `R_{Φ_j}` is a discrete valuation ring (hence a PID). -/
theorem isDiscreteValuationRing_dyadicCompRing {j : ℕ} (hj : 1 ≤ j) :
    letI : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj
    IsDiscreteValuationRing (dyadicCompRing j) := by
  let : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj
  have : FaithfulSMul ℤ_[2] (dyadicCompRing j) :=
    AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (dyadicCyclotomicPoly_monic j)
      (natDegree_pos_iff_degree_pos.mp (by rw [dyadicCyclotomicPoly_natDegree]; positivity))
  let x : dyadicCompRing j := AdjoinRoot.root (dyadicCyclotomicPoly j) - 1
  have hx : Polynomial.aeval x ((dyadicCyclotomicPoly j).comp (Polynomial.X + 1)) = 0 := by
    rw [aeval_comp, map_add, aeval_X, aeval_one, sub_add_cancel, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self]
  have hadj : Algebra.adjoin ℤ_[2] {x} = ⊤ := by
    rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]
    have hmem : AdjoinRoot.root (dyadicCyclotomicPoly j) = x + 1 := by ring
    rw [hmem]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)
  exact Polynomial.IsEisensteinAt.isDiscreteValuationRing_of_adjoin_eq_top
    (dyadicCyclotomicPoly_comp_isEisensteinAt j) hx hadj

/-- For `j ≥ 1`, `R_{Φ_j}` is infinite (contains `ℤ_2`). -/
theorem infinite_dyadicCompRing {j : ℕ} (hj : 1 ≤ j) : Infinite (dyadicCompRing j) := by
  refine (fun _ => ?_) hj
  have : FaithfulSMul ℤ_[2] (dyadicCompRing j) :=
    AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (dyadicCyclotomicPoly_monic j)
      (natDegree_pos_iff_degree_pos.mp (by rw [dyadicCyclotomicPoly_natDegree]; positivity))
  have : Infinite ℤ_[2] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[2]) Nat.cast_injective
  exact Infinite.of_injective (algebraMap ℤ_[2] (dyadicCompRing j))
    (FaithfulSMul.algebraMap_injective ℤ_[2] (dyadicCompRing j))

/-- In `dyadicCompRing j`, `root ^ (2 ^ (j - 1)) = -1`. -/
theorem root_pow_half_eq_neg_one (j : ℕ) :
    (AdjoinRoot.root (dyadicCyclotomicPoly j)) ^ (2 ^ (j - 1)) = -1 := by
  have h : Polynomial.aeval (AdjoinRoot.root (dyadicCyclotomicPoly j))
      (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℤ_[2]) = 0 := by
    change Polynomial.aeval (AdjoinRoot.root (dyadicCyclotomicPoly j)) (dyadicCyclotomicPoly j) = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [map_add, map_pow, map_one, aeval_X] at h
  exact eq_neg_of_add_eq_zero_left h

/-- For `1 ≤ j ≤ N`, `root ^ (2 ^ N) = 1` in `dyadicCompRing j`. -/
theorem root_pow_two_pow_eq_one {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    (AdjoinRoot.root (dyadicCyclotomicPoly j)) ^ (2 ^ N) = 1 := by
  have hsplit : 2 ^ N = (2 ^ (j - 1) * 2) * 2 ^ (N - j) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hsplit, pow_mul, pow_mul, root_pow_half_eq_neg_one j]
  norm_num

end Lib.BrumerStark
