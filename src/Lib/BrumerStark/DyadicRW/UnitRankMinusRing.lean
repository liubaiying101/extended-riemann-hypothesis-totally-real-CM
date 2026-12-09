module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

/-!
# Ring-theoretic facts about `ℤ_2[G]⁻ = ℤ_2[G] / (1 + c)`

* `UnitRankStalk.mem_span_oneAdd_of_oneSub_mul_eq_zero`: in `k[G]` with `c² = 1 ≠ c`, the
  annihilator of `1 - c` is contained in `(1 + c)`.
* `UnitRankStalk.algebraMap_cmConj_twoMinus`: `c ↦ -1` in `ℤ_2[G]⁻`.
* `UnitRankStalk.natCast_mem_nonZeroDivisors_twoMinus`: `ℤ_2[G]⁻` is `ℤ`-torsion-free.
* `UnitRankStalk.charZero_residueField_twoMinus`: residue fields of `ℤ_2[G]⁻` at minimal primes
  have characteristic zero.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark.DyadicRW.UnitRankStalk

/-- In `k[G]` with `c * c = 1` and `c ≠ 1`, if `(1 - c) x = 0` then `x ∈ (1 + c)`. -/
theorem mem_span_oneAdd_of_oneSub_mul_eq_zero {k G : Type*} [CommRing k] [CommGroup G] [Finite G]
    (c : G) (hc2 : c * c = 1) (hc_ne : c ≠ 1) (x : MonoidAlgebra k G)
    (hx : (MonoidAlgebra.single (1 : G) (1 : k) - MonoidAlgebra.single c (1 : k)) * x = 0) :
    x ∈ Ideal.span {MonoidAlgebra.single (1 : G) (1 : k) + MonoidAlgebra.single c (1 : k)} := by
  classical
  let R := MonoidAlgebra k G
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  rw [sub_mul, ← MonoidAlgebra.one_def, one_mul, sub_eq_zero] at hx
  have hcoeff (g : G) : x.coeff (c * g) = x.coeff g := by
    have h1 := congrArg (fun r : R ↦ r.coeff (c * g)) hx.symm
    rw [MonoidAlgebra.coeff_single_mul_apply, hc_inv, ← mul_assoc, hc2, one_mul, one_mul] at h1
    exact h1.symm
  let K : Subgroup G := Subgroup.zpowers c
  have : Fintype (G ⧸ K) := Fintype.ofFinite _
  let y : R := ∑ q : G ⧸ K, MonoidAlgebra.single q.out (x.coeff q.out)
  have hxy : x = y * (MonoidAlgebra.single (1 : G) (1 : k) + MonoidAlgebra.single c (1 : k)) := by
    ext h
    rw [mul_add, ← MonoidAlgebra.one_def, mul_one, MonoidAlgebra.coeff_add]
    change x.coeff h = y.coeff h + (y * MonoidAlgebra.single c (1 : k)).coeff h
    rw [MonoidAlgebra.coeff_mul_single_apply, hc_inv, mul_one]
    have hy_coeff (g : G) : y.coeff g =
        if g = (QuotientGroup.mk g : G ⧸ K).out then x.coeff g else 0 := by
      have hsum : y.coeff g = ∑ q : G ⧸ K, (MonoidAlgebra.single q.out (x.coeff q.out)).coeff g :=
        map_sum (AddMonoidHom.mk' (fun r : R ↦ r.coeff g) (fun _ _ ↦ rfl)) _ _
      rw [hsum, Finset.sum_eq_single (QuotientGroup.mk g)]
      · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases h1 : (QuotientGroup.mk g : G ⧸ K).out = g
        · simp [h1]
        · simp [h1, Ne.symm h1]
      · intro q _ hq
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        intro h1
        exact False.elim (hq (by rw [← h1, QuotientGroup.out_eq']))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let q₀ : G ⧸ K := QuotientGroup.mk h
    have hrel : q₀.out⁻¹ * h ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hrel
    have hcases : c ^ n = 1 ∨ c ^ n = c := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul, zpow_mul, show c ^ (2 : ℤ) = c * c from zpow_two c, hc2, one_zpow]
      · right; rw [zpow_add, zpow_mul, show c ^ (2 : ℤ) = c * c from zpow_two c, hc2, one_zpow,
          one_mul, zpow_one]
    have hq_c : (QuotientGroup.mk (h * c) : G ⧸ K) = q₀ := by
      apply QuotientGroup.eq.mpr
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hc_inv]
      exact Subgroup.mem_zpowers c
    have hq_h : (QuotientGroup.mk h : G ⧸ K) = q₀ := rfl
    rw [hy_coeff h, hy_coeff (h * c), hq_h, hq_c]
    rcases hcases with h1 | hc1
    · have hh : h = q₀.out := by rw [← mul_one q₀.out, ← h1, hn, mul_inv_cancel_left]
      have hhc : h * c ≠ q₀.out := fun hbad ↦ hc_ne <|
        mul_left_cancel (a := q₀.out) (b := c) (c := 1) (by simpa [hh] using hbad)
      have hA : (if h = q₀.out then x.coeff h else 0) = x.coeff h :=
        ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hh)
      have hB : (if h * c = q₀.out then x.coeff (h * c) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hbad ↦ False.elim (hhc hbad)
      rw [hA, hB, add_zero]
    · have hhc : h = q₀.out * c := by rw [← hc1, hn, mul_inv_cancel_left]
      have hh_ne : h ≠ q₀.out := fun hbad ↦ hc_ne <|
        (mul_left_cancel (a := q₀.out) (b := 1) (c := c) (by simpa [hbad] using hhc.symm)).symm
      have hhc_eq : h * c = q₀.out := by rw [hhc, mul_assoc, hc2, mul_one]
      have hA : (if h = q₀.out then x.coeff h else 0) = 0 :=
        ite_eq_right_iff.mpr fun hbad ↦ False.elim (hh_ne hbad)
      have hB : (if h * c = q₀.out then x.coeff (h * c) else 0) = x.coeff (h * c) :=
        ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hhc_eq)
      rw [hA, hB, zero_add, hhc_eq, hhc,
        ← show c * q₀.out = q₀.out * c from mul_comm _ _, hcoeff q₀.out]
  rw [hxy]
  exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton _))

section TwoMinus

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Complex conjugation is a nontrivial element of `Gal(H/F)`. -/
theorem cmConjAut_ne_one : cmConjAut F H ≠ 1 := by
  intro h
  obtain ⟨φ⟩ : Nonempty (H →+* ℂ) := inferInstance
  have hreal : (InfinitePlace.mk φ).IsReal := by
    rw [InfinitePlace.isReal_mk_iff]
    ext x
    have h1 := NumberField.IsCMField.complexEmbedding_complexConj H φ x
    change φ (cmConjAut F H x) = (starRingEnd ℂ) (φ x) at h1
    rw [h, AlgEquiv.one_apply] at h1
    exact h1.symm
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex _)) hreal

/-- Complex conjugation acts as `-1` on `ℤ_2[G]⁻`. -/
theorem algebraMap_cmConj_twoMinus :
    algebraMap (MonoidAlgebra ℤ (GalG F H)) (twoMinusGroupRing F H)
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
  change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom (GalG F H) (algebraMap ℤ ℤ_[2])
    (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ))) = -1
  rw [MonoidAlgebra.mapRingHom_single, map_one]
  let u : MonoidAlgebra ℤ_[2] (GalG F H) :=
    MonoidAlgebra.single (1 : GalG F H) (1 : ℤ_[2]) + MonoidAlgebra.single (cmConjAut F H) 1
  have hadd : Ideal.Quotient.mk (Ideal.span {u}) (MonoidAlgebra.single (1 : GalG F H) 1) +
      Ideal.Quotient.mk (Ideal.span {u}) (MonoidAlgebra.single (cmConjAut F H) 1) = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← MonoidAlgebra.one_def, map_one] at hadd
  exact eq_neg_of_add_eq_zero_right hadd

/-- `ℤ_2[G]⁻` is `ℤ`-torsion-free: nonzero natural numbers are non-zero-divisors. -/
theorem natCast_mem_nonZeroDivisors_twoMinus (n : ℕ) (hn : n ≠ 0) :
    (n : twoMinusGroupRing F H) ∈ nonZeroDivisors (twoMinusGroupRing F H) := by
  let G := GalG F H
  let c := cmConjAut F H
  let u : MonoidAlgebra ℤ_[2] G :=
    MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])
  let m : MonoidAlgebra ℤ_[2] G :=
    MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) - MonoidAlgebra.single c (1 : ℤ_[2])
  have hc2 : c * c = 1 := cmConjAut_mul_self F H
  have hm_mul : m * u = 0 := by
    have h : m * u = MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) -
        MonoidAlgebra.single (c * c) 1 := by
      simp only [m, u, mul_add, sub_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
      abel
    rw [h, hc2, sub_self]
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hn' : (n : twoMinusGroupRing F H) = Ideal.Quotient.mk (Ideal.span {u})
      (n : MonoidAlgebra ℤ_[2] G) := (map_natCast _ n).symm
  rw [hn', ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, ha⟩ := hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine mem_span_oneAdd_of_oneSub_mul_eq_zero c hc2 (cmConjAut_ne_one F H) y ?_
  have h1 : (n : MonoidAlgebra ℤ_[2] G) * (m * y) = 0 := by
    calc (n : MonoidAlgebra ℤ_[2] G) * (m * y) = m * (y * n) := by ring
      _ = m * (a * u) := by rw [ha]
      _ = a * (m * u) := by ring
      _ = 0 := by rw [hm_mul, mul_zero]
  change m * y = 0
  ext g : 2
  have h2 := congrArg (fun r : MonoidAlgebra ℤ_[2] G ↦ r.coeff g) h1
  simp only [MonoidAlgebra.natCast_def, MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul,
    MonoidAlgebra.coeff_zero] at h2
  rw [MonoidAlgebra.coeff_zero]
  exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- Residue fields of `ℤ_2[G]⁻` at minimal primes have characteristic zero. -/
theorem charZero_residueField_twoMinus (𝔭 : Ideal (twoMinusGroupRing F H)) [𝔭.IsPrime]
    (hmin : 𝔭 ∈ minimalPrimes (twoMinusGroupRing F H)) : CharZero 𝔭.ResidueField := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  by_contra hn0
  rw [← map_natCast (algebraMap (twoMinusGroupRing F H) 𝔭.ResidueField),
    Ideal.algebraMap_residueField_eq_zero] at hn
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hmin) hn
    (natCast_mem_nonZeroDivisors_twoMinus F H n hn0)

end TwoMinus

end Lib.BrumerStark.DyadicRW.UnitRankStalk
