module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TensorProduct.Free
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.TypeStar

/-!
# Tensor Powers of `New.LineBundle` and Characteristic Polynomial Helpers

Defines `lineBundlePow L k` as the `k`-th tensor power of a `New.LineBundle`, proves compatibility
with pullback, sections, `picClass`, and `lineBundleToClass`, and provides characteristic polynomial
helpers for `Algebra.lmul` and products of linear factors.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open New New.LineBundle
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section LineBundlePow

variable {X Y : Scheme.{0}} {ι : Type}

/-- The `k`-th tensor power of a `New.LineBundle` on `X`, with the same open cover `L.opens` and
transition functions `(L.transition i j) ^ k`. -/
@[simps]
def lineBundlePow (L : New.LineBundle X ι) (k : ℕ) : New.LineBundle X ι where
  opens := L.opens
  transition i j := L.transition i j ^ k
  cover := L.cover
  regular i j A B φ t ht := by
    simp only [Pi.pow_apply, map_pow]
    rw [L.regular i j φ t ht]
  transition_self i A t hi := by
    simp only [Pi.pow_apply, L.transition_self i A t hi, one_pow]
  transition_trans i j l A t hi hj hl := by
    simp only [Pi.pow_apply, ← mul_pow, L.transition_trans i j l A t hi hj hl]

theorem lineBundlePow_pull (L : New.LineBundle X ι) (p : Y ⟶ X) (k : ℕ) :
    (lineBundlePow L k).pull p = lineBundlePow (L.pull p) k := by
  ext <;> simp [New.PointFn.pull]

theorem isSection_pow {L : New.LineBundle X ι} {s : ι → New.PointFn X} (hs : L.IsSection s)
    (k : ℕ) : (lineBundlePow L k).IsSection (fun i ↦ s i ^ k) := by
  refine ⟨fun i A B φ t ht ↦ ?_, fun i j A t hi hj ↦ ?_⟩
  · change (s i ^ k) B (Spec.map φ ≫ t) = φ ((s i ^ k) A t)
    simp only [Pi.pow_apply, map_pow]
    rw [hs.1 i φ t ht]
  · simp only [Pi.pow_apply, lineBundlePow_transition]
    rw [hs.2 i j A t hi hj, mul_pow]

theorem lineBundlePow_picClass (L : New.LineBundle X ι) (k : ℕ) :
    (lineBundlePow L k).picClass = k • L.picClass := by
  induction k with
  | zero =>
    rw [zero_smul, ← New.LineBundle.picClass_one, New.LineBundle.picClass_eq_iff]
    refine ⟨fun _ ↦ 1, ⟨fun _ _ _ _ _ _ ↦ by simp, ?_⟩, fun _ _ _ _ ↦ isUnit_one⟩
    intro _ _ _ _ _ _
    simp
  | succ k ih =>
    rw [succ_nsmul, ← ih, ← New.LineBundle.picClass_mul, New.LineBundle.picClass_eq_iff]
    let u : ι × (ι × ι) → New.PointFn X := fun p ↦ L.transition p.1 p.2.1 ^ k * L.transition p.1 p.2.2
    refine ⟨u, ⟨fun ⟨a, b, c⟩ A B φ t ht ↦ ?_, fun ⟨a, b, c⟩ ⟨a', b', c'⟩ A t hp hq ↦ ?_⟩, ?_⟩
    · obtain ⟨ha, hb, hc⟩ : New.LandsIn t (L.opens a) ∧ New.LandsIn t (L.opens b) ∧
          New.LandsIn t (L.opens c) := by simpa [New.landsIn_inf] using ht
      simp only [u, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow]
      rw [L.regular a b φ t (New.landsIn_inf.2 ⟨ha, hb⟩),
        L.regular a c φ t (New.landsIn_inf.2 ⟨ha, hc⟩)]
    · obtain ⟨ha, hb, hc⟩ : New.LandsIn t (L.opens a) ∧ New.LandsIn t (L.opens b) ∧
          New.LandsIn t (L.opens c) := by simpa [New.landsIn_inf] using hp
      obtain ⟨ha', hb', hc'⟩ : New.LandsIn t (L.opens a') ∧ New.LandsIn t (L.opens b') ∧
          New.LandsIn t (L.opens c') := by simpa [New.landsIn_inf] using hq
      simp only [u, LineBundle.mul_transition, LineBundle.inv_transition, lineBundlePow_transition,
        Pi.mul_apply, Pi.pow_apply]
      have h1 : L.transition a a' A t * L.transition a' b' A t * L.transition b' b A t =
          L.transition a b A t := by
        rw [L.transition_trans a a' b' A t ha ha' hb', L.transition_trans a b' b A t ha hb' hb]
      have h2 : L.transition a a' A t * L.transition a' c' A t * L.transition c' c A t =
          L.transition a c A t := by
        rw [L.transition_trans a a' c' A t ha ha' hc', L.transition_trans a c' c A t ha hc' hc]
      rw [← h1, ← h2]
      ring
    · rintro ⟨a, b, c⟩ A t ht
      obtain ⟨ha, hb, hc⟩ : New.LandsIn t (L.opens a) ∧ New.LandsIn t (L.opens b) ∧
          New.LandsIn t (L.opens c) := by simpa [New.landsIn_inf] using ht
      exact ((L.isUnit_transition ha hb).pow k).mul (L.isUnit_transition ha hc)

theorem lineBundleToClass_lineBundlePow (L : New.LineBundle X ι) (k : ℕ) :
    lineBundleToClass (lineBundlePow L k) = lineBundleToClass L ^ k := by
  rw [← newPicToLineBundleClass_picClass, lineBundlePow_picClass,
    newPicToLineBundleClass_nsmul, newPicToLineBundleClass_picClass]

end LineBundlePow

section CharpolyHelpers

theorem algEquiv_lmul_charpoly {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Free R A] [Module.Finite R A]
    [Module.Free R B] [Module.Finite R B] (e : A ≃ₐ[R] B) (a : A) :
    (Algebra.lmul R B (e a)).charpoly = (Algebra.lmul R A a).charpoly := by
  have hconj : e.toLinearEquiv.conj (Algebra.lmul R A a) = Algebra.lmul R B (e a) := by
    ext b
    simp [LinearEquiv.conj_apply]
  rw [← hconj, LinearEquiv.charpoly_conj]

theorem lmul_baseChange_charpoly {R R' A : Type*} [CommRing R] [CommRing R'] [CommRing A]
    [Algebra R R'] [Algebra R A] [Module.Free R A] [Module.Finite R A] (a : A) :
    (Algebra.lmul R' (R' ⊗[R] A) ((1 : R') ⊗ₜ[R] a)).charpoly =
      (Algebra.lmul R A a).charpoly.map (algebraMap R R') := by
  have hbc : Algebra.lmul R' (R' ⊗[R] A) ((1 : R') ⊗ₜ[R] a) = (Algebra.lmul R A a).baseChange R' := by
    ext x
    simp [LinearMap.baseChange_tmul]
  rw [hbc, LinearMap.charpoly_baseChange]

theorem charpoly_lmul_pi {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (v : ι → K) :
    (Algebra.lmul K (ι → K) v).charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (v i)) := by
  let b := Pi.basisFun K ι
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul K (ι → K) v) b]
  have hm : LinearMap.toMatrix b b (Algebra.lmul K (ι → K) v) = Matrix.diagonal v := by
    ext i j
    simp [b, Pi.single_apply, Matrix.diagonal_apply]
  rw [hm, Matrix.charpoly_diagonal]

private theorem prod_X_sub_C_mul_const_coeff {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (v : ι → R) (u : R) :
    ∀ k ≤ s.card,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (v i * u))).coeff (s.card - k) =
        u ^ k * (∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))).coeff (s.card - k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  | @insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    set Pu := ∏ i ∈ s, (Polynomial.X - Polynomial.C (v i * u))
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))
    have hdeg (f : ι → R) : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree ≤ s.card := by
      refine (Polynomial.natDegree_prod_le s _).trans ?_
      simpa using Finset.sum_le_card_nsmul s _ 1 fun i _ ↦ Polynomial.natDegree_X_sub_C_le (f i)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.sub_zero, pow_zero, one_mul, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have h1 : Pu.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt (Nat.lt_succ_self _))
      have h2 : P.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt (Nat.lt_succ_self _))
      rw [h1, h2, mul_zero, mul_zero, sub_zero, sub_zero]
      simpa using ih 0 (Nat.zero_le _)
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hk' : k' ≤ s.card := Nat.le_of_succ_le_succ hk
      rcases eq_or_lt_of_le hk' with rfl | hk_lt
      · simp only [Nat.sub_self, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub, mul_neg]
        have ih0 := ih s.card le_rfl
        rw [Nat.sub_self] at ih0
        rw [ih0, pow_succ]
        ring
      · have hk_le : k' + 1 ≤ s.card := hk_lt
        have hsub1 : s.card + 1 - (k' + 1) = (s.card - (k' + 1)) + 1 := by omega
        have hsub2 : s.card - (k' + 1) + 1 = s.card - k' := by omega
        rw [hsub1, sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hsub2]
        rw [ih (k' + 1) hk_le, ih k' hk']
        rw [pow_succ']
        ring

theorem prod_X_sub_C_div_const_coeff {K ι : Type*} [Field K] [Fintype ι] (v : ι → K) {c : K}
    (hc : c ≠ 0) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (v i / c))).coeff (Fintype.card ι - k) =
      (∏ i : ι, (Polynomial.X - Polynomial.C (v i))).coeff (Fintype.card ι - k) / c ^ k := by
  have _ := hc
  have h := prod_X_sub_C_mul_const_coeff Finset.univ v c⁻¹ k (by simpa using hk)
  simpa [div_eq_mul_inv, inv_pow, mul_comm] using h

end CharpolyHelpers

end Lib.HilbertModularForms.Geometry.Engine
