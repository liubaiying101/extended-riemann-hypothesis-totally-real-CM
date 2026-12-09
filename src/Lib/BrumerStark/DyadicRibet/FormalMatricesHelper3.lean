module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper1
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper2
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper 3 for `FormalMatrices`: Coaction on `fA, fD, fB'`, Determinant Column Helpers, and `E(U, V)`

Establishes the explicit Borel coaction formulas for `hFA`, `hFD`, `hFB'`, vanishing of `hFB` on
`B₀`, determinant expansion lemmas for column sums, and the interpolating matrix `lemma77E` for
Lemma 7.7.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

section CoactionGenerators

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)
variable (R : Type) [CommRing R]

def uBorel : RationalGL2.OB R :=
  RationalGL2.borelEntry R 0 1 *
    ((RationalGL2.weightChar R 0 (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)

lemma borelEntry_zero_zero_mul_weight :
    RationalGL2.borelEntry R 0 0 *
      ((RationalGL2.weightChar R (-1) 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) = 1 := by
  rw [show RationalGL2.borelEntry R 0 0 =
      ((RationalGL2.weightChar R 1 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) by
    simp [RationalGL2.weightChar, RationalGL2.borelDiagGroupLike]]
  rw [← GroupLike.val_mul, ← RationalGL2.weightChar_add]
  simp [RationalGL2.weightChar_zero]

lemma borelEntry_one_one_mul_weight :
    RationalGL2.borelEntry R 1 1 *
      ((RationalGL2.weightChar R 0 (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) = 1 := by
  rw [show RationalGL2.borelEntry R 1 1 =
      ((RationalGL2.weightChar R 0 1 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) by
    simp [RationalGL2.weightChar, RationalGL2.borelDiagGroupLike]]
  rw [← GroupLike.val_mul, ← RationalGL2.weightChar_add]
  simp [RationalGL2.weightChar_zero]

lemma weightChar_neg_one_neg_one_split :
    ((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) =
      ((RationalGL2.weightChar R (-1) 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        ((RationalGL2.weightChar R 0 (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) := by
  rw [← GroupLike.val_mul, ← RationalGL2.weightChar_add]
  simp

lemma coactHom_fA [Algebra R R₀] (i : Fin sh.r) :
    coactHom sh R₀ R (hFA sh R₀ i) = hFA sh R₀ i ⊗ₜ[R] 1 - hFB sh R₀ i ⊗ₜ[R] uBorel R := by
  have h := congrFun (congrFun (isConjEquiv_fRho sh R₀ R i) 0) 0
  change coactHom sh R₀ R (hFA sh R₀ i) = _ at h
  rw [h]
  simp only [conjEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, conjMat, conjMatInv,
    Matrix.map_apply, Matrix.transpose_apply, borelMat, borelMatInv_eq,
    Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    RationalGL2.borelEntry_one_zero, neg_zero,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
    TensorProduct.tmul_zero, add_zero,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  change (hFA sh R₀ i ⊗ₜ[R] (RationalGL2.borelEntry R 0 0 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        RationalGL2.borelEntry R 1 1)) +
    hFB sh R₀ i ⊗ₜ[R] (RationalGL2.borelEntry R 0 0 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        -RationalGL2.borelEntry R 0 1))) =
    hFA sh R₀ i ⊗ₜ[R] 1 - hFB sh R₀ i ⊗ₜ[R] uBorel R
  have h1 : RationalGL2.borelEntry R 0 0 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        RationalGL2.borelEntry R 1 1) = 1 := by
    calc _ = (RationalGL2.borelEntry R 0 0 *
          ((RationalGL2.weightChar R (-1) 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)) *
          (RationalGL2.borelEntry R 1 1 *
          ((RationalGL2.weightChar R 0 (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)) := by
            rw [weightChar_neg_one_neg_one_split]; ring
      _ = 1 := by rw [borelEntry_zero_zero_mul_weight, borelEntry_one_one_mul_weight, mul_one]
  have h2 : RationalGL2.borelEntry R 0 0 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        -RationalGL2.borelEntry R 0 1) = -uBorel R := by
    calc _ = -(RationalGL2.borelEntry R 0 0 *
          ((RationalGL2.weightChar R (-1) 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)) *
          uBorel R := by
            rw [weightChar_neg_one_neg_one_split, uBorel]; ring
      _ = -uBorel R := by rw [borelEntry_zero_zero_mul_weight, neg_one_mul]
  rw [h1, h2, TensorProduct.tmul_neg, ← sub_eq_add_neg]

lemma coactHom_fD [Algebra R R₀] (i : Fin sh.r) :
    coactHom sh R₀ R (hFD sh R₀ i) = hFD sh R₀ i ⊗ₜ[R] 1 + hFB sh R₀ i ⊗ₜ[R] uBorel R := by
  have h := congrFun (congrFun (isConjEquiv_fRho sh R₀ R i) 1) 1
  change coactHom sh R₀ R (hFD sh R₀ i) = _ at h
  rw [h]
  simp only [conjEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, conjMat, conjMatInv,
    Matrix.map_apply, Matrix.transpose_apply, borelMat, borelMatInv_eq,
    Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    RationalGL2.borelEntry_one_zero, neg_zero, mul_zero,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
    TensorProduct.tmul_zero, zero_add, add_zero, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  change hFB sh R₀ i ⊗ₜ[R] (RationalGL2.borelEntry R 0 1 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        RationalGL2.borelEntry R 0 0)) +
    hFD sh R₀ i ⊗ₜ[R] (RationalGL2.borelEntry R 1 1 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        RationalGL2.borelEntry R 0 0)) =
    hFD sh R₀ i ⊗ₜ[R] 1 + hFB sh R₀ i ⊗ₜ[R] uBorel R
  have h1 : RationalGL2.borelEntry R 0 1 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        RationalGL2.borelEntry R 0 0) = uBorel R := by
    calc _ = (RationalGL2.borelEntry R 0 0 *
          ((RationalGL2.weightChar R (-1) 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)) *
          uBorel R := by
            rw [weightChar_neg_one_neg_one_split, uBorel]; ring
      _ = uBorel R := by rw [borelEntry_zero_zero_mul_weight, one_mul]
  have h2 : RationalGL2.borelEntry R 1 1 *
      (((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) *
        RationalGL2.borelEntry R 0 0) = 1 := by
    calc _ = (RationalGL2.borelEntry R 0 0 *
          ((RationalGL2.weightChar R (-1) 0 : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)) *
          (RationalGL2.borelEntry R 1 1 *
          ((RationalGL2.weightChar R 0 (-1) : GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R)) := by
            rw [weightChar_neg_one_neg_one_split]; ring
      _ = 1 := by rw [borelEntry_zero_zero_mul_weight, borelEntry_one_one_mul_weight, mul_one]
  rw [h1, h2, add_comm]

lemma coactHom_fB' [Algebra R R₀] (p : Σ v : Fin sh.s, Fin (sh.m v)) :
    coactHom sh R₀ R (hFB' sh R₀ x p) =
      hFB' sh R₀ x p ⊗ₜ[R] 1 + hFB sh R₀ (sh.colL p) ⊗ₜ[R] uBorel R := by
  rw [hFB', ringHom_map_sub (coactHom sh R₀ R), hFX, coactHom_ofR0, ← hFX, coactHom_fA]
  have hsub : hFX sh R₀ x p ⊗ₜ[R] (1 : RationalGL2.OB R) - hFA sh R₀ (sh.colL p) ⊗ₜ[R] 1 =
      (hFX sh R₀ x p - hFA sh R₀ (sh.colL p)) ⊗ₜ[R] 1 := (TensorProduct.sub_tmul _ _ _).symm
  calc
    hFX sh R₀ x p ⊗ₜ[R] (1 : RationalGL2.OB R) -
        (hFA sh R₀ (sh.colL p) ⊗ₜ[R] 1 - hFB sh R₀ (sh.colL p) ⊗ₜ[R] uBorel R)
      = (hFX sh R₀ x p ⊗ₜ[R] 1 - hFA sh R₀ (sh.colL p) ⊗ₜ[R] 1) +
          hFB sh R₀ (sh.colL p) ⊗ₜ[R] uBorel R := by abel
    _ = (hFX sh R₀ x p - hFA sh R₀ (sh.colL p)) ⊗ₜ[R] 1 +
          hFB sh R₀ (sh.colL p) ⊗ₜ[R] uBorel R := by rw [hsub]

lemma fB_eq_zero_of_mem_B0 {l : Fin sh.r} (hl : l ∈ sh.B0) : hFB sh R₀ l = 0 := by
  rw [hFB, RationalGL2.rPolyMk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l, hl, rfl⟩)

end CoactionGenerators

section DetColumnHelpers

lemma det_updateCol_add_sum {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (M : Matrix n n α) (c₀ : n) {ι : Type*} (s : Finset ι) (f : ι → α) (g : ι → n)
    (hne : ∀ i ∈ s, g i ≠ c₀) :
    (M.updateCol c₀ (fun r ↦ M r c₀ + ∑ i ∈ s, f i * M r (g i))).det = M.det := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.updateCol_eq_self]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_ne : g a ≠ c₀ := hne a (Finset.mem_insert_self a s)
    have heq : (fun r ↦ M r c₀ + (f a * M r (g a) + ∑ i ∈ s, f i * M r (g i))) =
        (fun r ↦ M r c₀ + ∑ i ∈ s, f i * M r (g i)) + (f a • fun r ↦ M r (g a)) := by
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hzero : (M.updateCol c₀ (fun r ↦ M r (g a))).det = 0 :=
      Matrix.det_zero_of_column_eq ha_ne.symm (fun r ↦ by simp [ha_ne])
    rw [heq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hzero, mul_zero, add_zero]
    exact ih fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)

lemma det_updateCol_finset_sum {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (M : Matrix n n α) (c₀ : n) {ι : Type*} (s : Finset ι) (f : ι → n → α) :
    (M.updateCol c₀ (∑ i ∈ s, f i)).det = ∑ i ∈ s, (M.updateCol c₀ (f i)).det := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero c₀ fun _ ↦ by simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Matrix.det_updateCol_add, ih]

end DetColumnHelpers

section Lemma77Interp

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)
variable {S : Type} [CommRing S] (π₁ π₂ : hRPoly sh R₀ →+* S)

/-- Interpolating matrix `E(U, V)` between `D₁ = π₁(D'_form)` and `D₂ = π₂(D'_form)`. -/
def lemma77E (U : Fin (sh.k + sh.s) → Bool) (V : Fin sh.s → Bool) :
    Matrix sh.ColIdx sh.ColIdx S :=
  Matrix.of fun rIdx cIdx ↦
    let D₁ := (hMatD'Form sh R₀ nu coeff x).map π₁
    let D₂ := (hMatD'Form sh R₀ nu coeff x).map π₂
    match sh.rowColEquiv.symm rIdx with
    | Sum.inl u0 =>
      match cIdx with
      | Sum.inl l => if U u0 then D₂ rIdx (Sum.inl l) else D₁ rIdx (Sum.inl l)
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl _) => D₁ rIdx cIdx
    | Sum.inr (Sum.inr _) =>
      match cIdx with
      | Sum.inl _ => D₁ rIdx cIdx
      | Sum.inr v => if V v then D₂ rIdx (Sum.inr v) else D₁ rIdx (Sum.inr v)

lemma lemma77_hD_eq (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c)) :
    (hMatDForm sh R₀ nu coeff).map π₂ = (hMatDForm sh R₀ nu coeff).map π₁ := by
  ext rIdx cIdx
  simp only [Matrix.map_apply, hMatDForm, Matrix.of_apply]
  cases hrc : sh.rowColEquiv.symm rIdx with
  | inl u0 =>
    cases cIdx with
    | inl l => exact hπ_ofR0 _
    | inr _ => simp [map_zero]
  | inr y =>
    cases y with
    | inl τ =>
      cases cIdx with
      | inl l => dsimp only; split_ifs <;> simp [map_one, map_zero]
      | inr _ => simp [map_zero]
    | inr p =>
      cases cIdx with
      | inl l => dsimp only; split_ifs <;> simp [map_one, map_zero]
      | inr v =>
        dsimp only
        split_ifs
        · exact hπ_ofR0 _
        · simp [map_zero]

lemma lemma77_hE_ff :
    lemma77E sh R₀ nu coeff x π₁ π₂ (fun _ ↦ false) (fun _ ↦ false) =
      (hMatD'Form sh R₀ nu coeff x).map π₁ := by
  ext rIdx cIdx
  dsimp [lemma77E]
  cases hrc : sh.rowColEquiv.symm rIdx with
  | inl u0 =>
    cases cIdx with
    | inl l => rfl
    | inr v =>
      change 0 = π₁ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inr v))
      simp [hMatD'Form, hrc, map_zero]
  | inr y => cases y <;> cases cIdx <;> rfl

lemma lemma77_hE_tt :
    lemma77E sh R₀ nu coeff x π₁ π₂ (fun _ ↦ true) (fun _ ↦ true) =
      (hMatD'Form sh R₀ nu coeff x).map π₂ := by
  ext rIdx cIdx
  dsimp [lemma77E]
  cases hrc : sh.rowColEquiv.symm rIdx with
  | inl u0 =>
    cases cIdx with
    | inl l => rfl
    | inr v =>
      change 0 = π₂ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inr v))
      simp [hMatD'Form, hrc, map_zero]
  | inr y =>
    cases y with
    | inl τ =>
      cases cIdx with
      | inl l =>
        change π₁ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inl l)) =
          π₂ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inl l))
        simp only [hMatD'Form, Matrix.of_apply, hrc]
        split_ifs <;> simp [map_one, map_zero]
      | inr v =>
        change π₁ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inr v)) =
          π₂ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inr v))
        simp [hMatD'Form, hrc, map_zero]
    | inr p =>
      cases cIdx with
      | inl l =>
        change π₁ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inl l)) =
          π₂ (hMatD'Form sh R₀ nu coeff x rIdx (Sum.inl l))
        simp only [hMatD'Form, Matrix.of_apply, hrc]
        split_ifs <;> simp [map_one, map_zero]
      | inr v => rfl

end Lemma77Interp

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
