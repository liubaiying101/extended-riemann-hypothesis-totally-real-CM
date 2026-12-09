module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Bound
import Mathlib.Tactic.TypeStar

/-!
# `E_8` Lattice, Quadratic Form, and Real Cholesky Factor

Defines the `8 × 8` Gram matrix `G_E8` of the `E_8` root lattice, its inverse `G_E8_inv`, the
integral quadratic form `Q_E8` and bilinear form `B_E8`, positive definiteness over `ℝ`, and the
real Cholesky factor `A_E8` satisfying `A_E8ᵀ * A_E8 = G_E8` and `A_E8.det = 1`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.HilbertModularForms.Silliman.Theta

/-- Edges of the `E_8` Dynkin diagram: path `0-1-2-3-4-5-6` with branch `2-7`. -/
def e8Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]

/-- Explicit `8 × 8` Gram matrix of the `E_8` root lattice. -/
def G_E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if (i, j) ∈ e8Edges ∨ (j, i) ∈ e8Edges then -1
    else 0

theorem G_E8_isSymm : G_E8.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem G_E8_even_diag (i : Fin 8) : Even (G_E8 i i) := by
  fin_cases i <;> exact ⟨1, rfl⟩

/-- Explicit integer inverse of `G_E8`. -/
def G_E8_inv : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![ ![ 4,  7, 10,  8,  6,  4,  2,  5],
       ![ 7, 14, 20, 16, 12,  8,  4, 10],
       ![10, 20, 30, 24, 18, 12,  6, 15],
       ![ 8, 16, 24, 20, 15, 10,  5, 12],
       ![ 6, 12, 18, 15, 12,  8,  4,  9],
       ![ 4,  8, 12, 10,  8,  6,  3,  6],
       ![ 2,  4,  6,  5,  4,  3,  2,  3],
       ![ 5, 10, 15, 12,  9,  6,  3,  8] ]

theorem G_E8_mul_inv : G_E8 * G_E8_inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem G_E8_inv_mul : G_E8_inv * G_E8 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Permutation `[0, 1, 7, 6, 5, 4, 3, 2]` giving a clean `L D Lᵀ` factorization of `G_E8`. -/
def e8Perm : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 7, 6, 5, 4, 3, 2]
  invFun := ![0, 1, 7, 6, 5, 4, 3, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Lower-triangular factor in `G_E8.reindex = L_E8 * D_E8 * L_E8ᵀ`. -/
def L_E8 : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of
    ![ ![1, 0, 0, 0, 0, 0, 0, 0],
       ![-1/2, 1, 0, 0, 0, 0, 0, 0],
       ![0, 0, 1, 0, 0, 0, 0, 0],
       ![0, 0, 0, 1, 0, 0, 0, 0],
       ![0, 0, 0, -1/2, 1, 0, 0, 0],
       ![0, 0, 0, 0, -2/3, 1, 0, 0],
       ![0, 0, 0, 0, 0, -3/4, 1, 0],
       ![0, -2/3, -1/2, 0, 0, 0, -4/5, 1] ]

/-- Diagonal entries of `D_E8`. -/
def D_E8_diag : Fin 8 → ℚ := ![2, 3/2, 2, 2, 3/2, 4/3, 5/4, 1/30]

/-- Diagonal factor in `G_E8.reindex = L_E8 * D_E8 * L_E8ᵀ`. -/
def D_E8 : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.diagonal D_E8_diag

private theorem L_E8_det : L_E8.det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · simp [L_E8, Fin.prod_univ_eight]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [L_E8]

private theorem D_E8_det : D_E8.det = 1 := by
  simp [D_E8, D_E8_diag, Matrix.det_diagonal, Fin.prod_univ_eight]; norm_num

private theorem G_E8_ldlt :
    (G_E8.map (Int.castRingHom ℚ)).reindex e8Perm.symm e8Perm.symm = L_E8 * D_E8 * L_E8ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G_E8, e8Edges, e8Perm, L_E8, D_E8, D_E8_diag, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Matrix.diagonal_apply, Fin.sum_univ_eight] <;>
    norm_num

theorem G_E8_det : G_E8.det = 1 := by
  apply Int.cast_injective (α := ℚ)
  change (Int.castRingHom ℚ) G_E8.det = 1
  rw [RingHom.map_det (Int.castRingHom ℚ) G_E8]
  change (G_E8.map (Int.castRingHom ℚ)).det = 1
  rw [← Matrix.det_reindex_self e8Perm.symm (G_E8.map (Int.castRingHom ℚ)),
    G_E8_ldlt, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, L_E8_det, D_E8_det]
  norm_num

/-- Real factor `A_E8` satisfying `A_E8ᵀ * A_E8 = G_E8` and `A_E8.det = 1`. -/
def A_E8 : Matrix (Fin 8) (Fin 8) ℝ :=
  ((L_E8.map (Rat.castHom ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (D_E8_diag i)))ᵀ).reindex
    e8Perm e8Perm

theorem A_E8_transpose_mul : A_E8ᵀ * A_E8 = G_E8.map (Int.castRingHom ℝ) := by
  let Dsqrt : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (D_E8_diag i))
  have hD_nonneg : ∀ i : Fin 8, 0 ≤ (D_E8_diag i : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [D_E8_diag]
  have hD : Dsqrt * Dsqrtᵀ = D_E8.map (Rat.castHom ℝ) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D_E8, Real.mul_self_sqrt (hD_nonneg i)]
    · simp [D_E8, hij]
  have hG : (L_E8.map (Rat.castHom ℝ) * Dsqrt) * (L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ =
      (G_E8.map (Int.castRingHom ℝ)).reindex e8Perm.symm e8Perm.symm := by
    rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc (L_E8.map _), hD]
    have hq := congrArg (Matrix.map · (Rat.castHom ℝ)) G_E8_ldlt
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at hq
    rw [← hq]
    ext i j
    simp [Matrix.reindex_apply]
  have hreindex : ((L_E8.map (Rat.castHom ℝ) * Dsqrt) * (L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ).reindex
      e8Perm e8Perm = G_E8.map (Int.castRingHom ℝ) := by
    rw [hG]; ext i j; simp [Matrix.reindex_apply]
  change ((L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ.submatrix e8Perm.symm e8Perm.symm)ᵀ *
      ((L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ.submatrix e8Perm.symm e8Perm.symm) = _
  have hsub : ((L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ.submatrix e8Perm.symm e8Perm.symm)ᵀ *
      ((L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ.submatrix e8Perm.symm e8Perm.symm) =
      ((L_E8.map (Rat.castHom ℝ) * Dsqrt) * (L_E8.map (Rat.castHom ℝ) * Dsqrt)ᵀ).reindex
        e8Perm e8Perm := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply]
    exact e8Perm.symm.sum_comp (fun k ↦
      (∑ l : Fin 8, (L_E8 (e8Perm.symm i) l : ℝ) * Dsqrt l k) *
        (∑ l : Fin 8, Dsqrt l k * (L_E8 (e8Perm.symm j) l : ℝ)))
  rw [hsub]
  exact hreindex

theorem A_E8_det : A_E8.det = 1 := by
  let Dsqrt : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (D_E8_diag i))
  have hD_nonneg : ∀ i : Fin 8, 0 ≤ (D_E8_diag i : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [D_E8_diag]
  have hD : Dsqrt.det = 1 := by
    rw [Matrix.det_diagonal]
    have hnn : 0 ≤ ∏ i : Fin 8, Real.sqrt (D_E8_diag i) :=
      Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
    have hsq : (∏ i : Fin 8, Real.sqrt (D_E8_diag i)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      have hp : (∏ i : Fin 8, (Real.sqrt (D_E8_diag i)) ^ 2) = ∏ i : Fin 8, (D_E8_diag i : ℝ) :=
        Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hD_nonneg i)
      rw [hp]; simp [D_E8_diag, Fin.prod_univ_eight]; norm_num
    nlinarith
  have hL : (L_E8.map (Rat.castHom ℝ)).det = 1 := by
    change ((Rat.castHom ℝ).mapMatrix L_E8).det = 1
    rw [← RingHom.map_det, L_E8_det, map_one]
  rw [A_E8, Matrix.det_reindex_self, Matrix.det_transpose, Matrix.det_mul, hL, hD, mul_one]

/-- The integral quadratic form `Q_E8(x) = \frac{1}{2} x^T G_{E_8} x`, defined without division by `2`. -/
def Q_E8 {A : Type*} [CommRing A] (x : Fin 8 → A) : A :=
  (∑ i : Fin 8, x i ^ 2) -
    (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 2 * x 7)

/-- The bilinear form `B_E8(x, y) = x^T G_{E_8} y` attached to `Q_E8`. -/
def B_E8 {A : Type*} [CommRing A] (x y : Fin 8 → A) : A :=
  ∑ i : Fin 8, ∑ j : Fin 8, (G_E8 i j : A) * x i * y j

theorem B_E8_symm {A : Type*} [CommRing A] (x y : Fin 8 → A) : B_E8 x y = B_E8 y x := by
  dsimp [B_E8]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : G_E8 j i = G_E8 i j := by simpa using congrFun (congrFun G_E8_isSymm i) j
  rw [hs]; ring

theorem B_E8_eq_dot {A : Type*} [CommRing A] (x y : Fin 8 → A) :
    B_E8 x y = dotProduct x ((G_E8.map (Int.castRingHom A)).mulVec y) := by
  simp only [B_E8, dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem Q_E8_add {A : Type*} [CommRing A] (x y : Fin 8 → A) :
    Q_E8 (x + y) = Q_E8 x + Q_E8 y + B_E8 x y := by
  simp only [Q_E8, B_E8, Pi.add_apply, G_E8, e8Edges, Fin.sum_univ_eight, Matrix.of_apply]
  norm_num; ring

theorem Q_E8_smul {A : Type*} [CommRing A] (c : A) (x : Fin 8 → A) :
    Q_E8 (c • x) = c ^ 2 * Q_E8 x := by
  simp only [Q_E8, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring

theorem two_mul_Q_E8 {A : Type*} [CommRing A] (x : Fin 8 → A) : 2 * Q_E8 x = B_E8 x x := by
  simp only [Q_E8, B_E8, G_E8, e8Edges, Fin.sum_univ_eight, Matrix.of_apply]; norm_num; ring

theorem B_E8_add_left {A : Type*} [CommRing A] (x₁ x₂ y : Fin 8 → A) :
    B_E8 (x₁ + x₂) y = B_E8 x₁ y + B_E8 x₂ y := by
  simp only [B_E8, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem B_E8_add_right {A : Type*} [CommRing A] (x y₁ y₂ : Fin 8 → A) :
    B_E8 x (y₁ + y₂) = B_E8 x y₁ + B_E8 x y₂ := by
  simp only [B_E8, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem B_E8_smul_left {A : Type*} [CommRing A] (c : A) (x y : Fin 8 → A) :
    B_E8 (c • x) y = c * B_E8 x y := by
  simp only [B_E8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem B_E8_smul_right {A : Type*} [CommRing A] (c : A) (x y : Fin 8 → A) :
    B_E8 x (c • y) = c * B_E8 x y := by
  rw [B_E8_symm, B_E8_smul_left, B_E8_symm]

theorem B_E8_real_eq_dot_A_E8 (x y : Fin 8 → ℝ) :
    B_E8 x y = dotProduct (A_E8.mulVec x) (A_E8.mulVec y) := by
  rw [B_E8_eq_dot, ← A_E8_transpose_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Completing-the-squares identity over `ℝ` proving `Q_E8` is positive definite. -/
theorem Q_E8_sum_of_squares (x : Fin 8 → ℝ) :
    Q_E8 x =
      (x 0 - x 1 / 2) ^ 2 + (3 / 4 : ℝ) * (x 1 - 2 * x 2 / 3) ^ 2 + (x 7 - x 2 / 2) ^ 2 +
      (x 6 - x 5 / 2) ^ 2 + (3 / 4 : ℝ) * (x 5 - 2 * x 4 / 3) ^ 2 +
      (2 / 3 : ℝ) * (x 4 - 3 * x 3 / 4) ^ 2 + (5 / 8 : ℝ) * (x 3 - 4 * x 2 / 5) ^ 2 +
      (1 / 60 : ℝ) * (x 2) ^ 2 := by
  simp only [Q_E8, Fin.sum_univ_eight]; ring

theorem Q_E8_nonneg (x : Fin 8 → ℝ) : 0 ≤ Q_E8 x := by
  rw [Q_E8_sum_of_squares]; positivity

theorem Q_E8_eq_zero_iff (x : Fin 8 → ℝ) : Q_E8 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hdot : dotProduct (A_E8.mulVec x) (A_E8.mulVec x) = 0 := by
      rw [← B_E8_real_eq_dot_A_E8, ← two_mul_Q_E8, h, mul_zero]
    have hAx : A_E8.mulVec x = 0 := by
      ext i
      have hmul : (A_E8.mulVec x i) * (A_E8.mulVec x i) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg _) |>.mp hdot i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hmul
    have hunit : IsUnit A_E8.det := isUnit_iff_ne_zero.mpr (by rw [A_E8_det]; exact one_ne_zero)
    have hx := congrArg (A_E8⁻¹.mulVec) hAx
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hx
  · rintro rfl; simp [Q_E8]

end Lib.HilbertModularForms.Silliman.Theta
