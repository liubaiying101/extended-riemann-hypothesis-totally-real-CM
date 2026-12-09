module

public import Lib.HilbertModularForms.Silliman.Theta.E8Basic
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Universal `E_8 ≅ H^4` Splitting over `ℤ[ω]` (`ω² - ω + 2 = 0`)

Defines the hyperbolic Gram matrix `H4_mat`, the explicit ring `ZOmega` (`ℤ[ω]`), and the
change-of-basis matrix `U_E8 ω` splitting `E_8` into `H^4` over any commutative ring `A`
with `ω² - ω + 2 = 0` (including dyadic rings and characteristic `2`).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.HilbertModularForms.Silliman.Theta

/-- Gram matrix of the split hyperbolic lattice `H^4`. -/
def H4_mat (A : Type*) [CommRing A] : Matrix (Fin 8) (Fin 8) A :=
  Matrix.of fun i j ↦ if (i.1 + 4 = j.1) ∨ (j.1 + 4 = i.1) then 1 else 0

/-- Explicit quadratic ring `ℤ[ω]` (`ω² - ω + 2 = 0`), represented concretely as `ℤ × ℤ`. -/
@[ext]
structure ZOmega where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace ZOmega

instance : Zero ZOmega := ⟨⟨0, 0⟩⟩
instance : One ZOmega := ⟨⟨1, 0⟩⟩
instance : Add ZOmega := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg ZOmega := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance : Sub ZOmega := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul ZOmega := ⟨fun x y ↦
  ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] theorem zero_re : (0 : ZOmega).re = 0 := rfl
@[simp] theorem zero_im : (0 : ZOmega).im = 0 := rfl
@[simp] theorem one_re : (1 : ZOmega).re = 1 := rfl
@[simp] theorem one_im : (1 : ZOmega).im = 0 := rfl
@[simp] theorem add_re (x y : ZOmega) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : ZOmega) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : ZOmega) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : ZOmega) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : ZOmega) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ZOmega) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : ZOmega) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] theorem mul_im (x y : ZOmega) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : SMul ℕ ZOmega := ⟨fun n x ↦ ⟨n * x.re, n * x.im⟩⟩
instance : SMul ℤ ZOmega := ⟨fun n x ↦ ⟨n * x.re, n * x.im⟩⟩

@[simp] theorem nsmul_re (n : ℕ) (x : ZOmega) : (n • x).re = n * x.re := rfl
@[simp] theorem nsmul_im (n : ℕ) (x : ZOmega) : (n • x).im = n * x.im := rfl
@[simp] theorem zsmul_re (n : ℤ) (x : ZOmega) : (n • x).re = n * x.re := rfl
@[simp] theorem zsmul_im (n : ℤ) (x : ZOmega) : (n • x).im = n * x.im := rfl

instance : AddCommGroup ZOmega where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : CommRing ZOmega where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n, 0⟩ : ZOmega) = -(⟨↑(n + 1), 0⟩ : ZOmega)
    ext <;> simp [Int.negSucc_eq]

def omega : ZOmega := ⟨0, 1⟩

/-- Universal ring homomorphism `ℤ[ω] →+* A` induced by any `ω : A` with `ω² - ω + 2 = 0`. -/
def toRingHom {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) : ZOmega →+* A where
  toFun x := (x.re : A) + (x.im : A) * ω
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add]
    linear_combination -(x.im : A) * (y.im : A) * hω
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, Int.cast_add]; ring

@[simp]
theorem toRingHom_omega {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) :
    toRingHom ω hω omega = ω := by simp [toRingHom, omega]

end ZOmega

/-- Explicit `8 × 8` change-of-basis matrix over any commutative ring `A` with parameter `ω : A`. -/
def U_E8 {A : Type*} [CommRing A] (ω : A) : Matrix (Fin 8) (Fin 8) A :=
  (Matrix.of
    ![ ![ω, 1, 0, 1, 0, 0, 0, 0],
       ![-ω - 1, ω - 2, 0, -2, -1, 0, 0, 0],
       ![-ω - 2, 2*ω - 2, 1, ω - 3, ω - 2, ω - 1, ω, 0],
       ![ω + 1, 4 - 2*ω, 2 - 2*ω, 4 - ω, 3 - ω, 2 - ω, 1 - ω, 1 - ω],
       ![-ω, -1, 0, -1, -1, 0, 0, 0],
       ![1, 1 - ω, 0, 1, 1, 1, 0, 0],
       ![ω + 2, 2 - 2*ω, -1, 3 - ω, 2 - ω, 1 - ω, -ω, -1],
       ![ω + 5, 2 - ω, 4*ω, 5, 3, 1, -1, 2*ω] ])ᵀ

/-- Explicit inverse of `U_E8 ω` (`H4_mat A * (U_E8 ω)ᵀ * G_E8`). -/
def U_E8_inv {A : Type*} [CommRing A] (ω : A) : Matrix (Fin 8) (Fin 8) A :=
  H4_mat A * (U_E8 ω)ᵀ * G_E8.map (Int.castRingHom A)

private theorem U_E8_ZOmega_gram :
    (U_E8 ZOmega.omega)ᵀ * G_E8.map (Int.castRingHom ZOmega) * (U_E8 ZOmega.omega) = H4_mat ZOmega := by
  decide

private theorem U_E8_ZOmega_mul_inv : U_E8 ZOmega.omega * U_E8_inv ZOmega.omega = 1 := by decide
private theorem U_E8_ZOmega_inv_mul : U_E8_inv ZOmega.omega * U_E8 ZOmega.omega = 1 := by decide

private theorem U_E8_map {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) :
    U_E8 ω = (U_E8 ZOmega.omega).map (ZOmega.toRingHom ω hω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U_E8, Matrix.transpose_apply, Matrix.map_apply] <;> simp [map_ofNat]

private theorem U_E8_inv_map {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) :
    U_E8_inv ω = (U_E8_inv ZOmega.omega).map (ZOmega.toRingHom ω hω) := by
  simp only [U_E8_inv, U_E8_map ω hω, Matrix.map_mul, Matrix.transpose_map, Matrix.map_map]
  congr 1
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [H4_mat]
  · ext i j; simp

theorem U_E8_gram {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) :
    (U_E8 ω)ᵀ * G_E8.map (Int.castRingHom A) * (U_E8 ω) = H4_mat A := by
  rw [U_E8_map ω hω]
  have h1 := congrArg (Matrix.map · (ZOmega.toRingHom ω hω)) U_E8_ZOmega_gram
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map] at h1
  convert h1 using 2
  · congr 1; ext i j; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H4_mat]

theorem U_E8_mul_inv {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) :
    U_E8 ω * U_E8_inv ω = 1 := by
  rw [U_E8_map ω hω, U_E8_inv_map ω hω, ← Matrix.map_mul, U_E8_ZOmega_mul_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem U_E8_inv_mul {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) :
    U_E8_inv ω * U_E8 ω = 1 := by
  rw [U_E8_map ω hω, U_E8_inv_map ω hω, ← Matrix.map_mul, U_E8_ZOmega_inv_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem Q_E8_sum {A : Type*} [CommRing A] (s : Finset (Fin 8)) (x : Fin 8 → A) (v : Fin 8 → Fin 8 → A) :
    Q_E8 (∑ j ∈ s, x j • v j) =
      ∑ j ∈ s, (x j) ^ 2 * Q_E8 (v j) +
        ∑ j ∈ s, ∑ k ∈ s, if j < k then x j * x k * B_E8 (v j) (v k) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q_E8]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Q_E8_add, Q_E8_smul, ih, Finset.sum_insert ha]
    have hcross : B_E8 (x a • v a) (∑ j ∈ s, x j • v j) =
        ∑ j ∈ s, x a * x j * B_E8 (v a) (v j) := by
      simp_rw [B_E8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc ∑ i : Fin 8, ∑ l : Fin 8, ∑ j ∈ s, (G_E8 i l : A) * (x a * v a i) * (x j * v j l)
          = ∑ i : Fin 8, ∑ j ∈ s, ∑ l : Fin 8, (G_E8 i l : A) * (x a * v a i) * (x j * v j l) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j ∈ s, ∑ i : Fin 8, ∑ l : Fin 8, (G_E8 i l : A) * (x a * v a i) * (x j * v j l) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    let f : Fin 8 → Fin 8 → A := fun j k ↦ if j < k then x j * x k * B_E8 (v j) (v k) else 0
    have hsplit : (∑ j ∈ insert a s, ∑ k ∈ insert a s, f j k) =
        (∑ k ∈ s, f a k) + (∑ j ∈ s, f j a) + (∑ j ∈ s, ∑ k ∈ s, f j k) := by
      rw [Finset.sum_insert ha, show (∑ k ∈ insert a s, f a k) = ∑ k ∈ s, f a k by
          rw [Finset.sum_insert ha]; simp [f]]
      simp_rw [Finset.sum_insert ha, Finset.sum_add_distrib]; ring
    have hmatch : ∑ j ∈ s, x a * x j * B_E8 (v a) (v j) =
        (∑ k ∈ s, if a < k then x a * x k * B_E8 (v a) (v k) else 0) +
        (∑ j ∈ s, if j < a then x j * x a * B_E8 (v j) (v a) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases lt_trichotomy a j with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · exact absurd heq.symm (fun h ↦ ha (h ▸ hj))
      · simp [hgt, lt_asymm hgt, B_E8_symm (v j) (v a), mul_comm (x a) (x j)]
    rw [hcross, hsplit, hmatch]; ring

theorem U_E8_quad {A : Type*} [CommRing A] (ω : A) (hω : ω ^ 2 - ω + 2 = 0) (x : Fin 8 → A) :
    Q_E8 ((U_E8 ω).mulVec x) = x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 := by
  have hvec : (U_E8 ω).mulVec x = ∑ j : Fin 8, x j • (fun i ↦ U_E8 ω i j) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hvec, Q_E8_sum]
  have hdiag : ∀ j : Fin 8, Q_E8 (fun i ↦ U_E8 ZOmega.omega i j) = 0 := by
    intro j; fin_cases j <;> decide
  have hdiagA (j : Fin 8) : Q_E8 (fun i ↦ U_E8 ω i j) = 0 := by
    have := congrArg (ZOmega.toRingHom ω hω) (hdiag j)
    rw [U_E8_map ω hω]
    simpa [Q_E8, map_sum, map_sub, map_add, map_mul, map_pow] using this
  have hbil (j k : Fin 8) : B_E8 (fun i ↦ U_E8 ω i j) (fun l ↦ U_E8 ω l k) = H4_mat A j k := by
    have hgram := congrFun (congrFun (U_E8_gram ω hω) j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul] at hgram
    rw [← hgram, B_E8, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change (G_E8 l i : A) * U_E8 ω l j * U_E8 ω i k = U_E8 ω l j * (G_E8 l i : A) * U_E8 ω i k; ring
  simp_rw [hdiagA, mul_zero, Finset.sum_const_zero, zero_add, hbil]
  simp only [Fin.sum_univ_eight, H4_mat, Matrix.of_apply, Fin.lt_def]; norm_num

end Lib.HilbertModularForms.Silliman.Theta
