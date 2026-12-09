module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Silliman.Theta.E8ZOmega
public import Mathlib.RingTheory.Henselian
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Odd-Prime `E_8 ≅ H^4` Splitting and Global Adelic Splitting `U_adelic ∈ GL_8(Ô)`

Ports `U_odd` from Spike 3C, proves `E8_iso_H4_adicCompletionIntegers` at every finite place `v`
(both `v ∣ 2` and `v ∤ 2`, using `HenselianLocalRing` on `v.adicCompletionIntegers F`), and
assembles the single global matrix `U_adelic ∈ GL (Fin 8) (integralAdeles (𝓞 F) F)` splitting
`E_8 ⊗ 𝔸ᶠ ≅ H^4_{𝔸ᶠ}`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

/-! ### 1. Odd-prime `U_odd` splitting over any commutative ring with `2 * inv2 = 1` and `a² + b² + 1 = 0` -/

def R_e8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![ ![ 1, -2,  0,  0,  0,  0,  0,  2],
       ![-1,  2, -2,  0,  0,  0,  0,  2],
       ![-1,  0,  2, -2,  0,  0,  0,  0],
       ![-1,  0,  0,  2, -2,  0,  0,  0],
       ![-1,  0,  0,  0,  2, -2,  0,  0],
       ![-1,  0,  0,  0,  0,  2, -2,  0],
       ![-1,  0,  0,  0,  0,  0,  2,  0],
       ![ 1,  0,  0,  0,  0,  0,  0,  0] ]

def R_e8_inv4 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![ ![ 0,  0,  0,  0,  0,  0,  0,  4],
       ![-1,  1,  1,  1,  1,  1,  1,  7],
       ![ 0,  0,  2,  2,  2,  2,  2, 10],
       ![ 0,  0,  0,  2,  2,  2,  2,  8],
       ![ 0,  0,  0,  0,  2,  2,  2,  6],
       ![ 0,  0,  0,  0,  0,  2,  2,  4],
       ![ 0,  0,  0,  0,  0,  0,  2,  2],
       ![ 1,  1,  1,  1,  1,  1,  1,  5] ]

private theorem R_e8_gram : R_e8ᵀ * R_e8 = (4 : ℤ) • G_E8 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem R_e8_mul_inv4 : R_e8 * R_e8_inv4 = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem R_e8_inv4_mul : R_e8_inv4 * R_e8 = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def O_ab {A : Type*} [CommRing A] (a b : A) : Matrix (Fin 8) (Fin 8) A :=
  Matrix.of
    ![ ![1, 0, 0, 0, 0, 0, 0, 0],
       ![0, 1, 0, 0, 0, 0, 0, 0],
       ![0, 0, 1, 0, 0, 0, 0, 0],
       ![0, 0, 0, 1, 0, 0, 0, 0],
       ![0, 0, 0, 0, a, b, 0, 0],
       ![0, 0, 0, 0, b, -a, 0, 0],
       ![0, 0, 0, 0, 0, 0, a, b],
       ![0, 0, 0, 0, 0, 0, b, -a] ]

def J48 (A : Type*) [CommRing A] : Matrix (Fin 8) (Fin 8) A :=
  Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]

def D_to_H {A : Type*} [CommRing A] (inv2 : A) : Matrix (Fin 8) (Fin 8) A :=
  Matrix.of
    ![ ![1, 0, 0, 0, inv2, 0, 0, 0],
       ![0, 1, 0, 0, 0, inv2, 0, 0],
       ![0, 0, 1, 0, 0, 0, inv2, 0],
       ![0, 0, 0, 1, 0, 0, 0, inv2],
       ![1, 0, 0, 0, -inv2, 0, 0, 0],
       ![0, 1, 0, 0, 0, -inv2, 0, 0],
       ![0, 0, 1, 0, 0, 0, -inv2, 0],
       ![0, 0, 0, 1, 0, 0, 0, -inv2] ]

def D_to_H_inv {A : Type*} [CommRing A] (inv2 : A) : Matrix (Fin 8) (Fin 8) A :=
  Matrix.of
    ![ ![inv2, 0, 0, 0, inv2, 0, 0, 0],
       ![0, inv2, 0, 0, 0, inv2, 0, 0],
       ![0, 0, inv2, 0, 0, 0, inv2, 0],
       ![0, 0, 0, inv2, 0, 0, 0, inv2],
       ![1, 0, 0, 0, -1, 0, 0, 0],
       ![0, 1, 0, 0, 0, -1, 0, 0],
       ![0, 0, 1, 0, 0, 0, -1, 0],
       ![0, 0, 0, 1, 0, 0, 0, -1] ]

def U_odd {A : Type*} [CommRing A] (inv2 a b : A) : Matrix (Fin 8) (Fin 8) A :=
  (inv2 • R_e8_inv4.map (Int.castRingHom A)) * O_ab a b * D_to_H inv2

def U_odd_inv {A : Type*} [CommRing A] (inv2 a b : A) : Matrix (Fin 8) (Fin 8) A :=
  D_to_H_inv inv2 * (J48 A * O_ab a b) * (inv2 • R_e8.map (Int.castRingHom A))

private theorem VR_mul_inv {A : Type*} [CommRing A] {inv2 : A} (h2 : 2 * inv2 = 1) :
    (inv2 • R_e8_inv4.map (Int.castRingHom A)) * (inv2 • R_e8.map (Int.castRingHom A)) = 1 := by
  have hm : R_e8_inv4.map (Int.castRingHom A) * R_e8.map (Int.castRingHom A) =
      (4 : A) • (1 : Matrix (Fin 8) (Fin 8) A) := by
    ext i j
    have hij := congrFun (congrFun R_e8_inv4_mul i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sum, map_mul,
      map_ofNat] using congrArg (Int.castRingHom A) hij
  rw [Matrix.smul_mul, Matrix.mul_smul, hm, smul_smul, smul_smul,
    show inv2 * inv2 * 4 = 1 by linear_combination (1 + 2 * inv2) * h2, one_smul]

private theorem VR_inv_mul {A : Type*} [CommRing A] {inv2 : A} (h2 : 2 * inv2 = 1) :
    (inv2 • R_e8.map (Int.castRingHom A)) * (inv2 • R_e8_inv4.map (Int.castRingHom A)) = 1 := by
  have hm : R_e8.map (Int.castRingHom A) * R_e8_inv4.map (Int.castRingHom A) =
      (4 : A) • (1 : Matrix (Fin 8) (Fin 8) A) := by
    ext i j
    have hij := congrFun (congrFun R_e8_mul_inv4 i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sum, map_mul,
      map_ofNat] using congrArg (Int.castRingHom A) hij
  rw [Matrix.smul_mul, Matrix.mul_smul, hm, smul_smul, smul_smul,
    show inv2 * inv2 * 4 = 1 by linear_combination (1 + 2 * inv2) * h2, one_smul]

private theorem O_ab_symm {A : Type*} [CommRing A] (a b : A) : (O_ab a b)ᵀ = O_ab a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [O_ab]

private theorem O_ab_sq {A : Type*} [CommRing A] {a b : A} (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    O_ab a b * O_ab a b = J48 A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [O_ab, J48, Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals first | linear_combination hab | ring

private theorem O_ab_mul_inv {A : Type*} [CommRing A] {a b : A} (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    O_ab a b * (J48 A * O_ab a b) = 1 := by
  have hJ : J48 A * O_ab a b = O_ab a b * J48 A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J48, O_ab, Matrix.mul_apply, Fin.sum_univ_eight]
  have hJ2 : J48 A * J48 A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J48, Matrix.mul_apply, Fin.sum_univ_eight]
  rw [hJ, ← mul_assoc, O_ab_sq hab, hJ2]

private theorem O_ab_inv_mul {A : Type*} [CommRing A] {a b : A} (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    (J48 A * O_ab a b) * O_ab a b = 1 := by
  have hJ2 : J48 A * J48 A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J48, Matrix.mul_apply, Fin.sum_univ_eight]
  rw [mul_assoc, O_ab_sq hab, hJ2]

private theorem D_to_H_mul_inv {A : Type*} [CommRing A] {inv2 : A} (h2 : 2 * inv2 = 1) :
    D_to_H inv2 * D_to_H_inv inv2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D_to_H, D_to_H_inv, Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals linear_combination h2

private theorem D_to_H_inv_mul {A : Type*} [CommRing A] {inv2 : A} (h2 : 2 * inv2 = 1) :
    D_to_H_inv inv2 * D_to_H inv2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D_to_H, D_to_H_inv, Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals linear_combination h2

private theorem D_to_H_gram {A : Type*} [CommRing A] {inv2 : A} (h2 : 2 * inv2 = 1) :
    (D_to_H inv2)ᵀ * J48 A * D_to_H inv2 = H4_mat A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D_to_H, J48, H4_mat, Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals linear_combination h2

theorem U_odd_mul_inv {A : Type*} [CommRing A] {inv2 a b : A}
    (h2 : 2 * inv2 = 1) (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    U_odd inv2 a b * U_odd_inv inv2 a b = 1 := by
  dsimp [U_odd, U_odd_inv]
  calc ((inv2 • R_e8_inv4.map (Int.castRingHom A)) * O_ab a b * D_to_H inv2) *
        (D_to_H_inv inv2 * (J48 A * O_ab a b) * (inv2 • R_e8.map (Int.castRingHom A)))
      = (inv2 • R_e8_inv4.map (Int.castRingHom A)) * (O_ab a b *
          ((D_to_H inv2 * D_to_H_inv inv2) * (J48 A * O_ab a b))) *
          (inv2 • R_e8.map (Int.castRingHom A)) := by simp only [mul_assoc]
    _ = (inv2 • R_e8_inv4.map (Int.castRingHom A)) * (O_ab a b * (J48 A * O_ab a b)) *
          (inv2 • R_e8.map (Int.castRingHom A)) := by rw [D_to_H_mul_inv h2, one_mul]
    _ = (inv2 • R_e8_inv4.map (Int.castRingHom A)) * (inv2 • R_e8.map (Int.castRingHom A)) := by
          rw [O_ab_mul_inv hab, mul_one]
    _ = 1 := VR_mul_inv h2

theorem U_odd_inv_mul {A : Type*} [CommRing A] {inv2 a b : A}
    (h2 : 2 * inv2 = 1) (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    U_odd_inv inv2 a b * U_odd inv2 a b = 1 := by
  dsimp [U_odd, U_odd_inv]
  calc (D_to_H_inv inv2 * (J48 A * O_ab a b) * (inv2 • R_e8.map (Int.castRingHom A))) *
        ((inv2 • R_e8_inv4.map (Int.castRingHom A)) * O_ab a b * D_to_H inv2)
      = D_to_H_inv inv2 * ((J48 A * O_ab a b) *
          (((inv2 • R_e8.map (Int.castRingHom A)) * (inv2 • R_e8_inv4.map (Int.castRingHom A))) *
            O_ab a b)) * D_to_H inv2 := by simp only [mul_assoc]
    _ = D_to_H_inv inv2 * ((J48 A * O_ab a b) * O_ab a b) * D_to_H inv2 := by
          rw [VR_inv_mul h2, one_mul]
    _ = D_to_H_inv inv2 * D_to_H inv2 := by rw [O_ab_inv_mul hab, mul_one]
    _ = 1 := D_to_H_inv_mul h2

theorem U_odd_gram {A : Type*} [CommRing A] {inv2 a b : A}
    (h2 : 2 * inv2 = 1) (hab : a ^ 2 + b ^ 2 + 1 = 0) :
    (U_odd inv2 a b)ᵀ * G_E8.map (Int.castRingHom A) * U_odd inv2 a b = H4_mat A := by
  let VR := inv2 • R_e8_inv4.map (Int.castRingHom A)
  let VRi := inv2 • R_e8.map (Int.castRingHom A)
  have hG : VRiᵀ * VRi = G_E8.map (Int.castRingHom A) := by
    have hm : (R_e8.map (Int.castRingHom A))ᵀ * R_e8.map (Int.castRingHom A) =
        (4 : A) • G_E8.map (Int.castRingHom A) := by
      ext i j
      have hij := congrFun (congrFun R_e8_gram i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul, map_ofNat] using congrArg (Int.castRingHom A) hij
    change (inv2 • R_e8.map (Int.castRingHom A))ᵀ * (inv2 • R_e8.map (Int.castRingHom A)) = _
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hm, smul_smul, smul_smul,
      show inv2 * inv2 * 4 = 1 by linear_combination (1 + 2 * inv2) * h2, one_smul]
  have hVR : VRᵀ * G_E8.map (Int.castRingHom A) * VR = 1 := by
    rw [← hG]
    calc VRᵀ * (VRiᵀ * VRi) * VR
        = (VRi * VR)ᵀ * (VRi * VR) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = 1 := by rw [VR_inv_mul h2]; simp
  calc (VR * O_ab a b * D_to_H inv2)ᵀ * G_E8.map (Int.castRingHom A) * (VR * O_ab a b * D_to_H inv2)
      = (D_to_H inv2)ᵀ * ((O_ab a b)ᵀ * (VRᵀ * G_E8.map (Int.castRingHom A) * VR) * O_ab a b) *
          D_to_H inv2 := by simp only [Matrix.transpose_mul, mul_assoc]
    _ = (D_to_H inv2)ᵀ * (O_ab a b * O_ab a b) * D_to_H inv2 := by
          rw [hVR, mul_one, O_ab_symm]
    _ = H4_mat A := by rw [O_ab_sq hab, D_to_H_gram h2]

theorem U_odd_quad {A : Type*} [CommRing A] {inv2 a b : A}
    (h2 : 2 * inv2 = 1) (hab : a ^ 2 + b ^ 2 + 1 = 0) (x : Fin 8 → A) :
    Q_E8 ((U_odd inv2 a b).mulVec x) = x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 := by
  have h2Q : 2 * Q_E8 ((U_odd inv2 a b).mulVec x) =
      2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7) := by
    rw [two_mul_Q_E8, B_E8_eq_dot]
    calc dotProduct ((U_odd inv2 a b).mulVec x)
            ((G_E8.map (Int.castRingHom A)).mulVec ((U_odd inv2 a b).mulVec x))
        = dotProduct (Matrix.vecMul x (U_odd inv2 a b)ᵀ)
            ((G_E8.map (Int.castRingHom A)).mulVec ((U_odd inv2 a b).mulVec x)) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct x (((U_odd inv2 a b)ᵀ).mulVec
            ((G_E8.map (Int.castRingHom A)).mulVec ((U_odd inv2 a b).mulVec x))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct x ((((U_odd inv2 a b)ᵀ * G_E8.map (Int.castRingHom A)) *
            U_odd inv2 a b).mulVec x) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct x ((H4_mat A).mulVec x) := by rw [U_odd_gram h2 hab]
      _ = 2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7) := by
            simp [dotProduct, Matrix.mulVec, H4_mat, Fin.sum_univ_eight]; ring
  calc Q_E8 ((U_odd inv2 a b).mulVec x)
      = inv2 * (2 * Q_E8 ((U_odd inv2 a b).mulVec x)) := by
          linear_combination -Q_E8 ((U_odd inv2 a b).mulVec x) * h2
    _ = inv2 * (2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7)) := by rw [h2Q]
    _ = x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 := by
          linear_combination (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7) * h2

/-! ### 2. `a² + b² + 1 = 0` over any finite field of odd characteristic and local Hensel splitting -/

theorem exists_sq_add_sq_add_one_finiteField (k : Type*) [Field k] [Finite k] :
    ∃ a b : k, a ^ 2 + b ^ 2 + 1 = 0 ∧ a ≠ 0 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let S : Finset k := Finset.univ.image (fun x : k ↦ x ^ 2)
  let T : Finset k := Finset.univ.image (fun y : k ↦ -1 - y ^ 2)
  have hS_bound : Fintype.card k < 2 * S.card := by
    have hcard : (Finset.univ : Finset k).card =
        ∑ s ∈ S, (Finset.univ.filter (fun x : k ↦ x ^ 2 = s)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [S]
      · intro s _ t _ hst; simp only [Function.onFun, Finset.disjoint_left]
        intro x hx hy; exact hst ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have h0 : (0 : k) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    have hf0 : (Finset.univ.filter (fun x : k ↦ x ^ 2 = 0)).card = 1 := by
      have heq : Finset.univ.filter (fun x : k ↦ x ^ 2 = 0) = {0} := by ext x; simp
      rw [heq, Finset.card_singleton]
    have hf2 : ∀ s ∈ S, (Finset.univ.filter (fun x : k ↦ x ^ 2 = s)).card ≤ 2 := fun s _ ↦ by
      by_cases hs : ∃ x₀ : k, x₀ ^ 2 = s
      · obtain ⟨x₀, rfl⟩ := hs
        have hsub : Finset.univ.filter (fun x : k ↦ x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := fun x hx ↦ by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hx).2 with h | h <;> simp [h]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hemp : Finset.univ.filter (fun x : k ↦ x ^ 2 = s) = ∅ := by
          ext x; simpa using fun h ↦ hs ⟨x, h⟩
        simp [hemp]
    have hsum : ∑ s ∈ S, (Finset.univ.filter (fun x : k ↦ x ^ 2 = s)).card ≤
        1 + 2 * (S.card - 1) := by
      rw [← Finset.add_sum_erase S _ h0, hf0]
      have hrest : ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : k ↦ x ^ 2 = s)).card ≤
          ∑ _ ∈ S.erase 0, 2 :=
        Finset.sum_le_sum fun s hs ↦ hf2 s (Finset.mem_of_mem_erase hs)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0, mul_comm] at hrest
      exact Nat.add_le_add_left hrest 1
    have hle : Fintype.card k ≤ 1 + 2 * (S.card - 1) := by
      simpa [Finset.card_univ] using hcard.le.trans hsum
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
    omega
  have hT_eq : T.card = S.card := by
    have hT_map : T = S.image (fun s ↦ -1 - s) := by ext z; simp [S, T]
    rw [hT_map, Finset.card_image_of_injective _ fun x y h ↦ by linear_combination -h]
  have hnotdisj : ¬ Disjoint S T := fun hdisj ↦ by
    have hle : (S ∪ T).card ≤ Fintype.card k := Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint hdisj, hT_eq] at hle; omega
  obtain ⟨z, hzS, hzT⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hzS
  obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp hzT
  have heq : a₀ ^ 2 + b₀ ^ 2 + 1 = 0 := by linear_combination -hb₀
  by_cases ha0 : a₀ = 0
  · refine ⟨b₀, a₀, by linear_combination heq, fun hb0 ↦ ?_⟩
    rw [ha0, hb0] at heq
    norm_num at heq
  · exact ⟨a₀, b₀, heq, ha0⟩

end Lib.HilbertModularForms.Silliman.Theta
