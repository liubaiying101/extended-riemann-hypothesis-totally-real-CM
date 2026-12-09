module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexDetNaturality
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensorAlg
import Mathlib.Tactic.Lemma

/-!
# Truncation, Splitting, and Rank-1 Properties of `evenTensor` / `oddTensor` (Link 6)

1. `finrank_detLine_eq_one`, `finrank_evenTensor_eq_one`, `finrank_oddTensor_eq_one`,
   `finrank_modTensorPow_eq_one`: every determinant line and its alternating/tensor powers have
   dimension `1` over a field `K`.
2. `evenTensorTruncEquiv` / `oddTensorTruncEquiv`: collapses trivial (`≃ₗ[K] K`) factors in
   degrees `g ≤ k < N` while fixing `evenTensorVec` / `oddTensorVec`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section FinrankOne

variable {K : Type} [Field K]

lemma finrank_detLine_eq_one (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] :
    Module.finrank K (detLine K M) = 1 := by
  let b := Module.finBasis K M
  let e : detLine K M ≃ₗ[K] K := b.exteriorPowerTopEquiv
  rw [e.finrank_eq, Module.finrank_self]

lemma finrank_evenTensor_eq_one (F : ℕ → Type) [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    (hF : ∀ k, Module.finrank K (F k) = 1) (n : ℕ) :
    Module.finrank K (evenTensor K F n) = 1 := by
  induction n with
  | zero => exact Module.finrank_self K
  | succ k ih =>
    by_cases hk : Even k
    · have heq : ModuleCat.of K (evenTensor K F k ⊗[K] F k) = evenTensor K F (k + 1) := by
        dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      rw [(castFromOfR heq).symm.finrank_eq, Module.finrank_tensorProduct, ih, hF k, mul_one]
    · have heq : evenTensor K F (k + 1) = evenTensor K F k := by
        dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
      rw [(castModR heq).finrank_eq, ih]

lemma finrank_oddTensor_eq_one (F : ℕ → Type) [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    (hF : ∀ k, Module.finrank K (F k) = 1) (n : ℕ) :
    Module.finrank K (oddTensor K F n) = 1 := by
  induction n with
  | zero => exact Module.finrank_self K
  | succ k ih =>
    by_cases hk : Odd k
    · have heq : ModuleCat.of K (oddTensor K F k ⊗[K] F k) = oddTensor K F (k + 1) := by
        dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      rw [(castFromOfR heq).symm.finrank_eq, Module.finrank_tensorProduct, ih, hF k, mul_one]
    · have heq : oddTensor K F (k + 1) = oddTensor K F k := by
        dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
      rw [(castModR heq).finrank_eq, ih]

lemma finrank_modTensorPow_eq_one {L : Type} [AddCommGroup L] [Module K L]
    (hL : Module.finrank K L = 1) (d : ℕ) :
    Module.finrank K (modTensorPow K L d) = 1 := by
  induction d with
  | zero => exact Module.finrank_self K
  | succ n ih =>
    change Module.finrank K (L ⊗[K] modTensorPow K L n) = 1
    rw [Module.finrank_tensorProduct, hL, ih, mul_one]

end FinrankOne

section Truncation

variable {K : Type} [Field K] {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]

/-- Collapses `evenTensor K F N` to `evenTensor K F m` when `F k ≃ₗ[K] K` for `m ≤ k < N`. -/
def evenTensorTruncEquiv {m : ℕ} :
    ∀ {N : ℕ}, m ≤ N → (∀ k, m ≤ k → k < N → F k ≃ₗ[K] K) →
      evenTensor K F N ≃ₗ[K] evenTensor K F m
  | 0, hm, _ => castModR (congrArg (evenTensor K F) (Nat.le_zero.mp hm).symm)
  | k + 1, hle, htriv =>
    if hkm : k + 1 = m then
      castModR (congrArg (evenTensor K F) hkm)
    else
      have hmk : m ≤ k := by omega
      let ih := evenTensorTruncEquiv hmk (fun j hj1 hj2 ↦ htriv j hj1 (Nat.lt_succ_of_lt hj2))
      if hk : Even k then
        let e1 : evenTensor K F (k + 1) ≃ₗ[K] (evenTensor K F k ⊗[K] F k) :=
          (castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)).symm
        e1.trans <| (TensorProduct.congr ih (htriv k hmk (Nat.lt_succ_self k))).trans
          (TensorProduct.rid K _)
      else
        let e1 : evenTensor K F (k + 1) ≃ₗ[K] evenTensor K F k :=
          castModR (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        e1.trans ih

/-- Collapses `oddTensor K F N` to `oddTensor K F m` when `F k ≃ₗ[K] K` for `m ≤ k < N`. -/
def oddTensorTruncEquiv {m : ℕ} :
    ∀ {N : ℕ}, m ≤ N → (∀ k, m ≤ k → k < N → F k ≃ₗ[K] K) →
      oddTensor K F N ≃ₗ[K] oddTensor K F m
  | 0, hm, _ => castModR (congrArg (oddTensor K F) (Nat.le_zero.mp hm).symm)
  | k + 1, hle, htriv =>
    if hkm : k + 1 = m then
      castModR (congrArg (oddTensor K F) hkm)
    else
      have hmk : m ≤ k := by omega
      let ih := oddTensorTruncEquiv hmk (fun j hj1 hj2 ↦ htriv j hj1 (Nat.lt_succ_of_lt hj2))
      if hk : Odd k then
        let e1 : oddTensor K F (k + 1) ≃ₗ[K] (oddTensor K F k ⊗[K] F k) :=
          (castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)).symm
        e1.trans <| (TensorProduct.congr ih (htriv k hmk (Nat.lt_succ_self k))).trans
          (TensorProduct.rid K _)
      else
        let e1 : oddTensor K F (k + 1) ≃ₗ[K] oddTensor K F k :=
          castModR (by dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        e1.trans ih

lemma evenTensorTruncEquiv_vec {m N : ℕ} (hle : m ≤ N)
    (htriv : ∀ k, m ≤ k → k < N → F k ≃ₗ[K] K)
    (v : ∀ k, F k) (hv : ∀ k (h1 : m ≤ k) (h2 : k < N), htriv k h1 h2 (v k) = 1) :
    evenTensorTruncEquiv hle htriv (evenTensorVec K v N) = evenTensorVec K v m := by
  induction N with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hle
    simp [evenTensorTruncEquiv, castModR]
  | succ k ih =>
    dsimp only [evenTensorTruncEquiv]
    by_cases hkm : k + 1 = m
    · rw [dite_eq_left_of_eq_true (eq_true hkm)]; subst hkm; simp [castModR]
    · rw [dite_eq_right_of_eq_false (eq_false hkm)]
      have hmk : m ≤ k := by omega
      have hih := ih hmk (fun j hj1 hj2 ↦ htriv j hj1 (Nat.lt_succ_of_lt hj2))
        (fun j hj1 hj2 ↦ hv j hj1 (Nat.lt_succ_of_lt hj2))
      by_cases hk : Even k
      · rw [dite_eq_left_of_eq_true (eq_true hk), evenTensorVec_succ_even v hk]
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
          hih, hv k hmk (Nat.lt_succ_self k), TensorProduct.rid_tmul, one_smul]
      · rw [dite_eq_right_of_eq_false (eq_false hk), evenTensorVec_succ_not_even v hk]
        simp only [LinearEquiv.trans_apply]
        rw [castModR_trans_cancel, hih]

lemma oddTensorTruncEquiv_vec {m N : ℕ} (hle : m ≤ N)
    (htriv : ∀ k, m ≤ k → k < N → F k ≃ₗ[K] K)
    (v : ∀ k, F k) (hv : ∀ k (h1 : m ≤ k) (h2 : k < N), htriv k h1 h2 (v k) = 1) :
    oddTensorTruncEquiv hle htriv (oddTensorVec K v N) = oddTensorVec K v m := by
  induction N with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hle
    simp [oddTensorTruncEquiv, castModR]
  | succ k ih =>
    dsimp only [oddTensorTruncEquiv]
    by_cases hkm : k + 1 = m
    · rw [dite_eq_left_of_eq_true (eq_true hkm)]; subst hkm; simp [castModR]
    · rw [dite_eq_right_of_eq_false (eq_false hkm)]
      have hmk : m ≤ k := by omega
      have hih := ih hmk (fun j hj1 hj2 ↦ htriv j hj1 (Nat.lt_succ_of_lt hj2))
        (fun j hj1 hj2 ↦ hv j hj1 (Nat.lt_succ_of_lt hj2))
      by_cases hk : Odd k
      · rw [dite_eq_left_of_eq_true (eq_true hk), oddTensorVec_succ_odd v hk]
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
          hih, hv k hmk (Nat.lt_succ_self k), TensorProduct.rid_tmul, one_smul]
      · rw [dite_eq_right_of_eq_false (eq_false hk), oddTensorVec_succ_not_odd v hk]
        simp only [LinearEquiv.trans_apply]
        rw [castModR_trans_cancel, hih]

end Truncation

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
