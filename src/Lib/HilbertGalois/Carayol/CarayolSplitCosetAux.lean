module

public import Lib.Weil.Unramified.HeckeGL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local `GL₂(F_v)` Rescaling & Integrality Helpers for Opposite Split Places

Defines `carayolScaleDetInv` (`(det M)⁻¹ • M`) and local `2 × 2` valuation/integrality lemmas
used in `CarayolSplitCosetBijection`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule WithZero
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section SplitCosetAux

variable {F : Type} [Field F] [NumberField F]

/-- Rescale a `2 × 2` invertible matrix `M` by `(det M)⁻¹`. -/
def carayolScaleDetInv {K : Type*} [Field K] (M : GL (Fin 2) K) : GL (Fin 2) K where
  val := M.val.det⁻¹ • M.val
  inv := M.val.det • M⁻¹.val
  val_inv := by
    have hdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit |>.ne_zero
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hdet, one_smul]; exact Units.mul_inv M
  inv_val := by
    have hdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit |>.ne_zero
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hdet, one_smul]; exact Units.inv_mul M

lemma carayolScaleDetInv_det {K : Type*} [Field K] (M : GL (Fin 2) K) :
    (carayolScaleDetInv M).val.det = M.val.det⁻¹ := by
  have hdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit |>.ne_zero
  change (M.val.det⁻¹ • M.val).det = M.val.det⁻¹
  rw [Matrix.det_smul, Fintype.card_fin, sq, mul_assoc, inv_mul_cancel₀ hdet, mul_one]

lemma carayolScaleDetInv_involution {K : Type*} [Field K] (M : GL (Fin 2) K) :
    carayolScaleDetInv (carayolScaleDetInv M) = M := Units.ext <| by
  have hdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit |>.ne_zero
  change ((carayolScaleDetInv M).val.det)⁻¹ • (M.val.det⁻¹ • M.val) = M.val
  rw [carayolScaleDetInv_det, inv_inv, smul_smul, mul_inv_cancel₀ hdet, one_smul]

lemma carayolLocalIntGL_iff_det {v : New.FinPlace F} (g : GL (Fin 2) (New.LocField v)) :
    g ∈ New.localIntGL (Fin 2) v ↔ (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  have hadj_v (X : GL (Fin 2) (New.LocField v)) (hX : ∀ i j, Valued.v (X.val i j) ≤ 1) :
      Valued.v X.val.det ≤ 1 := by
    rw [Matrix.det_fin_two]
    exact Valued.v.map_sub_le (by rw [map_mul]; exact mul_le_one' (hX 0 0) (hX 1 1))
      (by rw [map_mul]; exact mul_le_one' (hX 0 1) (hX 1 0))
  constructor
  · intro hg; refine ⟨fun i j ↦ New.mem_LocInt.mp (hg.isIntMatrix i j), ?_⟩
    have h1 := hadj_v g (fun i j ↦ New.mem_LocInt.mp (hg.isIntMatrix i j))
    have h2 := hadj_v g⁻¹ (fun i j ↦ New.mem_LocInt.mp (hg.isIntMatrix_inv i j))
    have hmul : Valued.v g.val.det * Valued.v g⁻¹.val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
    exact le_antisymm h1 (not_lt.mp fun hlt ↦ (mul_lt_one_of_lt_of_le hlt h2).ne hmul)
  · rintro ⟨hg, hdet⟩
    have hdet_ne : g.val.det ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdet; exact zero_ne_one hdet
    have hinv_mat : g⁻¹.val = g.val.det⁻¹ • Matrix.adjugate g.val := by
      have h1 : g.val * (g.val.det⁻¹ • g.val.adjugate) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
      calc g⁻¹.val = g⁻¹.val * (g.val * (g.val.det⁻¹ • g.val.adjugate)) := by rw [h1, Matrix.mul_one]
        _ = (g⁻¹.val * g.val) * (g.val.det⁻¹ • g.val.adjugate) := (Matrix.mul_assoc _ _ _).symm
        _ = g.val.det⁻¹ • g.val.adjugate := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    refine New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (hg i j), fun i j ↦ New.mem_LocInt.mpr ?_⟩
    rw [hinv_mat, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Valuation.map_neg]; all_goals exact hg _ _

lemma carayolScaleDetInv_mem_localIntGL_iff {v : New.FinPlace F} (M : GL (Fin 2) (New.LocField v)) :
    carayolScaleDetInv M ∈ New.localIntGL (Fin 2) v ↔ M ∈ New.localIntGL (Fin 2) v := by
  have fwd {X : GL (Fin 2) (New.LocField v)} (hX : X ∈ New.localIntGL (Fin 2) v) :
      carayolScaleDetInv X ∈ New.localIntGL (Fin 2) v := by
    have hdet1 : Valued.v X.val.det = 1 := ((carayolLocalIntGL_iff_det X).mp hX).2
    have hinv1 : Valued.v X.val.det⁻¹ = 1 := by rw [map_inv₀, hdet1, inv_one]
    rw [New.localIntGL, New.mem_intGL]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change Valued.v (X.val.det⁻¹ * X.val i j) ≤ 1; rw [map_mul, hinv1, one_mul]; exact hX.isIntMatrix i j
    · change Valued.v (X.val.det * X⁻¹.val i j) ≤ 1; rw [map_mul, hdet1, one_mul]; exact hX.isIntMatrix_inv i j
  exact ⟨fun h ↦ carayolScaleDetInv_involution M ▸ fwd h, fwd⟩

lemma carayolScaleDetInv_inv_mem_basicDoubleCoset {v : New.FinPlace F}
    {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ New.basicDoubleCoset (Fin 2) v 1) :
    (carayolScaleDetInv M)⁻¹ ∈ New.basicDoubleCoset (Fin 2) v 1 := by
  have h1 : exp (-1 : ℤ) * exp (1 : ℤ) = (1 : ℤᵐ⁰) := by rw [← exp_add, neg_add_cancel]; rfl
  have h2 : exp (1 : ℤ) * 1 = exp (1 : ℤ) := mul_one _
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · change Valued.v (M.val.det * M⁻¹.val i j) ≤ 1
    rw [map_mul, hM.2.2, ← h1]; exact mul_le_mul_right (hM.2.1 i j) _
  · change Valued.v (M.val.det⁻¹ * M.val i j) ≤ exp 1
    rw [map_mul, map_inv₀, hM.2.2, ← h2]
    change (exp (-1 : ℤ))⁻¹ * Valued.v (M.val i j) ≤ (exp (-1 : ℤ))⁻¹ * 1
    exact mul_le_mul_right (hM.1 i j) _
  · change Valued.v (M.val.det • M⁻¹.val).det = exp (-(1 : ℕ) : ℤ)
    rw [Matrix.det_smul, Fintype.card_fin, sq]
    have hdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit |>.ne_zero
    have hdet_inv : M⁻¹.val.det = M.val.det⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    rw [hdet_inv, mul_assoc, mul_inv_cancel₀ hdet, mul_one]; exact hM.2.2

lemma carayolScaleDetInv_inv_mul_mem_iff {v : New.FinPlace F} {M₁ M₂ : GL (Fin 2) (New.LocField v)}
    (hM₁ : M₁ ∈ New.basicDoubleCoset (Fin 2) v 1) (hM₂ : M₂ ∈ New.basicDoubleCoset (Fin 2) v 1) :
    (carayolScaleDetInv M₁)⁻¹ * carayolScaleDetInv M₂ ∈ New.localIntGL (Fin 2) v ↔
      M₁⁻¹ * M₂ ∈ New.localIntGL (Fin 2) v := by
  let c : New.LocField v := M₁.val.det * M₂.val.det⁻¹
  have hc1 : Valued.v c = 1 := by
    rw [map_mul, map_inv₀, hM₁.2.2, hM₂.2.2, mul_inv_cancel₀]; exact exp_ne_zero
  have hc_inv1 : Valued.v c⁻¹ = 1 := by rw [map_inv₀, hc1, inv_one]
  have hmat (g : GL (Fin 2) (New.LocField v)) (hg : ∀ i j, Valued.v (g.val i j) ≤ 1)
      (hgi : ∀ i j, Valued.v (g⁻¹.val i j) ≤ 1) : g ∈ New.localIntGL (Fin 2) v :=
    New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (hg i j), fun i j ↦ New.mem_LocInt.mpr (hgi i j)⟩
  have heq_val : ((carayolScaleDetInv M₁)⁻¹ * carayolScaleDetInv M₂).val = c • (M₁⁻¹ * M₂).val := by
    have h1 : (carayolScaleDetInv M₁)⁻¹.val = M₁.val.det • M₁⁻¹.val := rfl
    have h2 : (carayolScaleDetInv M₂).val = M₂.val.det⁻¹ • M₂.val := rfl
    rw [Units.val_mul, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
  have heq_inv : (((carayolScaleDetInv M₁)⁻¹ * carayolScaleDetInv M₂)⁻¹).val = c⁻¹ • ((M₁⁻¹ * M₂)⁻¹).val := by
    have h1 : (((carayolScaleDetInv M₁)⁻¹ * carayolScaleDetInv M₂)⁻¹).val =
        (carayolScaleDetInv M₂)⁻¹.val * (carayolScaleDetInv M₁).val := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
    rw [h1]; change (M₂.val.det • M₂⁻¹.val) * (M₁.val.det⁻¹ • M₁.val) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm M₂.val.det M₁.val.det⁻¹]
    have hc : (M₁.val.det * M₂.val.det⁻¹)⁻¹ = M₁.val.det⁻¹ * M₂.val.det := by rw [_root_.mul_inv_rev, inv_inv, mul_comm]
    rw [hc, _root_.mul_inv_rev, inv_inv, Units.val_mul]
  constructor
  · intro h; refine hmat _ (fun i j ↦ ?_) (fun i j ↦ ?_)
    · have hv : Valued.v (((carayolScaleDetInv M₁)⁻¹ * carayolScaleDetInv M₂).val i j) ≤ 1 :=
        New.mem_LocInt.mp ((New.mem_intGL.mp h).1 i j)
      rw [heq_val, Matrix.smul_apply, smul_eq_mul, map_mul, hc1, one_mul] at hv; exact hv
    · have hv : Valued.v ((((carayolScaleDetInv M₁)⁻¹ * carayolScaleDetInv M₂)⁻¹).val i j) ≤ 1 :=
        New.mem_LocInt.mp ((New.mem_intGL.mp h).2 i j)
      rw [heq_inv, Matrix.smul_apply, smul_eq_mul, map_mul, hc_inv1, one_mul] at hv; exact hv
  · intro h; refine hmat _ (fun i j ↦ ?_) (fun i j ↦ ?_)
    · rw [heq_val, Matrix.smul_apply, smul_eq_mul, map_mul, hc1, one_mul]; exact New.mem_LocInt.mp ((New.mem_intGL.mp h).1 i j)
    · rw [heq_inv, Matrix.smul_apply, smul_eq_mul, map_mul, hc_inv1, one_mul]; exact New.mem_LocInt.mp ((New.mem_intGL.mp h).2 i j)

lemma carayolBasicDoubleCoset_of_det_val {v : New.FinPlace F} (N : GL (Fin 2) (New.LocField v))
    (hN_int : ∀ i j, Valued.v (N.val i j) ≤ 1) (hN_det : Valued.v N.val.det = exp (-1)) :
    N ∈ New.basicDoubleCoset (Fin 2) v 1 := by
  have hdet_ne : N.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det N.val).mp N.isUnit |>.ne_zero
  have hinv_mat : N⁻¹.val = N.val.det⁻¹ • Matrix.adjugate N.val := by
    have h1 : N.val * (N.val.det⁻¹ • N.val.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    calc N⁻¹.val = N⁻¹.val * (N.val * (N.val.det⁻¹ • N.val.adjugate)) := by rw [h1, Matrix.mul_one]
      _ = (N⁻¹.val * N.val) * (N.val.det⁻¹ • N.val.adjugate) := (Matrix.mul_assoc _ _ _).symm
      _ = N.val.det⁻¹ • N.val.adjugate := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  refine ⟨hN_int, fun i j ↦ ?_, hN_det⟩
  rw [hinv_mat, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hN_det]
  have hadj : Valued.v (Matrix.adjugate N.val i j) ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Valuation.map_neg]; all_goals exact hN_int _ _
  exact mul_le_mul_right hadj _ |>.trans_eq (by rw [mul_one]; rfl)

lemma carayolMat_mul_localInt {v : New.FinPlace F} {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) ≤ 1) :
    ∀ i j, Valued.v ((A * B) i j) ≤ 1 := fun i j ↦ by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact Valued.v.map_add_le (by rw [map_mul]; exact mul_le_one' (hA i 0) (hB 0 j))
    (by rw [map_mul]; exact mul_le_one' (hA i 1) (hB 1 j))

lemma carayolMulVec_localInt {v : New.FinPlace F} {M : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hM : ∀ i j, Valued.v (M i j) ≤ 1) {x : Fin 2 → New.LocField v} (hx : ∀ i, Valued.v (x i) ≤ 1) :
    ∀ i, Valued.v ((M *ᵥ x) i) ≤ 1 := fun i ↦ by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact Valued.v.map_add_le (by rw [map_mul]; exact mul_le_one' (hM i 0) (hx 0))
    (by rw [map_mul]; exact mul_le_one' (hM i 1) (hx 1))

lemma carayolMap_residueOrZero_mulVec {v : New.FinPlace F} {M : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hM : ∀ i j, Valued.v (M i j) ≤ 1) {x : Fin 2 → New.LocField v} (hx : ∀ i, Valued.v (x i) ≤ 1) :
    New.residueOrZero ∘ (M *ᵥ x) = M.map New.residueOrZero *ᵥ (New.residueOrZero ∘ x) := by
  ext i; let s : New.LocInt v := ∑ j : Fin 2, ⟨M i j, hM i j⟩ * ⟨x j, hx j⟩
  have hs : s.val = (M *ᵥ x) i := by simp [s, Matrix.mulVec, dotProduct]
  rw [Function.comp_apply, ← hs, New.residueOrZero_coe, map_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_mul, Matrix.map_apply, Function.comp_apply,
      ← New.residueOrZero_coe ⟨M i j, hM i j⟩, ← New.residueOrZero_coe ⟨x j, hx j⟩]

end SplitCosetAux

end Lib.HilbertGalois.Carayol
