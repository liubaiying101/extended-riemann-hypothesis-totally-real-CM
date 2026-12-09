module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Silliman.Theta.ThetaDecomp
public import Lib.HilbertModularForms.Silliman.Theta.WeilFinite
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Iwasawa
import Mathlib.Tactic.Lemma

/-!
# Finite-Adelic Iwasawa Decomposition for `SL₂(𝔸ᶠ)`

Proves `mem_K1_one_of_integral` and `sl2_iwasawa`:
every `M ∈ SL₂(𝔸ᶠ)` factors as `M = k * slDiag δ * slUpperRight β` with `k ∈ SL₂(Ô)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open Lib.HilbertModularForms
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section Iwasawa

variable {F : Type} [Field F] [NumberField F]

lemma mem_K1_one_of_integral {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : ∀ i j, u.1 i j ∈ integralAdeles (𝓞 F) F)
    (huinv : ∀ i j, (u⁻¹).1 i j ∈ integralAdeles (𝓞 F) F) :
    u ∈ K1 (1 : (Ideal (𝓞 F))⁰) := by
  refine mem_level1_iff.mpr ⟨hu, huinv, ?_, ?_⟩
  · simp [Ideal.one_eq_top, completedIdeal_top]
  · simp [Ideal.one_eq_top, completedIdeal_top]

lemma sl2_iwasawa (M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∃ (k_sl : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (δ : 𝔸ᶠ[𝓞 F, F]ˣ) (β : 𝔸ᶠ[𝓞 F, F]),
      (∀ i j, k_sl.1 i j ∈ integralAdeles (𝓞 F) F) ∧
      (∀ i j, (k_sl⁻¹).1 i j ∈ integralAdeles (𝓞 F) F) ∧
      M = k_sl * slDiag δ * slUpperRight β := by
  obtain ⟨k₀, _, hB_inv⟩ := exists_raisesDegree_mul_integralGL F ![1, 0] (M.1)⁻¹
  let k_gl : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := integralGL F (Fin 2) k₀
  have hk_range := (mem_range_integralGL_iff (R := 𝓞 F) (K := F)).mp ⟨k₀, rfl⟩
  have hdet_int : (k_gl.det : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F ∧
      ((k_gl.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    have h1 : ∀ A : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
        (∀ i j, A.1 i j ∈ integralAdeles (𝓞 F) F) → (A.det : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
      fun A hA ↦ by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hA 0 0) (hA 1 1))
          (Subalgebra.mul_mem _ (hA 0 1) (hA 1 0))
    exact ⟨h1 k_gl hk_range.1, by simpa using h1 k_gl⁻¹ hk_range.2⟩
  let k_sl : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    ⟨(k_gl * diagGL k_gl.det⁻¹ 1).1, by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
        ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul]
      have hdetD : (diagGL k_gl.det⁻¹ (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).det = k_gl.det⁻¹ := by
        apply Units.ext; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGL]
      rw [hdetD, mul_inv_cancel, Units.val_one]⟩
  have hd_inv_mat : (diagGL k_gl.det⁻¹ (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).1 =
      !![((k_gl.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
    refine Matrix.ext fun i1 j1 ↦ ?_
    fin_cases i1 <;> fin_cases j1 <;> simp [diagGL]
  have hd_mat : (diagGL k_gl.det (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).1 = !![(k_gl.det : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
    refine Matrix.ext fun i1 j1 ↦ ?_
    fin_cases i1 <;> fin_cases j1 <;> simp [diagGL]
  have hdiag_mul (a b : 𝔸ᶠ[𝓞 F, F]ˣ) :
      diagGL a (1 : 𝔸ᶠ[𝓞 F, F]ˣ) * diagGL b 1 = diagGL (a * b) 1 := by
    apply Units.ext; refine Matrix.ext fun i1 j1 ↦ ?_
    fin_cases i1 <;> fin_cases j1 <;> simp [diagGL]
  have hdiag_one : diagGL (1 : 𝔸ᶠ[𝓞 F, F]ˣ) 1 = 1 := by
    apply Units.ext; refine Matrix.ext fun i1 j1 ↦ ?_
    fin_cases i1 <;> fin_cases j1 <;> simp [diagGL]
  have hk_range' : (∀ i j : Fin 2, k_gl.1 i j ∈ integralAdeles (𝓞 F) F) ∧
      ∀ i j : Fin 2, (k_gl⁻¹).1 i j ∈ integralAdeles (𝓞 F) F := hk_range
  have hk_sl_int : ∀ i j, k_sl.1 i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by
    change (k_gl.1 * (diagGL k_gl.det⁻¹ (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).1) i j ∈ _
    rw [hd_inv_mat, Matrix.mul_apply, Fin.sum_univ_two]
    match j with
    | 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero]
      exact Subalgebra.mul_mem _ (hk_range'.1 i 0) hdet_int.2
    | 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_add, mul_one]
      exact hk_range'.1 i 1
  have hk_sl_inv_int : ∀ i j, (k_sl⁻¹).1 i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by
    have hk_toGL : Matrix.SpecialLinearGroup.toGL k_sl = k_gl * diagGL k_gl.det⁻¹ 1 := Units.ext rfl
    have hinv : (k_sl⁻¹).1 = (diagGL k_gl.det 1).1 * (k_gl⁻¹).1 := by
      have hm := congrArg Units.val (map_inv Matrix.SpecialLinearGroup.toGL k_sl)
      rw [hk_toGL, mul_inv_rev] at hm
      have hd_inv : (diagGL k_gl.det⁻¹ (1 : 𝔸ᶠ[𝓞 F, F]ˣ))⁻¹ = diagGL k_gl.det 1 := by
        apply inv_eq_of_mul_eq_one_right; rw [hdiag_mul, inv_mul_cancel, hdiag_one]
      rw [hd_inv, Matrix.GeneralLinearGroup.coe_mul] at hm
      exact hm
    rw [hinv, hd_mat, Matrix.mul_apply, Fin.sum_univ_two]
    match i with
    | 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero]
      exact Subalgebra.mul_mem _ hdet_int.1 (hk_range'.2 0 j)
    | 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add, one_mul]
      exact hk_range'.2 1 j
  let M_gl : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := Matrix.SpecialLinearGroup.toGL M
  let B_inv : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    (M.1⁻¹ * (integralGL F (Fin 2) k₀).val)⁻¹
  have hB_inv_eq : B_inv = (k_gl⁻¹).1 * M.1 := by
    have hm1 : M.1⁻¹ = (M_gl⁻¹).1 := by
      refine Matrix.inv_eq_right_inv ?_
      change M_gl.1 * (M_gl⁻¹).1 = 1
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    dsimp only [B_inv, k_gl]
    rw [hm1, ← Matrix.GeneralLinearGroup.coe_mul]
    refine Matrix.inv_eq_right_inv ?_
    change (M_gl⁻¹ * integralGL F (Fin 2) k₀).1 * ((integralGL F (Fin 2) k₀)⁻¹ * M_gl).1 = 1
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_assoc, ← mul_assoc (integralGL F (Fin 2) k₀),
      mul_inv_cancel, one_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hB10 : B_inv 1 0 = 0 :=
    hB_inv.apply_eq_zero (r := 1) (s := 0) (by decide : (![1, 0] : Fin 2 → ℤ) 1 < (![1, 0] : Fin 2 → ℤ) 0 + 0)
  let b_mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagGL k_gl.det 1).1 * B_inv
  have hb_det : b_mat.det = 1 := by
    rw [Matrix.det_mul, hB_inv_eq, Matrix.det_mul]
    have hd1 : (diagGL k_gl.det (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).1.det = (k_gl.det : 𝔸ᶠ[𝓞 F, F]) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGL]
    have hk_det : (k_gl⁻¹).1.det = ((k_gl.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv]
    rw [hd1, hk_det, M.2, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hb10 : b_mat 1 0 = 0 := by
    dsimp only [b_mat]; rw [Matrix.mul_apply, Fin.sum_univ_two, hB10]; simp [diagGL]
  have hb_prod : b_mat 0 0 * b_mat 1 1 = 1 := by
    have hd := hb_det
    rw [Matrix.det_fin_two, hb10, mul_zero, sub_zero] at hd
    exact hd
  let δ : 𝔸ᶠ[𝓞 F, F]ˣ := ⟨b_mat 0 0, b_mat 1 1, hb_prod, by rwa [mul_comm]⟩
  let β : 𝔸ᶠ[𝓞 F, F] := ((δ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * b_mat 0 1
  refine ⟨k_sl, δ, β, hk_sl_int, hk_sl_inv_int, Subtype.ext ?_⟩
  have hb_eq : b_mat = (slDiag δ * slUpperRight β).1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> dsimp only [δ, β, slDiag, slUpperRight]
    · change b_mat 0 0 = b_mat 0 0 * 1 + 0 * 0; rw [mul_one, zero_mul, add_zero]
    · change b_mat 0 1 = b_mat 0 0 * (b_mat 1 1 * b_mat 0 1) + 0 * 1
      rw [zero_mul, add_zero, ← mul_assoc, hb_prod, one_mul]
    · change b_mat 1 0 = 0 * 1 + b_mat 1 1 * 0; rw [hb10, mul_zero, zero_mul, add_zero]
    · change b_mat 1 1 = 0 * (b_mat 1 1 * b_mat 0 1) + b_mat 1 1 * 1; rw [zero_mul, zero_add, mul_one]
  rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul, ← hb_eq]
  change M.1 = (k_gl * diagGL k_gl.det⁻¹ 1).1 * ((diagGL k_gl.det 1).1 * B_inv)
  rw [hB_inv_eq]
  have h1 : (k_gl * diagGL k_gl.det⁻¹ (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).1 * (diagGL k_gl.det 1).1 = k_gl.1 := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul,
      hdiag_mul, inv_mul_cancel, hdiag_one, Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
  rw [← Matrix.mul_assoc _ (diagGL k_gl.det 1).1, h1, ← Matrix.mul_assoc,
    ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_mul]

end Iwasawa

end Lib.HilbertModularForms.Silliman.Theta
