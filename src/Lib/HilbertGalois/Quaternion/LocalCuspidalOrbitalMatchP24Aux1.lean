module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP23
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma diag_centralizer_iff (v₀ : New.FinPlace F)
    {u₁ u₂ : (New.LocField v₀)ˣ} (hne : u₁ ≠ u₂)
    (h : GL (Fin 2) (New.LocField v₀)) :
    h ∈ Subgroup.centralizer ({upperMat (New.LocField v₀) u₁ u₂ 0} : Set _) ↔
      ∃ a d : (New.LocField v₀)ˣ, h = upperMat (New.LocField v₀) a d 0 := by
  let K := New.LocField v₀
  let G := GL (Fin 2) K
  let γ₀ := upperMat K u₁ u₂ 0
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hh
    have hcomm := (hh γ₀ rfl).symm
    have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) hcomm
    have h10 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 1 0) hcomm
    change (h.1 * γ₀.1) 0 1 = (γ₀.1 * h.1) 0 1 at h01
    change (h.1 * γ₀.1) 1 0 = (γ₀.1 * h.1) 1 0 at h10
    simp only [γ₀, upperMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] at h01 h10
    have hne_u : u₁.1 - u₂.1 ≠ 0 := sub_ne_zero.mpr (fun heq => hne (Units.ext heq))
    have hh01 : h.1 0 1 = 0 := by
      have hp : h.1 0 1 * (u₁.1 - u₂.1) = 0 := by linear_combination -h01
      exact (mul_eq_zero.mp hp).resolve_right hne_u
    have hh10 : h.1 1 0 = 0 := by
      have hp : h.1 1 0 * (u₁.1 - u₂.1) = 0 := by linear_combination h10
      exact (mul_eq_zero.mp hp).resolve_right hne_u
    have hdet : h.1 0 0 * h.1 1 1 ≠ 0 := by
      have hd : (h.det : K) = h.1 0 0 * h.1 1 1 := by
        change h.1.det = _; rw [Matrix.det_fin_two, hh01, hh10]; ring
      rw [← hd]; exact h.det.ne_zero
    refine ⟨Units.mk0 (h.1 0 0) (left_ne_zero_of_mul hdet),
      Units.mk0 (h.1 1 1) (right_ne_zero_of_mul hdet), Units.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat, hh01, hh10]
  · rintro ⟨a, d, rfl⟩ x hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    change (γ₀.1 * (upperMat K a d 0).1) i j = ((upperMat K a d 0).1 * γ₀.1) i j
    fin_cases i <;> fin_cases j <;>
      simp [γ₀, upperMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NumberField.IsTotallyReal F] in
lemma diag_n_rep_inv_conj (v₀ : New.FinPlace F) (r : ℕ) (a d : (New.LocField v₀)ˣ) :
    let K := New.LocField v₀
    let ϖ : K := New.uniformizer v₀
    let n_rep : GL (Fin 2) K := upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))
    n_rep⁻¹ * upperMat K a d 0 * n_rep =
      upperMat K a d ((a.1 - d.1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))) := by
  intro K ϖ n_rep
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  change ((n_rep⁻¹).1 * (upperMat K a d 0).1 * n_rep.1) i j =
    (upperMat K a d ((a.1 - d.1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ))))).1 i j
  have hinv : (n_rep⁻¹).1 = (upperMat K 1 1 (-(if r = 0 then (0 : K) else ϖ ^ (-(r : ℤ))))).1 := by
    dsimp only [n_rep]
    rw [upperMat_inv]
    simp
  rw [hinv]
  fin_cases i <;> fin_cases j <;>
    simp [n_rep, upperMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    by_cases hr : r = 0 <;> simp [hr]; ring

omit [NumberField.IsTotallyReal F] in
lemma diag_upperMat_mem_K_tree_iff (v₀ : New.FinPlace F)
    (a d : (New.LocField v₀)ˣ) (x : New.LocField v₀) :
    upperMat (New.LocField v₀) a d x ∈ K_tree v₀ ↔
      Valued.v (a.1 / d.1) = 1 ∧ Valued.v (x / d.1) ≤ 1 := by
  let K := New.LocField v₀
  rw [mem_K_tree_iff]
  constructor
  · rintro ⟨c, k₀, hk₀, h_eq⟩
    have hk0_eq : k₀ = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ * upperMat K a d x := by
      rw [h_eq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hk0_inv_eq : k₀⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c * upperMat K a⁻¹ d⁻¹ (-(a.inv * x * d.inv)) := by
      have hzc := Subgroup.mem_center_iff.mp ((mem_center_gl2_iff _).mpr ⟨c, rfl⟩)
        (upperMat K a⁻¹ d⁻¹ (-(a.inv * x * d.inv)))
      have hinv_u := upperMat_inv a d x
      rw [hk0_eq, _root_.mul_inv_rev, ← map_inv, inv_inv, hinv_u, hzc]
    have hk0_int := New.mem_intGL.mp hk₀
    have ha_le : Valued.v (c.inv * a.1) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 0 0
    have ha_inv : Valued.v (c.1 * a.inv) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_inv_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.2 0 0
    have hd_le : Valued.v (c.inv * d.1) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 1 1
    have hd_inv : Valued.v (c.1 * d.inv) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_inv_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.2 1 1
    have hx_le : Valued.v (c.inv * x) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 0 1
    have hca : Valued.v (c.inv * a.1) = 1 := by
      refine le_antisymm ha_le ?_
      have hmul1 : (c.inv * a.1) * (c.1 * a.inv) = 1 := by
        calc c.inv * a.1 * (c.1 * a.inv) = (c.inv * c.1) * (a.1 * a.inv) := by ring
          _ = 1 := by rw [c.inv_val, a.val_inv, mul_one]
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((c.inv * a.1) * (c.1 * a.inv)) := by rw [hmul1, map_one]
        _ = Valued.v (c.inv * a.1) * Valued.v (c.1 * a.inv) := map_mul _ _ _
        _ ≤ Valued.v (c.inv * a.1) * 1 := mul_le_mul_of_nonneg_left ha_inv zero_le
        _ = Valued.v (c.inv * a.1) := mul_one _
    have hcd : Valued.v (c.inv * d.1) = 1 := by
      refine le_antisymm hd_le ?_
      have hmul1 : (c.inv * d.1) * (c.1 * d.inv) = 1 := by
        calc c.inv * d.1 * (c.1 * d.inv) = (c.inv * c.1) * (d.1 * d.inv) := by ring
          _ = 1 := by rw [c.inv_val, d.val_inv, mul_one]
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((c.inv * d.1) * (c.1 * d.inv)) := by rw [hmul1, map_one]
        _ = Valued.v (c.inv * d.1) * Valued.v (c.1 * d.inv) := map_mul _ _ _
        _ ≤ Valued.v (c.inv * d.1) * 1 := mul_le_mul_of_nonneg_left hd_inv zero_le
        _ = Valued.v (c.inv * d.1) := mul_one _
    constructor
    · rw [show a.1 / d.1 = (c.inv * a.1) / (c.inv * d.1) by
        rw [Units.inv_eq_val_inv]; field_simp [c.ne_zero, d.ne_zero],
        map_div₀, hca, hcd, div_one]
    · rw [show x / d.1 = (c.inv * x) / (c.inv * d.1) by
        rw [Units.inv_eq_val_inv]; field_simp [c.ne_zero, d.ne_zero],
        map_div₀, hcd, div_one]
      exact hx_le
  · rintro ⟨had, hxd⟩
    let k₀ := upperMat K (a * d⁻¹) 1 (x / d.1)
    refine ⟨d, k₀, ?_, ?_⟩
    · rw [New.mem_intGL]
      have ha_d : Valued.v (a.1 * d.inv) = 1 := by simpa [div_eq_mul_inv] using had
      have hd_a : Valued.v (d.1 * a.inv) = 1 := by
        have h1 : (a.1 * d.inv) * (d.1 * a.inv) = 1 := by
          calc a.1 * d.inv * (d.1 * a.inv) = (a.1 * a.inv) * (d.inv * d.1) := by ring
            _ = 1 := by rw [a.val_inv, d.inv_val, mul_one]
        have h2 : Valued.v (a.1 * d.inv) * Valued.v (d.1 * a.inv) = 1 := by
          rw [← map_mul, h1, map_one]
        rw [ha_d, one_mul] at h2; exact h2
      have ha_d' : Valued.v (a.1 * d.1⁻¹) ≤ 1 := by
        rw [Units.inv_eq_val_inv, Units.val_inv_eq_inv_val] at ha_d; exact ha_d.le
      have hd_a' : Valued.v (d.1 * a.1⁻¹) ≤ 1 := by
        rw [Units.inv_eq_val_inv, Units.val_inv_eq_inv_val] at hd_a; exact hd_a.le
      have hxa' : Valued.v (-((d.1 * a.1⁻¹) * (x / d.1))) ≤ 1 := by
        rw [Valuation.map_neg, map_mul]
        calc Valued.v (d.1 * a.1⁻¹) * Valued.v (x / d.1)
            ≤ 1 * 1 := mul_le_mul' hd_a' hxd
          _ = 1 := mul_one _
      constructor
      · intro i j; fin_cases i <;> fin_cases j
        · exact New.mem_LocInt.mpr (by simpa [k₀, upperMat] using ha_d')
        · exact New.mem_LocInt.mpr (by simpa [k₀, upperMat] using hxd)
        · simp [k₀, upperMat]
        · simp [k₀, upperMat]
      · intro i j; fin_cases i <;> fin_cases j
        · exact New.mem_LocInt.mpr (by simpa [k₀, upperMat, Units.inv_eq_val_inv, Units.val_mul] using hd_a')
        · exact New.mem_LocInt.mpr (by simpa [k₀, upperMat, Units.inv_eq_val_inv, Units.val_mul] using hxa')
        · simp [k₀, upperMat]
        · simp [k₀, upperMat]
    · apply Units.ext; refine Matrix.ext fun i j => ?_
      simp only [_root_.Units.val_mul]
      fin_cases i <;> fin_cases j <;>
        rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
        dsimp [k₀, upperMat, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] <;>
        simp only [Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, zero_mul, add_zero, zero_add]
      · rw [Units.val_inv_eq_inv_val, mul_left_comm, mul_inv_cancel₀ d.ne_zero, mul_one]
      · exact (mul_div_cancel₀ x d.ne_zero).symm

omit [NumberField.IsTotallyReal F] in
lemma diag_doubleCoset_inv_eq (v₀ : New.FinPlace F)
    {u₁ u₂ : (New.LocField v₀)ˣ} (hne : u₁ ≠ u₂)
    (g₁ g₂ : GL (Fin 2) (New.LocField v₀))
    (h : let G := GL (Fin 2) (New.LocField v₀)
      let Z : Subgroup G := Subgroup.centralizer {upperMat (New.LocField v₀) u₁ u₂ 0}
      DoubleCoset.mk Z (K_tree v₀) g₁ = DoubleCoset.mk Z (K_tree v₀) g₂) :
    max (Valued.v (g₁.1 0 0)) (Valued.v (g₁.1 0 1)) *
        max (Valued.v (g₁.1 1 0)) (Valued.v (g₁.1 1 1)) / Valued.v (g₁.det : New.LocField v₀) =
      max (Valued.v (g₂.1 0 0)) (Valued.v (g₂.1 0 1)) *
        max (Valued.v (g₂.1 1 0)) (Valued.v (g₂.1 1 1)) / Valued.v (g₂.det : New.LocField v₀) := by
  dsimp only at h
  let K := New.LocField v₀
  let G := GL (Fin 2) K
  obtain ⟨h₀, hh₀, k₀, hk₀, rfl⟩ := DoubleCoset.eq.mp h
  obtain ⟨a, d, rfl⟩ := (diag_centralizer_iff v₀ hne h₀).mp hh₀
  obtain ⟨c, k₁, hk₁, rfl⟩ := (mem_K_tree_iff k₀).mp hk₀
  have hk₁_int := New.mem_intGL.mp hk₁
  have hdet_k₁ : Valued.v (k₁.det : K) = 1 := by
    have h1 : Valued.v (k₁.det : K) ≤ 1 := by
      change Valued.v k₁.1.det ≤ 1
      rw [Matrix.det_fin_two]
      exact (Valuation.map_sub _ _ _).trans (max_le
        (by rw [map_mul]; exact mul_le_one' (hk₁_int.1 0 0) (hk₁_int.1 1 1))
        (by rw [map_mul]; exact mul_le_one' (hk₁_int.1 0 1) (hk₁_int.1 1 0)))
    have h2 : Valued.v ((k₁⁻¹).det : K) ≤ 1 := by
      change Valued.v (k₁⁻¹).1.det ≤ 1
      rw [Matrix.det_fin_two]
      exact (Valuation.map_sub _ _ _).trans (max_le
        (by rw [map_mul]; exact mul_le_one' (hk₁_int.2 0 0) (hk₁_int.2 1 1))
        (by rw [map_mul]; exact mul_le_one' (hk₁_int.2 0 1) (hk₁_int.2 1 0)))
    have hmul1 : Valued.v (k₁.det : K) * Valued.v ((k₁⁻¹).det : K) = 1 := by
      rw [← map_mul Valued.v, ← _root_.Units.val_mul, ← map_mul Matrix.GeneralLinearGroup.det,
        mul_inv_cancel, map_one, Units.val_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (k₁.det : K) * Valued.v ((k₁⁻¹).det : K) := hmul1.symm
      _ ≤ Valued.v (k₁.det : K) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
      _ = Valued.v (k₁.det : K) := mul_one _
  have hrow_k₁ (w₀ w₁ : K) :
      max (Valued.v (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0)) (Valued.v (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1)) =
        max (Valued.v w₀) (Valued.v w₁) := by
    apply le_antisymm
    · refine max_le ?_ ?_ <;>
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;>
        rw [map_mul]
      · exact (mul_le_mul_of_nonneg_left (hk₁_int.1 0 0) zero_le).trans_eq (mul_one _) |>.trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_left (hk₁_int.1 1 0) zero_le).trans_eq (mul_one _) |>.trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonneg_left (hk₁_int.1 0 1) zero_le).trans_eq (mul_one _) |>.trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_left (hk₁_int.1 1 1) zero_le).trans_eq (mul_one _) |>.trans (le_max_right _ _)
    · have hw0 : w₀ = (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 0 +
          (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 0 := by
        have e00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) (mul_inv_cancel k₁)
        have e10 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 1 0) (mul_inv_cancel k₁)
        change (k₁.1 * k₁⁻¹.1) 0 0 = (1 : Matrix (Fin 2) (Fin 2) K) 0 0 at e00
        change (k₁.1 * k₁⁻¹.1) 1 0 = (1 : Matrix (Fin 2) (Fin 2) K) 1 0 at e10
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at e00 e10
        calc w₀ = w₀ * 1 + w₁ * 0 := by ring
          _ = w₀ * (k₁.1 0 0 * k₁⁻¹.1 0 0 + k₁.1 0 1 * k₁⁻¹.1 1 0) +
              w₁ * (k₁.1 1 0 * k₁⁻¹.1 0 0 + k₁.1 1 1 * k₁⁻¹.1 1 0) := by rw [e00, e10]; rfl
          _ = (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 0 +
              (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 0 := by ring
      have hw1 : w₁ = (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 1 +
          (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 1 := by
        have e01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) (mul_inv_cancel k₁)
        have e11 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 1 1) (mul_inv_cancel k₁)
        change (k₁.1 * k₁⁻¹.1) 0 1 = (1 : Matrix (Fin 2) (Fin 2) K) 0 1 at e01
        change (k₁.1 * k₁⁻¹.1) 1 1 = (1 : Matrix (Fin 2) (Fin 2) K) 1 1 at e11
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at e01 e11
        calc w₁ = w₀ * 0 + w₁ * 1 := by ring
          _ = w₀ * (k₁.1 0 0 * k₁⁻¹.1 0 1 + k₁.1 0 1 * k₁⁻¹.1 1 1) +
              w₁ * (k₁.1 1 0 * k₁⁻¹.1 0 1 + k₁.1 1 1 * k₁⁻¹.1 1 1) := by rw [e01, e11]; rfl
          _ = (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 1 +
              (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 1 := by ring
      refine max_le ?_ ?_
      · calc Valued.v w₀ = Valued.v ((w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 0 +
              (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 0) := congrArg Valued.v hw0
          _ ≤ max (Valued.v ((w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 0))
                (Valued.v ((w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 0)) := Valuation.map_add _ _ _
          _ ≤ max (Valued.v (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0)) (Valued.v (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1)) := by
              refine max_le ?_ ?_ <;> rw [map_mul]
              · exact (mul_le_mul_of_nonneg_left (hk₁_int.2 0 0) zero_le).trans_eq (mul_one _) |>.trans (le_max_left _ _)
              · exact (mul_le_mul_of_nonneg_left (hk₁_int.2 1 0) zero_le).trans_eq (mul_one _) |>.trans (le_max_right _ _)
      · calc Valued.v w₁ = Valued.v ((w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 1 +
              (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 1) := congrArg Valued.v hw1
          _ ≤ max (Valued.v ((w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0) * k₁⁻¹.1 0 1))
                (Valued.v ((w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1) * k₁⁻¹.1 1 1)) := Valuation.map_add _ _ _
          _ ≤ max (Valued.v (w₀ * k₁.1 0 0 + w₁ * k₁.1 1 0)) (Valued.v (w₀ * k₁.1 0 1 + w₁ * k₁.1 1 1)) := by
              refine max_le ?_ ?_ <;> rw [map_mul]
              · exact (mul_le_mul_of_nonneg_left (hk₁_int.2 0 1) zero_le).trans_eq (mul_one _) |>.trans (le_max_left _ _)
              · exact (mul_le_mul_of_nonneg_left (hk₁_int.2 1 1) zero_le).trans_eq (mul_one _) |>.trans (le_max_right _ _)
  have hprod_mat (i j : Fin 2) :
      (upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 i j =
        (if i = 0 then a.1 else d.1) * c.1 * (g₁.1 i 0 * k₁.1 0 j + g₁.1 i 1 * k₁.1 1 j) := by
    have hmat_mul : (upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 =
        (upperMat K a d 0).1 * g₁.1 * ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).1 * k₁.1) := by
      rw [_root_.Units.val_mul, _root_.Units.val_mul, _root_.Units.val_mul]
    have h_upper : (upperMat K a d 0).1 = !![a.1, 0; 0, d.1] := rfl
    have h_scalar : (Matrix.GeneralLinearGroup.scalar (Fin 2) c).1 = Matrix.scalar (Fin 2) c.1 := rfl
    rw [hmat_mul, h_upper, h_scalar]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceEq, ↓reduceIte] <;>
      ring
  have hmax0 : max (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 0 0))
      (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 0 1)) =
      Valued.v (a.1 * c.1) * max (Valued.v (g₁.1 0 0)) (Valued.v (g₁.1 0 1)) := by
    calc max (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 0 0))
          (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 0 1))
        = max (Valued.v ((a.1 * c.1) * (g₁.1 0 0 * k₁.1 0 0 + g₁.1 0 1 * k₁.1 1 0)))
            (Valued.v ((a.1 * c.1) * (g₁.1 0 0 * k₁.1 0 1 + g₁.1 0 1 * k₁.1 1 1))) := by
          rw [hprod_mat 0 0, hprod_mat 0 1]; simp only [↓reduceIte]
      _ = max (Valued.v (a.1 * c.1) * Valued.v (g₁.1 0 0 * k₁.1 0 0 + g₁.1 0 1 * k₁.1 1 0))
            (Valued.v (a.1 * c.1) * Valued.v (g₁.1 0 0 * k₁.1 0 1 + g₁.1 0 1 * k₁.1 1 1)) := by
          rw [map_mul Valued.v (a.1 * c.1), map_mul Valued.v (a.1 * c.1)]
      _ = Valued.v (a.1 * c.1) * max (Valued.v (g₁.1 0 0 * k₁.1 0 0 + g₁.1 0 1 * k₁.1 1 0))
            (Valued.v (g₁.1 0 0 * k₁.1 0 1 + g₁.1 0 1 * k₁.1 1 1)) :=
          val_mul_max _ _ _
      _ = Valued.v (a.1 * c.1) * max (Valued.v (g₁.1 0 0)) (Valued.v (g₁.1 0 1)) := by
          rw [hrow_k₁]
  have hmax1 : max (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 1 0))
      (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 1 1)) =
      Valued.v (d.1 * c.1) * max (Valued.v (g₁.1 1 0)) (Valued.v (g₁.1 1 1)) := by
    calc max (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 1 0))
          (Valued.v ((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).1 1 1))
        = max (Valued.v ((d.1 * c.1) * (g₁.1 1 0 * k₁.1 0 0 + g₁.1 1 1 * k₁.1 1 0)))
            (Valued.v ((d.1 * c.1) * (g₁.1 1 0 * k₁.1 0 1 + g₁.1 1 1 * k₁.1 1 1))) := by
          rw [hprod_mat 1 0, hprod_mat 1 1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      _ = max (Valued.v (d.1 * c.1) * Valued.v (g₁.1 1 0 * k₁.1 0 0 + g₁.1 1 1 * k₁.1 1 0))
            (Valued.v (d.1 * c.1) * Valued.v (g₁.1 1 0 * k₁.1 0 1 + g₁.1 1 1 * k₁.1 1 1)) := by
          rw [map_mul Valued.v (d.1 * c.1), map_mul Valued.v (d.1 * c.1)]
      _ = Valued.v (d.1 * c.1) * max (Valued.v (g₁.1 1 0 * k₁.1 0 0 + g₁.1 1 1 * k₁.1 1 0))
            (Valued.v (g₁.1 1 0 * k₁.1 0 1 + g₁.1 1 1 * k₁.1 1 1)) :=
          val_mul_max _ _ _
      _ = Valued.v (d.1 * c.1) * max (Valued.v (g₁.1 1 0)) (Valued.v (g₁.1 1 1)) := by
          rw [hrow_k₁]
  have hdet_eq : Valued.v (((upperMat K a d 0 * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁)).det : K)) =
      Valued.v (a.1 * c.1) * Valued.v (d.1 * c.1) * Valued.v (g₁.det : K) := by
    rw [map_mul (Matrix.GeneralLinearGroup.det), map_mul (Matrix.GeneralLinearGroup.det),
      map_mul (Matrix.GeneralLinearGroup.det), _root_.Units.val_mul, _root_.Units.val_mul,
      _root_.Units.val_mul, map_mul Valued.v, map_mul Valued.v, map_mul Valued.v, hdet_k₁, mul_one]
    have hdu : ((upperMat K a d 0).det : K) = a.1 * d.1 := by
      change (upperMat K a d 0).1.det = _; rw [Matrix.det_fin_two]; simp [upperMat]
    have hdc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : K) = c.1 * c.1 := by
      change (Matrix.GeneralLinearGroup.scalar (Fin 2) c).1.det = _
      rw [Matrix.det_fin_two]
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    rw [hdu, hdc, map_mul Valued.v, map_mul Valued.v, map_mul Valued.v, map_mul Valued.v]
    ac_rfl
  rw [hmax0, hmax1, hdet_eq]
  have h_nz1 : Valued.v (a.1 * c.1) ≠ 0 := Valued.v.ne_zero_iff.mpr (mul_ne_zero a.ne_zero c.ne_zero)
  have h_nz2 : Valued.v (d.1 * c.1) ≠ 0 := Valued.v.ne_zero_iff.mpr (mul_ne_zero d.ne_zero c.ne_zero)
  field_simp [h_nz1, h_nz2]

end SplitVanish

end Lib.HilbertGalois.LCO
