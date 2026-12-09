module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24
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
lemma parab_centralizer_iff (v₀ : New.FinPlace F) (c : (New.LocField v₀)ˣ)
    (h : GL (Fin 2) (New.LocField v₀)) :
    h ∈ Subgroup.centralizer ({upperMat (New.LocField v₀) c c 1} : Set _) ↔
      ∃ a : (New.LocField v₀)ˣ, ∃ b : New.LocField v₀, h = upperMat (New.LocField v₀) a a b := by
  let K := New.LocField v₀
  let G := GL (Fin 2) K
  let γ₀ := upperMat K c c 1
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hh
    have hcomm := (hh γ₀ rfl).symm
    have h01 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 1) hcomm
    have h10 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 1 0) hcomm
    change (h.1 * γ₀.1) 0 1 = (γ₀.1 * h.1) 0 1 at h01
    change (h.1 * γ₀.1) 1 0 = (γ₀.1 * h.1) 1 0 at h10
    simp only [γ₀, upperMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      mul_one, one_mul] at h01 h10
    have hh10 : h.1 1 0 = 0 := by
      have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) hcomm
      change (h.1 * γ₀.1) 0 0 = (γ₀.1 * h.1) 0 0 at h00
      simp only [γ₀, upperMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, one_mul] at h00
      linear_combination -h00
    have hh00_11 : h.1 0 0 = h.1 1 1 := by linear_combination h01
    have hdet : h.1 0 0 * h.1 1 1 ≠ 0 := by
      have hd : (h.det : K) = h.1 0 0 * h.1 1 1 := by
        change h.1.det = _; rw [Matrix.det_fin_two, hh10]; ring
      rw [← hd]; exact h.det.ne_zero
    refine ⟨Units.mk0 (h.1 0 0) (left_ne_zero_of_mul hdet), h.1 0 1, Units.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat, hh00_11, hh10]
  · rintro ⟨a, b, rfl⟩ x hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    change (γ₀.1 * (upperMat K a a b).1) i j = ((upperMat K a a b).1 * γ₀.1) i j
    fin_cases i <;> fin_cases j <;>
      simp [γ₀, upperMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NumberField.IsTotallyReal F] in
lemma parab_p_rep_inv_conj (v₀ : New.FinPlace F) (m : ℤ) (a : (New.LocField v₀)ˣ)
    (b : New.LocField v₀) :
    let K := New.LocField v₀
    let ϖ : K := New.uniformizer v₀
    (aMat v₀ m 0)⁻¹ * upperMat K a a b * aMat v₀ m 0 = upperMat K a a (ϖ ^ (-m) * b) := by
  intro K ϖ
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  change (((aMat v₀ m 0)⁻¹).1 * (upperMat K a a b).1 * (aMat v₀ m 0).1) i j =
    (upperMat K a a (ϖ ^ (-m) * b)).1 i j
  have hinv : ((aMat v₀ m 0)⁻¹).1 =
      (upperMat K (Units.mk0 (ϖ ^ m) (zpow_ne_zero m hϖ_ne))⁻¹ 1 0).1 := by
    dsimp only [aMat, ϖ]
    rw [upperMat_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperMat]
  rw [hinv]
  fin_cases i <;> fin_cases j <;>
    simp [aMat, upperMat, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [ϖ]
  rw [mul_comm _ a.1, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero m hϖ_ne), mul_one]

omit [NumberField.IsTotallyReal F] in
lemma parab_upperMat_mem_K_tree_iff (v₀ : New.FinPlace F)
    (a : (New.LocField v₀)ˣ) (b : New.LocField v₀) :
    upperMat (New.LocField v₀) a a b ∈ K_tree v₀ ↔ Valued.v (b / a.1) ≤ 1 := by
  let K := New.LocField v₀
  rw [mem_K_tree_iff]
  constructor
  · rintro ⟨d, k₀, hk₀, h_eq⟩
    have hk0_eq : k₀ = Matrix.GeneralLinearGroup.scalar (Fin 2) d⁻¹ * upperMat K a a b := by
      rw [h_eq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hk0_inv_eq : k₀⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) d * upperMat K a⁻¹ a⁻¹ (-(a.inv * b * a.inv)) := by
      have hzc := Subgroup.mem_center_iff.mp ((mem_center_gl2_iff _).mpr ⟨d, rfl⟩)
        (upperMat K a⁻¹ a⁻¹ (-(a.inv * b * a.inv)))
      have hinv_u := upperMat_inv a a b
      rw [hk0_eq, _root_.mul_inv_rev, ← map_inv, inv_inv, hinv_u, hzc]
    have hk0_int := New.mem_intGL.mp hk₀
    have ha_le : Valued.v (d.inv * a.1) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 0 0
    have ha_inv : Valued.v (d.1 * a.inv) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_inv_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.2 0 0
    have hb_le : Valued.v (d.inv * b) ≤ 1 := by
      simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 0 1
    have hda : Valued.v (d.inv * a.1) = 1 := by
      refine le_antisymm ha_le ?_
      have hmul1 : (d.inv * a.1) * (d.1 * a.inv) = 1 := by
        calc d.inv * a.1 * (d.1 * a.inv) = (d.inv * d.1) * (a.1 * a.inv) := by ring
          _ = 1 := by rw [d.inv_val, a.val_inv, mul_one]
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v ((d.inv * a.1) * (d.1 * a.inv)) := by rw [hmul1, map_one]
        _ = Valued.v (d.inv * a.1) * Valued.v (d.1 * a.inv) := map_mul _ _ _
        _ ≤ Valued.v (d.inv * a.1) * 1 := mul_le_mul_of_nonneg_left ha_inv zero_le
        _ = Valued.v (d.inv * a.1) := mul_one _
    rw [show b / a.1 = (d.inv * b) / (d.inv * a.1) by
      rw [Units.inv_eq_val_inv]; field_simp [d.ne_zero, a.ne_zero],
      map_div₀, hda, div_one]
    exact hb_le
  · intro hba
    let k₀ := upperMat K 1 1 (b / a.1)
    refine ⟨a, k₀, ?_, ?_⟩
    · rw [New.mem_intGL]
      have hba' : Valued.v b / Valued.v a.1 ≤ 1 := by rwa [← map_div₀]
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
        simp [New.mem_LocInt, k₀, upperMat, hba']
    · apply Units.ext; refine Matrix.ext fun i j => ?_
      simp only [_root_.Units.val_mul]
      fin_cases i <;> fin_cases j <;>
        rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
        dsimp [k₀, upperMat, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] <;>
        simp only [Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, zero_mul, add_zero, zero_add]
      exact (mul_div_cancel₀ b a.ne_zero).symm

omit [NumberField.IsTotallyReal F] in
lemma parab_doubleCoset_inv_eq (v₀ : New.FinPlace F) (c : (New.LocField v₀)ˣ)
    (g₁ g₂ : GL (Fin 2) (New.LocField v₀))
    (h : let G := GL (Fin 2) (New.LocField v₀)
      let Z : Subgroup G := Subgroup.centralizer {upperMat (New.LocField v₀) c c 1}
      DoubleCoset.mk Z (K_tree v₀) g₁ = DoubleCoset.mk Z (K_tree v₀) g₂) :
    Valued.v (g₁.det : New.LocField v₀) /
        (max (Valued.v (g₁.1 1 0)) (Valued.v (g₁.1 1 1))) ^ 2 =
      Valued.v (g₂.det : New.LocField v₀) /
        (max (Valued.v (g₂.1 1 0)) (Valued.v (g₂.1 1 1))) ^ 2 := by
  dsimp only at h
  let K := New.LocField v₀
  let G := GL (Fin 2) K
  obtain ⟨h₀, hh₀, k₀, hk₀, rfl⟩ := DoubleCoset.eq.mp h
  obtain ⟨a, b, rfl⟩ := (parab_centralizer_iff v₀ c h₀).mp hh₀
  obtain ⟨d, k₁, hk₁, rfl⟩ := (mem_K_tree_iff k₀).mp hk₀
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
  have hrow1_j (j : Fin 2) :
      (upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 j =
        (a.1 * d.1) * (g₁.1 1 0 * k₁.1 0 j + g₁.1 1 1 * k₁.1 1 j) := by
    have hmat_mul : (upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 =
        (upperMat K a a b).1 * g₁.1 * ((Matrix.GeneralLinearGroup.scalar (Fin 2) d).1 * k₁.1) := by
      rw [_root_.Units.val_mul, _root_.Units.val_mul, _root_.Units.val_mul]
    have h_upper : (upperMat K a a b).1 = !![a.1, b; 0, a.1] := rfl
    have h_scalar : (Matrix.GeneralLinearGroup.scalar (Fin 2) d).1 = Matrix.scalar (Fin 2) d.1 := rfl
    rw [hmat_mul, h_upper, h_scalar]
    fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte] <;>
      ring
  have hmax1 : max (Valued.v ((upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 0))
      (Valued.v ((upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 1)) =
      Valued.v (a.1 * d.1) * max (Valued.v (g₁.1 1 0)) (Valued.v (g₁.1 1 1)) := by
    calc max (Valued.v ((upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 0))
          (Valued.v ((upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 1))
        = max (Valued.v ((a.1 * d.1) * (g₁.1 1 0 * k₁.1 0 0 + g₁.1 1 1 * k₁.1 1 0)))
            (Valued.v ((a.1 * d.1) * (g₁.1 1 0 * k₁.1 0 1 + g₁.1 1 1 * k₁.1 1 1))) := by
          rw [hrow1_j 0, hrow1_j 1]
      _ = max (Valued.v (a.1 * d.1) * Valued.v (g₁.1 1 0 * k₁.1 0 0 + g₁.1 1 1 * k₁.1 1 0))
            (Valued.v (a.1 * d.1) * Valued.v (g₁.1 1 0 * k₁.1 0 1 + g₁.1 1 1 * k₁.1 1 1)) := by
          rw [map_mul Valued.v (a.1 * d.1), map_mul Valued.v (a.1 * d.1)]
      _ = Valued.v (a.1 * d.1) * max (Valued.v (g₁.1 1 0 * k₁.1 0 0 + g₁.1 1 1 * k₁.1 1 0))
            (Valued.v (g₁.1 1 0 * k₁.1 0 1 + g₁.1 1 1 * k₁.1 1 1)) :=
          val_mul_max _ _ _
      _ = Valued.v (a.1 * d.1) * max (Valued.v (g₁.1 1 0)) (Valued.v (g₁.1 1 1)) := by
          rw [hrow_k₁]
  have hdet_eq : Valued.v (((upperMat K a a b * g₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).det : K)) =
      (Valued.v (a.1 * d.1)) ^ 2 * Valued.v (g₁.det : K) := by
    rw [map_mul (Matrix.GeneralLinearGroup.det), map_mul (Matrix.GeneralLinearGroup.det),
      map_mul (Matrix.GeneralLinearGroup.det), _root_.Units.val_mul, _root_.Units.val_mul,
      _root_.Units.val_mul, map_mul Valued.v, map_mul Valued.v, map_mul Valued.v, hdet_k₁, mul_one]
    have hdu : ((upperMat K a a b).det : K) = a.1 * a.1 := by
      change (upperMat K a a b).1.det = _; rw [Matrix.det_fin_two]; simp [upperMat]
    have hdc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d).det : K) = d.1 * d.1 := by
      change (Matrix.GeneralLinearGroup.scalar (Fin 2) d).1.det = _
      rw [Matrix.det_fin_two]
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    rw [hdu, hdc, map_mul Valued.v, map_mul Valued.v, map_mul Valued.v, mul_pow, ← sq, ← sq]
    ac_rfl
  rw [hmax1, hdet_eq]
  have h_nz : Valued.v (a.1 * d.1) ≠ 0 := Valued.v.ne_zero_iff.mpr (mul_ne_zero a.ne_zero d.ne_zero)
  rw [mul_pow]
  field_simp [pow_ne_zero 2 h_nz]

end SplitVanish

end Lib.HilbertGalois.LCO
