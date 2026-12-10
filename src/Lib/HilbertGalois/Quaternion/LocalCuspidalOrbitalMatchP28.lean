module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP27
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
section EllMatch

omit [NumberField.IsTotallyReal F] in
lemma gl2_tree_cosets_equiv (v₀ : New.FinPlace F) :
    ∃ e : (Σ m : ℤ, New.LocField v₀ ⧸ locFieldPowSubgroup v₀ m) ≃
        GL (Fin 2) (New.LocField v₀) ⧸ K_tree v₀,
      ∀ m (y : New.LocField v₀),
        e ⟨m, QuotientAddGroup.mk y⟩ = QuotientGroup.mk (aMat v₀ m y) := by
  let K := New.LocField v₀
  let G := GL (Fin 2) K
  let Kt := K_tree v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have h_upper11 (z : K) : upperMat K 1 1 z ∈ Kt ↔ Valued.v z ≤ 1 := by
    rw [mem_K_tree_iff]
    constructor
    · rintro ⟨c, k₀, hk₀, h_eq⟩
      have hk0_eq : k₀ = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ * upperMat K 1 1 z := by
        rw [h_eq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      have hk0_inv_eq : k₀⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * upperMat K 1 1 (-z) := by
        have hzc := Subgroup.mem_center_iff.mp ((mem_center_gl2_iff _).mpr ⟨c, rfl⟩)
          (upperMat K 1 1 (-z))
        have hinv_u := upperMat_inv (1 : Kˣ) 1 z
        rw [inv_one, show -(Units.inv (1 : Kˣ) * z * Units.inv (1 : Kˣ)) = -z by simp] at hinv_u
        rw [hk0_eq, _root_.mul_inv_rev, ← map_inv, inv_inv, hinv_u, hzc]
      have hk0_int := New.mem_intGL.mp hk₀
      have hc_inv : Valued.v c.inv ≤ 1 := by
        simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
          Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 0 0
      have hc_le : Valued.v c.1 ≤ 1 := by
        simpa [New.mem_LocInt, hk0_inv_eq, _root_.Units.val_mul, upperMat,
          Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.2 0 0
      have hcz : Valued.v (c.inv * z) ≤ 1 := by
        simpa [New.mem_LocInt, hk0_eq, _root_.Units.val_mul, upperMat,
          Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
          Matrix.mul_apply, Fin.sum_univ_two] using hk0_int.1 0 1
      have hc1 : Valued.v c.inv = 1 := by
        refine le_antisymm hc_inv ?_
        calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (c.inv * c.1) := by rw [c.inv_val, map_one]
          _ = Valued.v c.inv * Valued.v c.1 := map_mul _ _ _
          _ ≤ Valued.v c.inv * 1 := mul_le_mul_of_nonneg_left hc_le zero_le
          _ = Valued.v c.inv := mul_one _
      rw [map_mul, hc1, one_mul] at hcz
      exact hcz
    · intro hz
      refine ⟨1, upperMat K 1 1 z, ?_, by simp⟩
      rw [New.mem_intGL]
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, upperMat, hz]
  let inv_fn (g : G) : WithZero (Multiplicative ℤ) :=
    Valued.v (g.det : K) / max (Valued.v (g.1 1 0)) (Valued.v (g.1 1 1)) ^ 2
  have hinv_right (g k : G) (hk : k ∈ Kt) : inv_fn (g * k) = inv_fn g := by
    obtain ⟨d, k₁, hk₁, rfl⟩ := (mem_K_tree_iff k).mp hk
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
      · refine max_le ?_ ?_ <;> refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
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
        (g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 j =
          d.1 * (g.1 1 0 * k₁.1 0 j + g.1 1 1 * k₁.1 1 j) := by
      have hmat_mul : (g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 =
          g.1 * ((Matrix.GeneralLinearGroup.scalar (Fin 2) d).1 * k₁.1) := by
        rw [_root_.Units.val_mul, _root_.Units.val_mul]
      have h_scalar : (Matrix.GeneralLinearGroup.scalar (Fin 2) d).1 = Matrix.scalar (Fin 2) d.1 := rfl
      rw [hmat_mul, h_scalar]
      fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
          Fin.reduceEq, ↓reduceIte] <;>
        ring
    have hmax1 : max (Valued.v ((g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 0))
        (Valued.v ((g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 1)) =
        Valued.v d.1 * max (Valued.v (g.1 1 0)) (Valued.v (g.1 1 1)) := by
      calc max (Valued.v ((g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 0))
            (Valued.v ((g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).1 1 1))
          = max (Valued.v (d.1 * (g.1 1 0 * k₁.1 0 0 + g.1 1 1 * k₁.1 1 0)))
              (Valued.v (d.1 * (g.1 1 0 * k₁.1 0 1 + g.1 1 1 * k₁.1 1 1))) := by
            rw [hrow1_j 0, hrow1_j 1]
        _ = max (Valued.v d.1 * Valued.v (g.1 1 0 * k₁.1 0 0 + g.1 1 1 * k₁.1 1 0))
              (Valued.v d.1 * Valued.v (g.1 1 0 * k₁.1 0 1 + g.1 1 1 * k₁.1 1 1)) := by
            rw [map_mul Valued.v d.1, map_mul Valued.v d.1]
        _ = Valued.v d.1 * max (Valued.v (g.1 1 0 * k₁.1 0 0 + g.1 1 1 * k₁.1 1 0))
              (Valued.v (g.1 1 0 * k₁.1 0 1 + g.1 1 1 * k₁.1 1 1)) :=
            val_mul_max _ _ _
        _ = Valued.v d.1 * max (Valued.v (g.1 1 0)) (Valued.v (g.1 1 1)) := by rw [hrow_k₁]
    have hdet_eq : Valued.v ((g * (Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₁)).det : K) =
        Valued.v d.1 ^ 2 * Valued.v (g.det : K) := by
      rw [map_mul (Matrix.GeneralLinearGroup.det), map_mul (Matrix.GeneralLinearGroup.det),
        _root_.Units.val_mul, _root_.Units.val_mul, map_mul Valued.v, map_mul Valued.v, hdet_k₁, mul_one]
      have hdc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d).det : K) = d.1 * d.1 := by
        change (Matrix.GeneralLinearGroup.scalar (Fin 2) d).1.det = _
        rw [Matrix.det_fin_two]
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
      rw [hdc, map_mul Valued.v, ← sq]
      ac_rfl
    dsimp only [inv_fn]
    rw [hmax1, hdet_eq, mul_pow]
    have hd_nz : Valued.v d.1 ≠ 0 := Valued.v.ne_zero_iff.mpr d.ne_zero
    field_simp [pow_ne_zero 2 hd_nz]
  have hinv_a (m : ℤ) (y : K) : inv_fn (aMat v₀ m y) = WithZero.exp (-m) := by
    dsimp only [inv_fn, aMat]
    have hdet : ((upperMat K (Units.mk0 (ϖ ^ m) (zpow_ne_zero m hϖ_ne)) 1 y).det : K) = ϖ ^ m := by
      change (upperMat K _ 1 y).1.det = _; rw [Matrix.det_fin_two]; simp [upperMat]
    rw [hdet, map_zpow₀, hϖ_val, withZero_exp_zpow, show m * -1 = -m from by ring]
    simp [upperMat]
  have ha_eq_iff (m₁ m₂ : ℤ) (y₁ y₂ : K) :
      (QuotientGroup.mk (aMat v₀ m₁ y₁) : G ⧸ Kt) = QuotientGroup.mk (aMat v₀ m₂ y₂) ↔
        ∃ hm : m₁ = m₂, (-y₁ + y₂) ∈ locFieldPowSubgroup v₀ m₁ := by
    constructor
    · intro h
      have hk_mem : (aMat v₀ m₁ y₁)⁻¹ * aMat v₀ m₂ y₂ ∈ Kt := QuotientGroup.eq.mp h
      have hinv_eq : inv_fn (aMat v₀ m₁ y₁) = inv_fn (aMat v₀ m₂ y₂) := by
        rw [← hinv_right _ _ hk_mem]
        congr 1; group
      rw [hinv_a, hinv_a, WithZero.exp_inj] at hinv_eq
      have hm : m₁ = m₂ := by omega
      subst hm
      refine ⟨rfl, ?_⟩
      have hprod : (aMat v₀ m₁ y₁)⁻¹ * aMat v₀ m₁ y₂ = upperMat K 1 1 (ϖ ^ (-m₁) * (y₂ - y₁)) := by
        dsimp only [aMat]; rw [upperMat_inv, upperMat_mul]
        apply Units.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [upperMat, mul_sub]
        dsimp only [ϖ]; rw [← _root_.zpow_neg]; ring
      rw [hprod, h_upper11] at hk_mem
      change Valued.v (-y₁ + y₂) ≤ WithZero.exp (-m₁)
      rw [show -y₁ + y₂ = y₂ - y₁ by ring]
      rw [map_mul, map_zpow₀, hϖ_val, withZero_exp_zpow, show -m₁ * -1 = m₁ from by ring] at hk_mem
      calc Valued.v (y₂ - y₁) = WithZero.exp (-m₁) * (WithZero.exp m₁ * Valued.v (y₂ - y₁)) := by
            rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
        _ ≤ WithZero.exp (-m₁) * 1 := mul_le_mul_of_nonneg_left hk_mem zero_le
        _ = WithZero.exp (-m₁) := mul_one _
    · rintro ⟨rfl, hy⟩
      apply QuotientGroup.eq.mpr
      have hprod : (aMat v₀ m₁ y₁)⁻¹ * aMat v₀ m₁ y₂ = upperMat K 1 1 (ϖ ^ (-m₁) * (y₂ - y₁)) := by
        dsimp only [aMat]; rw [upperMat_inv, upperMat_mul]
        apply Units.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [upperMat, mul_sub]
        dsimp only [ϖ]; rw [← _root_.zpow_neg]; ring
      rw [hprod, h_upper11]
      change Valued.v (-y₁ + y₂) ≤ WithZero.exp (-m₁) at hy
      rw [show y₂ - y₁ = -y₁ + y₂ by ring, map_mul, map_zpow₀, hϖ_val, withZero_exp_zpow,
        show -m₁ * -1 = m₁ from by ring]
      calc WithZero.exp m₁ * Valued.v (-y₁ + y₂) ≤ WithZero.exp m₁ * WithZero.exp (-m₁) :=
            mul_le_mul_of_nonneg_left hy zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
  let mapFn : (Σ m : ℤ, K ⧸ locFieldPowSubgroup v₀ m) → G ⧸ Kt := fun ⟨m, qy⟩ =>
    Quotient.liftOn' qy (fun y => QuotientGroup.mk (aMat v₀ m y)) fun y₁ y₂ hy =>
      (ha_eq_iff m m y₁ y₂).mpr ⟨rfl, (QuotientAddGroup.leftRel_apply).mp hy⟩
  have hmap_bij : Function.Bijective mapFn := by
    constructor
    · rintro ⟨m₁, qy₁⟩ ⟨m₂, qy₂⟩ h
      induction qy₁ using QuotientAddGroup.induction_on with | _ y₁ =>
      induction qy₂ using QuotientAddGroup.induction_on with | _ y₂ =>
      obtain ⟨rfl, hy⟩ := (ha_eq_iff m₁ m₂ y₁ y₂).mp h
      congr 1
      exact QuotientAddGroup.eq.mpr hy
    · intro q
      induction q using Quotient.inductionOn' with | h g =>
      obtain ⟨a, d, x, k₀, hk₀, rfl⟩ := iwasawa_decomp v₀ g
      let ad := a * d⁻¹
      obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr ad.ne_zero)
      let m : ℤ := -Multiplicative.toAdd t
      let u : K := ad.1 * ϖ ^ (-m)
      have hu_val : Valued.v u = 1 := by
        rw [map_mul, map_zpow₀, hϖ_val, ← ht,
          show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
          withZero_exp_zpow, show -m * -1 = m from by ring, ← WithZero.exp_add,
          show Multiplicative.toAdd t + m = 0 by dsimp [m]; omega, WithZero.exp_zero]
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val
      let uu := Units.mk0 u hu_ne
      let y : K := x / d.1
      have hfac : upperMat K a d x * k₀ =
          aMat v₀ m y * (upperMat K uu 1 0 * Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₀) := by
        have hu_int_eq : upperMat K uu 1 0 * Matrix.GeneralLinearGroup.scalar (Fin 2) d =
            upperMat K (uu * d) d 0 := by
          apply Units.ext; refine Matrix.ext fun i j => ?_
          fin_cases i <;> fin_cases j <;>
            simp [upperMat, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
              Matrix.mul_apply, Fin.sum_univ_two]
        dsimp only [aMat]
        rw [hu_int_eq, ← mul_assoc (upperMat K _ 1 y), upperMat_mul]
        congr 1
        simp only [mul_zero]
        congr 1
        · apply Units.ext; change a.1 = ϖ ^ m * ((ad.1 * ϖ ^ (-m)) * d.1)
          calc a.1 = (a.1 * d.inv) * d.1 := by rw [mul_assoc, d.inv_val, mul_one]
            _ = ad.1 * (ϖ ^ m * ϖ ^ (-m)) * d.1 := by
              rw [← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, mul_one]; rfl
            _ = ϖ ^ m * ((ad.1 * ϖ ^ (-m)) * d.1) := by ring
        · exact (one_mul d).symm
        · simp only [zero_add]
          exact (div_mul_cancel₀ x d.ne_zero).symm
      have hk_mem : upperMat K uu 1 0 * Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₀ ∈ Kt := by
        refine Kt.mul_mem (Kt.mul_mem ((le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) ?_)
          ((le_sup_left : Subgroup.center G ≤ Kt) ((mem_center_gl2_iff _).mpr ⟨d, rfl⟩)))
          ((le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) hk₀)
        rw [New.mem_intGL]
        constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
          simp [New.mem_LocInt, upperMat, show uu.1 = u from rfl, hu_val]
      refine ⟨⟨m, QuotientAddGroup.mk y⟩, ?_⟩
      change QuotientGroup.mk (aMat v₀ m y) = QuotientGroup.mk (upperMat K a d x * k₀)
      rw [hfac]
      exact (QuotientGroup.eq.mpr (by
        rw [show (aMat v₀ m y * (upperMat K uu 1 0 * Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₀))⁻¹ *
            aMat v₀ m y = (upperMat K uu 1 0 * Matrix.GeneralLinearGroup.scalar (Fin 2) d * k₀)⁻¹ by group]
        exact Kt.inv_mem hk_mem)).symm
  exact ⟨Equiv.ofBijective mapFn hmap_bij, fun m y => rfl⟩

omit [NumberField.IsTotallyReal F] in
lemma companion_conj_mat_inv_R {K : Type*} [Field K] (R : ValuationSubring K)
    (d : K) (hd_ne : d ≠ 0) (dR : Rˣ) (hdR_inv : dR.inv.1 = d⁻¹)
    (tR y piM qyR : R) (piK : K) (hpi : piM.1 = piK) (hpi_ne : piK ≠ 0)
    (hqy : qyR.1 = -(piK⁻¹ * (y.1 ^ 2 + tR.1 * y.1 + d))) :
    !![-y, qyR; piM, y + tR] * (dR.inv • !![y + tR, -qyR; -piM, -y]) = 1 ∧
      (dR.inv • !![y + tR, -qyR; -piM, -y]) * !![-y, qyR; piM, y + tR] = 1 := by
  let Mmat : Matrix (Fin 2) (Fin 2) R := !![-y, qyR; piM, y + tR]
  let Minv : Matrix (Fin 2) (Fin 2) R := dR.inv • !![y + tR, -qyR; -piM, -y]
  have hpiM : piK * piK⁻¹ = 1 := mul_inv_cancel₀ hpi_ne
  have hd_inv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd_ne
  have hsub (x : K)
      (hx : x = d⁻¹ * (y.1 ^ 2 + tR.1 * y.1 + d) * (piK * piK⁻¹) - d⁻¹ * y.1 * (y.1 + tR.1)) :
      x = 1 := by
    rw [hx, hpiM]
    calc d⁻¹ * (y.1 ^ 2 + tR.1 * y.1 + d) * 1 - d⁻¹ * y.1 * (y.1 + tR.1) = d * d⁻¹ := by ring
      _ = 1 := hd_inv
  let qyK : K := -(piK⁻¹ * (y.1 ^ 2 + tR.1 * y.1 + d))
  let M_K : Matrix (Fin 2) (Fin 2) K := !![-y.1, qyK; piK, y.1 + tR.1]
  let Minv_K : Matrix (Fin 2) (Fin 2) K := d⁻¹ • !![y.1 + tR.1, -qyK; -piK, -y.1]
  have hK1 : M_K * Minv_K = 1 := by
    refine Matrix.ext fun i j => ?_
    dsimp only [M_K, Minv_K, qyK]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hsub _ (by ring)
    · ring
    · ring
    · exact hsub _ (by ring)
  have hK2 : Minv_K * M_K = 1 := by
    refine Matrix.ext fun i j => ?_
    dsimp only [M_K, Minv_K, qyK]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hsub _ (by ring)
    · ring
    · ring
    · exact hsub _ (by ring)
  have hM_coe : Mmat.map (R.subtype : R → K) = M_K := by
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · exact hqy
    · exact hpi
    · rfl
  have hMinv_coe : Minv.map (R.subtype : R → K) = Minv_K := by
    ext i j; fin_cases i <;> fin_cases j
    · change dR.inv.1 * (y.1 + tR.1) = d⁻¹ * (y.1 + tR.1); rw [hdR_inv]
    · change dR.inv.1 * (-qyR.1) = d⁻¹ * (-qyK); rw [hdR_inv, hqy]
    · change dR.inv.1 * (-piM.1) = d⁻¹ * (-piK); rw [hdR_inv, hpi]
    · change dR.inv.1 * (-y.1) = d⁻¹ * (-y.1); rw [hdR_inv]
  have h_mul (A B : Matrix (Fin 2) (Fin 2) R) :
      (A * B).map (R.subtype : R → K) =
        A.map (R.subtype : R → K) * B.map (R.subtype : R → K) := by
    ext i j; simp [Matrix.mul_apply]
  have h_one : (1 : Matrix (Fin 2) (Fin 2) R).map (R.subtype : R → K) = 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hinj : Function.Injective (fun A : Matrix (Fin 2) (Fin 2) R => A.map (R.subtype : R → K)) :=
    fun A B h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  exact ⟨hinj (by dsimp only; rw [h_mul, h_one, hM_coe, hMinv_coe, hK1]),
    hinj (by dsimp only; rw [h_mul, h_one, hM_coe, hMinv_coe, hK2])⟩

omit [NumberField.IsTotallyReal F] in
lemma ell_conj_companion (v₀ : New.FinPlace F)
    (γ : GL (Fin 2) (New.LocField v₀))
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      ¬ ((γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
         (γ.det : New.LocField v₀) = r₁ * r₂)) :
    let K := New.LocField v₀
    let t := (γ : Matrix (Fin 2) (Fin 2) K).trace
    let d := (γ.det : K)
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa [d] using γ.det.ne_zero)
    ∃ P : GL (Fin 2) K, P⁻¹ * γ * P = C := by
  let K := New.LocField v₀
  let t := (γ : Matrix (Fin 2) (Fin 2) K).trace
  let d := (γ.det : K)
  have h10_ne : γ.1 1 0 ≠ 0 := by
    intro h0
    apply hell (γ.1 0 0) (γ.1 1 1)
    refine ⟨by simp [Matrix.trace, Fin.sum_univ_two], ?_⟩
    change γ.1.det = _; rw [Matrix.det_fin_two, h0]; ring
  let P : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, γ.1 0 0; 0, γ.1 1 0] (by
    rw [Matrix.det_fin_two]; simpa using h10_ne)
  refine ⟨P, ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext; refine Matrix.ext fun i j => ?_
  have htr : t = γ.1 0 0 + γ.1 1 1 := by simp [t, Matrix.trace, Fin.sum_univ_two]
  have hdet : d = γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 := by
    change γ.1.det = _; rw [Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [P, d, t, Matrix.mul_apply, Fin.sum_univ_two, htr, hdet] <;> ring

end EllMatch

end Lib.HilbertGalois.LCO
