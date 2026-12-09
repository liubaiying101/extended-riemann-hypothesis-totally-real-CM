module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_quad_box_iff {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {ϖ : (New.LocField (w.below F))ˣ} (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    {Δ : New.LocField (w.below F)} {d_Δ L_min j : ℕ}
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hM_le : L_min + (j + 1) / 2 ≤ d_Δ) (hM_ge_j : j ≤ L_min + (j + 1) / 2)
    {u_r w_i y_F x_F : New.LocField (w.below F)}
    (hu_r : Valued.v u_r = WithZero.exp (-(L_min : ℤ)))
    (hw_i : Valued.v w_i ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ))) :
    let M_w := L_min + (j + 1) / 2
    (Valued.v (Δ + 2 * (ϖ : New.LocField (w.below F)) * w_i * x_F -
        y_F ^ 2 - (ϖ : New.LocField (w.below F)) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) ∧
      Valued.v (u_r * x_F) ≤ WithZero.exp (-((L_min + j / 2 : ℕ) : ℤ))) ↔
    (Valued.v y_F ≤ WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ)) ∧
      Valued.v x_F ≤ WithZero.exp (-((M_w / 2 : ℕ) : ℤ))) := by
  intro M_w
  let v := w.below F
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hux_iff : Valued.v (u_r * x_F) ≤ WithZero.exp (-((L_min + j / 2 : ℕ) : ℤ)) ↔
      Valued.v x_F ≤ WithZero.exp (-((j / 2 : ℕ) : ℤ)) := by
    rw [map_mul, hu_r]
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h (WithZero.exp_pos (a := (L_min : ℤ))).le
      rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
        ← WithZero.exp_add, show (L_min : ℤ) + -((L_min + j / 2 : ℕ) : ℤ) = -((j / 2 : ℕ) : ℤ) by omega] at hm
    · calc WithZero.exp (-(L_min : ℤ)) * Valued.v x_F
          ≤ WithZero.exp (-(L_min : ℤ)) * WithZero.exp (-((j / 2 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left h WithZero.exp_pos.le
        _ = WithZero.exp (-((L_min + j / 2 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  have hΔ_le : Valued.v Δ ≤ WithZero.exp (-(M_w : ℤ)) := by
    rw [hΔ_v, WithZero.exp_le_exp]; omega
  rw [hux_iff]
  constructor
  · rintro ⟨hq, _⟩
    have hrem : Valued.v (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2 -
        2 * (ϖ : New.LocField v) * w_i * x_F) ≤ WithZero.exp (-(M_w : ℤ)) := by
      rw [show y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2 - 2 * (ϖ : New.LocField v) * w_i * x_F =
          Δ - (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) by ring,
        sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hΔ_le (by rw [Valuation.map_neg]; exact hq))
    have hanti (a b : New.LocField v) :
        Valued.v (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) =
          max (Valued.v a ^ 2) (Valued.v b ^ 2 * WithZero.exp (-1)) := by
      by_cases ha0 : a = 0
      · simp [ha0, hϖv, mul_comm]
      · by_cases hb0 : b = 0
        · simp [hb0]
        · have hne : Valued.v (a ^ 2) ≠ Valued.v ((ϖ : New.LocField v) * b ^ 2) := by
            intro heq
            obtain ⟨ra, hra⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0)
            obtain ⟨rb, hrb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
            rw [map_pow, map_mul, map_pow, hϖv, ← hra, ← hrb, WithZero.exp, ← WithZero.coe_pow,
              ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj] at heq
            have hlog := congrArg Multiplicative.toAdd heq
            simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
            omega
          rw [Valued.v.map_add_of_distinct_val hne, map_pow, map_mul, map_pow, hϖv, mul_comm (WithZero.exp (-1))]
    by_cases hx_le : Valued.v x_F ≤ WithZero.exp (-((M_w / 2 : ℕ) : ℤ))
    · have hcross : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) ≤ WithZero.exp (-(M_w : ℤ)) := by
        rw [map_mul, map_mul, map_mul, h2v, one_mul, hϖv]
        calc WithZero.exp (-1) * Valued.v w_i * Valued.v x_F
            ≤ WithZero.exp (-1) * WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) *
                WithZero.exp (-((M_w / 2 : ℕ) : ℤ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hw_i WithZero.exp_pos.le) hx_le zero_le ?_
              exact mul_nonneg WithZero.exp_pos.le WithZero.exp_pos.le
          _ = WithZero.exp (-1 + -((d_Δ / 2 : ℕ) : ℤ) + -((M_w / 2 : ℕ) : ℤ)) := by
              rw [← WithZero.exp_add, ← WithZero.exp_add]
          _ ≤ WithZero.exp (-(M_w : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
      have hsum_le : Valued.v (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
        rw [show y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2 =
            (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2 - 2 * (ϖ : New.LocField v) * w_i * x_F) +
              2 * (ϖ : New.LocField v) * w_i * x_F by ring]
        exact (Valuation.map_add _ _ _).trans (max_le hrem hcross)
      rw [hanti, max_le_iff] at hsum_le
      refine ⟨?_, hx_le⟩
      by_cases hy0 : y_F = 0
      · simp [hy0]
      · obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
        have hy2 := hsum_le.1
        rw [← hry, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at hy2
        have hlog := Multiplicative.toAdd_le.mpr hy2
        simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        rw [← hry, WithZero.exp, WithZero.coe_le_coe]
        exact Multiplicative.toAdd_le.mp (by simp; omega)
    · exfalso
      have hx0 : x_F ≠ 0 := fun h0 ↦ hx_le (by simp [h0])
      obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
      have hx_gt : WithZero.exp (-((M_w / 2 : ℕ) : ℤ)) < Valued.v x_F := lt_of_not_ge hx_le
      rw [← hrx, WithZero.exp, WithZero.coe_lt_coe] at hx_gt
      have hlogx := Multiplicative.toAdd_lt.mpr hx_gt
      simp only [toAdd_ofAdd] at hlogx
      have hcross_lt : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) <
          Valued.v (x_F ^ 2) * WithZero.exp (-1) := by
        rw [map_mul, map_mul, map_mul, h2v, one_mul, hϖv, map_pow]
        have h1 : WithZero.exp (-1) * Valued.v w_i * Valued.v x_F ≤
            WithZero.exp (-1) * WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) * Valued.v x_F :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_i WithZero.exp_pos.le) zero_le
        refine h1.trans_lt ?_
        rw [← hrx]
        simp only [WithZero.exp]
        rw [← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_lt_coe]
        exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
      have hsum_gt : WithZero.exp (-(M_w : ℤ)) <
          Valued.v (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2) := by
        rw [hanti]
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        rw [← hrx]
        simp only [WithZero.exp]
        rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
        exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
      have hcross_lt2 : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) <
          Valued.v (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2) := by
        rw [hanti]; exact lt_of_lt_of_le (by simpa [map_pow] using hcross_lt) (le_max_right _ _)
      have hfull_eq : Valued.v (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2 -
          2 * (ϖ : New.LocField v) * w_i * x_F) =
          Valued.v (y_F ^ 2 + (ϖ : New.LocField v) * x_F ^ 2) := by
        rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hcross_lt2.ne'),
          Valuation.map_neg]
        exact max_eq_left hcross_lt2.le
      exact (hsum_gt.trans_eq hfull_eq.symm).not_ge hrem
  · rintro ⟨hy, hx⟩
    refine ⟨?_, hx.trans (WithZero.exp_le_exp.mpr (by omega))⟩
    have hy2 : Valued.v (y_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
      rw [map_pow]; calc Valued.v y_F ^ 2 ≤ (WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ))) ^ 2 := pow_le_pow_left' hy 2
        _ ≤ WithZero.exp (-(M_w : ℤ)) := by
            simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
            exact Multiplicative.toAdd_le.mp (by simp; omega)
    have hϖx2 : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
      rw [map_mul, hϖv, map_pow]
      calc WithZero.exp (-1) * Valued.v x_F ^ 2
          ≤ WithZero.exp (-1) * (WithZero.exp (-((M_w / 2 : ℕ) : ℤ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hx 2) WithZero.exp_pos.le
        _ ≤ WithZero.exp (-(M_w : ℤ)) := by
            simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
            exact Multiplicative.toAdd_le.mp (by simp; omega)
    have hcross : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) ≤ WithZero.exp (-(M_w : ℤ)) := by
      rw [map_mul, map_mul, map_mul, h2v, one_mul, hϖv]
      calc WithZero.exp (-1) * Valued.v w_i * Valued.v x_F
          ≤ WithZero.exp (-1) * WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) *
              WithZero.exp (-((M_w / 2 : ℕ) : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_i WithZero.exp_pos.le) hx zero_le
              (mul_nonneg WithZero.exp_pos.le WithZero.exp_pos.le)
        _ = WithZero.exp (-1 + -((d_Δ / 2 : ℕ) : ℤ) + -((M_w / 2 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add, ← WithZero.exp_add]
        _ ≤ WithZero.exp (-(M_w : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc]
    refine (Valuation.map_add _ _ _).trans (max_le hΔ_le ((Valuation.map_add _ _ _).trans (max_le hcross ?_)))
    refine (Valuation.map_add _ _ _).trans (max_le (by rw [Valuation.map_neg]; exact hy2)
      (by rw [Valuation.map_neg]; exact hϖx2))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
