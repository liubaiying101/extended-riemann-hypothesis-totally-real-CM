module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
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

lemma elliptic_E23_subA_impossible {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k m_t : ℕ) (hm_t_2 : 2 * m_t = k) {Δ : New.LocField (w.below F)}
    (hΔ_ne : Δ ≠ 0) (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(k : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hγ_mat : γ₀.1 = !![γ₀.1 0 0, γ₀.1 1 0 * New.locMap (algebraMap F (quadExtField F d)) rfl Δ;
      γ₀.1 1 0, γ₀.1 0 0])
    {u_r w_i : New.LocField (w.below F)}
    (ha₀_eq : γ₀.1 0 0 = γ₀.1 1 0 * (New.locMap (algebraMap F (quadExtField F d)) rfl u_r +
      New.locMap (algebraMap F (quadExtField F d)) rfl w_i * (π : New.LocField w)))
    (hw_i_le : Valued.v w_i ≤ WithZero.exp (-(m_t : ℤ)))
    (hu_r_v : Valued.v u_r = WithZero.exp (-(m_t : ℤ)))
    (hb₀_v : Valued.v (γ₀.1 1 0) = WithZero.exp (m_t : ℤ))
    (ℓ_tot : ℤ) (z : New.LocField w) (_hℓ_lo : (m_t : ℤ) ≤ ℓ_tot)
    (hval : Valued.v (γ₀.1 1 0 * (New.locMap (algebraMap F (quadExtField F d)) rfl Δ -
        z * New.locMap (quadExtGalAut F d).toRingHom hwσ z) +
      γ₀.1 0 0 * (New.locMap (quadExtGalAut F d).toRingHom hwσ z - z)) ≤ WithZero.exp (-ℓ_tot)) :
    ℓ_tot ≤ (m_t + k : ℤ) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  by_contra! hgt
  obtain ⟨⟨y_F, x_F⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ z
  have hmat2 := (elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ₀ hγ_mat ℓ_tot z).2
    u_r w_i y_F x_F ha₀_eq hdec
  rw [hmat2, map_mul, hb₀_v, sub_eq_add_neg, ← neg_mul, ← map_neg ι,
    v_locMap_add_anti w hram hπv, Valuation.map_neg] at hval
  have hux_le : Valued.v (u_r * x_F) ≤ WithZero.exp (-((m_t + m_t : ℕ) : ℤ)) := by
    have h1 : WithZero.exp (m_t : ℤ) * (Valued.v (2 * u_r * x_F) ^ 2 * WithZero.exp (-1)) ≤
        WithZero.exp (-ℓ_tot) := by
      calc WithZero.exp (m_t : ℤ) * (Valued.v (2 * u_r * x_F) ^ 2 * WithZero.exp (-1))
          ≤ WithZero.exp (m_t : ℤ) * max _ _ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) WithZero.exp_pos.le
        _ ≤ WithZero.exp (-ℓ_tot) := hval
    rw [mul_assoc, map_mul, h2v, one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (WithZero.exp_pos (a := -(m_t : ℤ))).le
    rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
      ← WithZero.exp_add] at h2
    by_cases hux0 : u_r * x_F = 0
    · simp [hux0]
    · obtain ⟨rux, hrux⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hux0)
      rw [← hrux] at h2
      simp only [WithZero.exp] at h2
      rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe] at h2
      have hlog := Multiplicative.toAdd_le.mpr h2
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hrux, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
  have hx_le : Valued.v x_F ≤ WithZero.exp (-(m_t : ℤ)) := by
    rw [map_mul, hu_r_v] at hux_le
    have h2 := mul_le_mul_of_nonneg_left hux_le (WithZero.exp_pos (a := (m_t : ℤ))).le
    rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
      ← WithZero.exp_add, show (m_t : ℤ) + -((m_t + m_t : ℕ) : ℤ) = -(m_t : ℤ) by omega] at h2
  have hq_le : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
      (ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
    have h1 : WithZero.exp (m_t : ℤ) * Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
        (ϖ : New.LocField v) * x_F ^ 2) ^ 2 ≤ WithZero.exp (-ℓ_tot) := by
      calc WithZero.exp (m_t : ℤ) * Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
            (ϖ : New.LocField v) * x_F ^ 2) ^ 2
          ≤ WithZero.exp (m_t : ℤ) * max _ _ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) WithZero.exp_pos.le
        _ ≤ WithZero.exp (-ℓ_tot) := hval
    have h2 := mul_le_mul_of_nonneg_left h1 (WithZero.exp_pos (a := -(m_t : ℤ))).le
    rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
      ← WithZero.exp_add] at h2
    by_cases hq0 : Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
        (ϖ : New.LocField v) * x_F ^ 2 = 0
    · simp [hq0]
    · obtain ⟨rq, hrq⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hq0)
      rw [← hrq, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at h2
      have hlog := Multiplicative.toAdd_le.mpr h2
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hrq, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
  have hge : WithZero.exp (-(k : ℤ)) ≤ Valued.v (Δ - y_F ^ 2) := by
    have h1 := val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns y_F
    rw [Valuation.map_sub_swap, hΔ_v] at h1
    exact h1
  have hpert_lt : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F -
      (ϖ : New.LocField v) * x_F ^ 2) < WithZero.exp (-(k : ℤ)) := by
    have h1 : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
      rw [map_mul, map_mul, map_mul, h2v, one_mul, hϖv]
      calc WithZero.exp (-1) * Valued.v w_i * Valued.v x_F
          ≤ WithZero.exp (-1) * WithZero.exp (-(m_t : ℤ)) * WithZero.exp (-(m_t : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_i_le WithZero.exp_pos.le) hx_le zero_le
              (mul_nonneg WithZero.exp_pos.le WithZero.exp_pos.le)
        _ = WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
    have h2 : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
      rw [map_mul, hϖv, map_pow]
      calc WithZero.exp (-1) * Valued.v x_F ^ 2
          ≤ WithZero.exp (-1) * (WithZero.exp (-(m_t : ℤ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hx_le 2) WithZero.exp_pos.le
        _ = WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
            simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul]; congr 1
            exact Multiplicative.toAdd.injective (by simp; omega)
    exact ((Valuation.map_sub _ _ _).trans (max_le h1 h2)).trans_lt (WithZero.exp_lt_exp.mpr (by omega))
  have hfull_eq : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
      (ϖ : New.LocField v) * x_F ^ 2) = Valued.v (Δ - y_F ^ 2) := by
    rw [show Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2 =
        (Δ - y_F ^ 2) + (2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) by ring,
      Valued.v.map_add_of_distinct_val (hpert_lt.trans_le hge).ne',
      max_eq_left (hpert_lt.le.trans hge)]
  exact (hge.trans_eq hfull_eq.symm |>.trans hq_le).not_gt (WithZero.exp_lt_exp.mpr (by omega))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
