module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP61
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

lemma elliptic_E23_subB_card {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ m_t : ℕ) (hm_t_2 : 2 * m_t = k) (hk_lt : k < d_Δ)
    {Δ : New.LocField (w.below F)} (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (γ₀' : GL (Fin 2) (New.LocField w)) {a₀ b₀ : New.LocField w}
    (hγ'_mat : γ₀'.1 = !![a₀, b₀ * New.locMap (algebraMap F (quadExtField F d)) rfl Δ; b₀, a₀])
    {u_r : New.LocField (w.below F)}
    (ha₀_eq : a₀ = b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl u_r +
      New.locMap (algebraMap F (quadExtField F d)) rfl 0 * (π : New.LocField w)))
    (hu_r_v : Valued.v u_r = WithZero.exp (-(m_t : ℤ)))
    (hb₀_v : Valued.v b₀ = WithZero.exp (m_t : ℤ))
    (ha₀_le : Valued.v a₀ ≤ 1)
    (j : ℕ) (hj : j < 2 * d_Δ - k + 1) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    (Nat.card {z' : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) *
            σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) +
          a₀ * (σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) -
            (π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) ≤
          WithZero.exp (-((m_t + j : ℕ) : ℤ))} : ℂ) =
      if j ≤ k then (v.q : ℂ) ^ (j / 2)
      else (v.q : ℂ) ^ ((m_t + (j + 1) / 2) / 2) := by
  intro v ι σ
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  let M_w := m_t + (j + 1) / 2
  have hP_cong (z₁ z₂ : New.LocField w)
      (hz₁ : Valued.v z₁ ≤ WithZero.exp (-(m_t : ℤ)))
      (hz₂ : Valued.v z₂ ≤ WithZero.exp (-(m_t : ℤ)))
      (hdz : Valued.v (z₁ - z₂) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ))) :
      Valued.v (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) ↔
      Valued.v (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) := by
    have hdiff_expr :
        Valued.v ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) ≤
          WithZero.exp (-((m_t + j : ℕ) : ℤ)) := by
      have heq : (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) =
          b₀ * ((z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂)) + a₀ * (σ (z₂ - z₁) - (z₂ - z₁)) := by
        rw [map_sub, map_sub]; ring
      rw [heq]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hb₀_v]
        have h1 : Valued.v ((z₁ - z₂) * σ z₁) ≤ WithZero.exp (-(m_t : ℤ)) *
            WithZero.exp (-((m_t + j : ℕ) : ℤ)) := by
          rw [map_mul, hσv, mul_comm]; exact mul_le_mul hz₁ hdz zero_le WithZero.exp_pos.le
        have h2 : Valued.v (z₂ * σ (z₁ - z₂)) ≤ WithZero.exp (-(m_t : ℤ)) *
            WithZero.exp (-((m_t + j : ℕ) : ℤ)) := by
          rw [map_mul, hσv]; exact mul_le_mul hz₂ hdz zero_le WithZero.exp_pos.le
        calc WithZero.exp (m_t : ℤ) * Valued.v ((z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂))
            ≤ WithZero.exp (m_t : ℤ) * (WithZero.exp (-(m_t : ℤ)) * WithZero.exp (-((m_t + j : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_left ((Valuation.map_add _ _ _).trans (max_le h1 h2)) WithZero.exp_pos.le
          _ = WithZero.exp (-((m_t + j : ℕ) : ℤ)) := by
              rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
      · rw [map_mul]
        have h3 : Valued.v (σ (z₂ - z₁) - (z₂ - z₁)) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) := by
          rw [sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans (max_le
            (by rw [hσv, show z₂ - z₁ = -(z₁ - z₂) by ring, Valuation.map_neg]; exact hdz)
            (by rw [Valuation.map_neg, show z₂ - z₁ = -(z₁ - z₂) by ring, Valuation.map_neg]; exact hdz))
        exact (mul_le_mul ha₀_le h3 zero_le zero_le_one).trans_eq (one_mul _)
    constructor <;> intro hv
    · rw [show b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂) =
          (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁)) +
            ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
              (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le hv hdiff_expr)
    · rw [show b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁) =
          (b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
            ((b₀ * (ι Δ - z₂ * σ z₂) + a₀ * (σ z₂ - z₂)) -
              (b₀ * (ι Δ - z₁ * σ z₁) + a₀ * (σ z₁ - z₁))) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le hv (by rw [Valuation.map_neg]; exact hdiff_expr))
  have hshift_eq (y_F x_F : New.LocField v) :
      Valued.v (b₀ * (ι Δ - (ι y_F + ι x_F * (π : New.LocField w)) *
            σ (ι y_F + ι x_F * (π : New.LocField w))) +
          a₀ * (σ (ι y_F + ι x_F * (π : New.LocField w)) -
            (ι y_F + ι x_F * (π : New.LocField w)))) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) ↔
        Valued.v (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) ∧
        Valued.v (u_r * x_F) ≤ WithZero.exp (-((m_t + j / 2 : ℕ) : ℤ)) := by
    rw [(elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ₀' hγ'_mat 0 _).2 u_r 0 y_F x_F ha₀_eq rfl,
      mul_zero, zero_mul, add_zero, map_mul, hb₀_v, sub_eq_add_neg, ← neg_mul, ← map_neg ι,
      v_locMap_add_anti w hram hπv, Valuation.map_neg]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_max_left _ _) WithZero.exp_pos.le).trans h)
        (WithZero.exp_pos (a := -(m_t : ℤ))).le
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_max_right _ _) WithZero.exp_pos.le).trans h)
        (WithZero.exp_pos (a := -(m_t : ℤ))).le
      rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
        ← WithZero.exp_add] at h1 h2
      rw [mul_assoc, map_mul, h2v, one_mul] at h2
      refine ⟨?_, ?_⟩
      · by_cases hq0 : Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2 = 0
        · simp [hq0]
        · obtain ⟨rq, hrq⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hq0)
          rw [← hrq, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at h1
          have hlog := Multiplicative.toAdd_le.mpr h1
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hrq, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      · by_cases hux0 : u_r * x_F = 0
        · simp [hux0]
        · obtain ⟨rux, hrux⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hux0)
          rw [← hrux] at h2
          simp only [WithZero.exp] at h2
          rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe] at h2
          have hlog := Multiplicative.toAdd_le.mpr h2
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hrux, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
    · rintro ⟨h1, h2⟩
      refine (mul_le_mul_of_nonneg_left
        (max_le (c := WithZero.exp (-((2 * m_t + j : ℕ) : ℤ))) ?_ ?_) WithZero.exp_pos.le).trans
        (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
      · calc Valued.v _ ^ 2 ≤ (WithZero.exp (-(M_w : ℤ))) ^ 2 := pow_le_pow_left' h1 2
          _ ≤ WithZero.exp (-((2 * m_t + j : ℕ) : ℤ)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
              exact Multiplicative.toAdd_le.mp (by simp; omega)
      · rw [mul_assoc, map_mul, h2v, one_mul]
        calc Valued.v (u_r * x_F) ^ 2 * WithZero.exp (-1)
            ≤ (WithZero.exp (-((m_t + j / 2 : ℕ) : ℤ))) ^ 2 * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left' h2 2) WithZero.exp_pos.le
          _ ≤ WithZero.exp (-((2 * m_t + j : ℕ) : ℤ)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
              exact Multiplicative.toAdd_le.mp (by simp; omega)
  by_cases hjk : j ≤ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
    have hP_iff (y_F x_F : New.LocField v)
        (_hy : Valued.v y_F ≤ WithZero.exp (-(((m_t + 1) / 2 : ℕ) : ℤ)))
        (_hx : Valued.v x_F ≤ WithZero.exp (-((m_t / 2 : ℕ) : ℤ))) :
        Valued.v (b₀ * (ι Δ - (ι y_F + ι x_F * (π : New.LocField w)) *
              σ (ι y_F + ι x_F * (π : New.LocField w))) +
            a₀ * (σ (ι y_F + ι x_F * (π : New.LocField w)) -
              (ι y_F + ι x_F * (π : New.LocField w)))) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) ↔
          Valued.v y_F ≤ WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ)) ∧
          Valued.v x_F ≤ WithZero.exp (-((M_w / 2 : ℕ) : ℤ)) := by
      rw [hshift_eq]
      simpa [M_w, mul_zero, zero_mul, add_zero] using
        (elliptic_quad_box_iff (w_i := 0) (y_F := y_F) (x_F := x_F) (j := j) (L_min := m_t)
          hd8 w hram hϖv hΔ_v (by omega) (by omega) hu_r_v (by simp))
    rw [elliptic_w_shifted_box_card hd hd8 hσ w hwσ hram hπv hπσ hϖv hϖ
      (by omega) (by omega) (by omega) (by omega) _ hP_cong hP_iff, Nat.cast_pow]
    congr 2; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    have hj_gt : k < j := lt_of_not_ge hjk
    have hM_le : M_w ≤ d_Δ := by dsimp only [M_w]; omega
    have hP_iff (y_F x_F : New.LocField v)
        (_hy : Valued.v y_F ≤ WithZero.exp (-(((m_t + 1) / 2 : ℕ) : ℤ)))
        (_hx : Valued.v x_F ≤ WithZero.exp (-((m_t / 2 : ℕ) : ℤ))) :
        Valued.v (b₀ * (ι Δ - (ι y_F + ι x_F * (π : New.LocField w)) *
              σ (ι y_F + ι x_F * (π : New.LocField w))) +
            a₀ * (σ (ι y_F + ι x_F * (π : New.LocField w)) -
              (ι y_F + ι x_F * (π : New.LocField w)))) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) ↔
          Valued.v y_F ≤ WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ)) ∧
          Valued.v x_F ≤ WithZero.exp (-((j / 2 : ℕ) : ℤ)) := by
      rw [hshift_eq]
      have hux_iff : Valued.v (u_r * x_F) ≤ WithZero.exp (-((m_t + j / 2 : ℕ) : ℤ)) ↔
          Valued.v x_F ≤ WithZero.exp (-((j / 2 : ℕ) : ℤ)) := by
        rw [map_mul, hu_r_v]
        constructor <;> intro h
        · have hm := mul_le_mul_of_nonneg_left h (WithZero.exp_pos (a := (m_t : ℤ))).le
          rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
            ← WithZero.exp_add, show (m_t : ℤ) + -((m_t + j / 2 : ℕ) : ℤ) = -((j / 2 : ℕ) : ℤ) by omega] at hm
        · calc WithZero.exp (-(m_t : ℤ)) * Valued.v x_F
              ≤ WithZero.exp (-(m_t : ℤ)) * WithZero.exp (-((j / 2 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left h WithZero.exp_pos.le
            _ = WithZero.exp (-((m_t + j / 2 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      rw [hux_iff]
      have hΔ_le : Valued.v Δ ≤ WithZero.exp (-(M_w : ℤ)) := by rw [hΔ_v, WithZero.exp_le_exp]; omega
      constructor
      · rintro ⟨hq, hx⟩
        have hϖx2 : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
          rw [map_mul, hϖv, map_pow]
          calc WithZero.exp (-1) * Valued.v x_F ^ 2
              ≤ WithZero.exp (-1) * (WithZero.exp (-((j / 2 : ℕ) : ℤ))) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left' hx 2) WithZero.exp_pos.le
            _ ≤ WithZero.exp (-(M_w : ℤ)) := by
                simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
                exact Multiplicative.toAdd_le.mp (by simp; omega)
        have hy2 : Valued.v (y_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
          rw [show y_F ^ 2 = Δ - (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) -
              (ϖ : New.LocField v) * x_F ^ 2 by ring, sub_eq_add_neg, sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le hΔ_le
            (by rw [Valuation.map_neg]; exact hq))) (by rw [Valuation.map_neg]; exact hϖx2))
        refine ⟨?_, hx⟩
        by_cases hy0 : y_F = 0
        · simp [hy0]
        · obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
          rw [map_pow, ← hry, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at hy2
          have hlog := Multiplicative.toAdd_le.mpr hy2
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hry, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      · rintro ⟨hy, hx⟩
        refine ⟨?_, hx⟩
        have hy2 : Valued.v (y_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
          rw [map_pow]
          calc Valued.v y_F ^ 2 ≤ (WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ))) ^ 2 := pow_le_pow_left' hy 2
            _ ≤ WithZero.exp (-(M_w : ℤ)) := by
                simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
                exact Multiplicative.toAdd_le.mp (by simp; omega)
        have hϖx2 : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) := by
          rw [map_mul, hϖv, map_pow]
          calc WithZero.exp (-1) * Valued.v x_F ^ 2
              ≤ WithZero.exp (-1) * (WithZero.exp (-((j / 2 : ℕ) : ℤ))) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left' hx 2) WithZero.exp_pos.le
            _ ≤ WithZero.exp (-(M_w : ℤ)) := by
                simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
                exact Multiplicative.toAdd_le.mp (by simp; omega)
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le hΔ_le
          (by rw [Valuation.map_neg]; exact hy2))) (by rw [Valuation.map_neg]; exact hϖx2))
    rw [elliptic_w_shifted_box_card hd hd8 hσ w hwσ hram hπv hπσ hϖv hϖ
      (by omega) (by omega) (by omega) (by omega) _ hP_cong hP_iff, Nat.cast_pow]
    congr 2; omega

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
