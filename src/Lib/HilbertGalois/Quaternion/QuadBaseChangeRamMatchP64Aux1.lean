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

lemma elliptic_E23_subB_impossible {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ m_t : ℕ) (hm_t_2 : 2 * m_t = k) (hk_lt : k < d_Δ)
    {Δ : New.LocField (w.below F)}
    (hΔ_ne : Δ ≠ 0) (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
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
    (ℓ_tot : ℤ) (z : New.LocField w) (_hℓ_lo : (m_t : ℤ) ≤ ℓ_tot)
    (hz_le : Valued.v z ≤ WithZero.exp (-(m_t : ℤ)))
    (hval : Valued.v (b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl Δ -
        z * New.locMap (quadExtGalAut F d).toRingHom hwσ z) +
      a₀ * (New.locMap (quadExtGalAut F d).toRingHom hwσ z - z)) ≤ WithZero.exp (-ℓ_tot)) :
    ℓ_tot ≤ ((m_t + (2 * d_Δ - k) : ℕ) : ℤ) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  by_contra! hgt
  obtain ⟨⟨y_F, x_F⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ z
  have hmat2 := (elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ₀' hγ'_mat ℓ_tot z).2
    u_r 0 y_F x_F ha₀_eq hdec
  rw [hmat2, mul_zero, zero_mul, add_zero, map_mul, hb₀_v, sub_eq_add_neg, ← neg_mul, ← map_neg ι,
    v_locMap_add_anti w hram hπv, Valuation.map_neg] at hval
  have hq_le : Valued.v (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) ≤
      WithZero.exp (-((d_Δ + 1 : ℕ) : ℤ)) := by
    have h1 : WithZero.exp (m_t : ℤ) * Valued.v (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) ^ 2 ≤
        WithZero.exp (-ℓ_tot) := by
      calc WithZero.exp (m_t : ℤ) * Valued.v (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) ^ 2
          ≤ WithZero.exp (m_t : ℤ) * max _ _ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) WithZero.exp_pos.le
        _ ≤ WithZero.exp (-ℓ_tot) := hval
    have h2 := mul_le_mul_of_nonneg_left h1 (WithZero.exp_pos (a := -(m_t : ℤ))).le
    rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
      ← WithZero.exp_add] at h2
    by_cases hq0 : Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2 = 0
    · simp [hq0]
    · obtain ⟨rq, hrq⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hq0)
      rw [← hrq, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at h2
      have hlog := Multiplicative.toAdd_le.mpr h2
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hrq, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
  have hge : WithZero.exp (-(d_Δ : ℤ)) ≤ Valued.v (Δ - y_F ^ 2) := by
    have h1 := val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns y_F
    rw [Valuation.map_sub_swap, hΔ_v] at h1
    exact h1
  have hne_term : Valued.v (Δ - y_F ^ 2) ≠ Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
    rcases Nat.even_or_odd d_Δ with he | ho
    · intro heq
      by_cases hx0 : x_F = 0
      · simp [hx0] at heq; exact hΔ_ns ⟨y_F, by linear_combination heq⟩
      · have hdy_ne : Δ - y_F ^ 2 ≠ 0 := fun h0 ↦ hΔ_ns ⟨y_F, by linear_combination h0⟩
        have hdy_even : ∃ e : ℕ, Valued.v (Δ - y_F ^ 2) = WithZero.exp (-((2 * e : ℕ) : ℤ)) := by
          by_cases hlt : Valued.v (y_F ^ 2) < Valued.v Δ
          · obtain ⟨s, hs⟩ := he
            refine ⟨s, ?_⟩
            rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
              max_eq_left (by rw [Valuation.map_neg]; exact hlt.le), hΔ_v]
            congr 1; omega
          · have hle : Valued.v Δ ≤ Valued.v (y_F ^ 2) := not_lt.mp hlt
            have heq_y : Valued.v (Δ - y_F ^ 2) = Valued.v (y_F ^ 2) := by
              by_cases hdy_gt : Valued.v Δ < Valued.v (y_F ^ 2)
              · rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hdy_gt.ne),
                  Valuation.map_neg, max_eq_right hdy_gt.le]
              · have hy_eq : Valued.v (y_F ^ 2) = Valued.v Δ := le_antisymm (not_lt.mp hdy_gt) hle
                refine le_antisymm ?_ (by rw [hy_eq, hΔ_v]; exact hge)
                rw [sub_eq_add_neg]
                exact (Valuation.map_add _ _ _).trans (max_le hy_eq.symm.le (by rw [Valuation.map_neg]))
            have hy0 : y_F ≠ 0 := fun h0 ↦ by simp [h0] at hle; exact hΔ_ne hle
            obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
            have hy_le : Valued.v y_F ≤ 1 := by
              have hy2 : Valued.v (y_F ^ 2) ≤ 1 := by
                by_contra! h1
                have hbad : 1 < Valued.v (Δ - y_F ^ 2) := heq_y.symm ▸ h1
                have heq2 : Valued.v (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) =
                    Valued.v (Δ - y_F ^ 2) := by
                  have hϖx_le : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) ≤ 1 := by
                    rw [map_mul, hϖv, mul_comm, map_pow]
                    calc Valued.v x_F ^ 2 * WithZero.exp (-1)
                        ≤ max (Valued.v y_F ^ 2) (Valued.v x_F ^ 2 * WithZero.exp (-1)) := le_max_right _ _
                      _ = Valued.v z := (hdec ▸ v_locMap_add_anti w hram hπv y_F x_F).symm
                      _ ≤ WithZero.exp (-(m_t : ℤ)) := hz_le
                      _ ≤ 1 := WithZero.exp_le_one_iff.mpr (by omega)
                  have hlt_x : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) < Valued.v (Δ - y_F ^ 2) :=
                    hϖx_le.trans_lt hbad
                  rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt_x.ne'),
                    max_eq_left (by rw [Valuation.map_neg]; exact hlt_x.le)]
                have h1lt := (hbad.trans_eq heq2.symm).trans_le hq_le
                rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1lt
                omega
              by_contra! hgt1
              exact (one_lt_pow₀ hgt1 two_ne_zero).not_ge (by simpa [map_pow] using hy2)
            have hlog_le : Multiplicative.toAdd ry ≤ 0 := by
              rw [← hry, ← WithZero.coe_one, WithZero.coe_le_coe] at hy_le
              exact Multiplicative.toAdd_le.mpr hy_le
            refine ⟨(-Multiplicative.toAdd ry).toNat, ?_⟩
            rw [heq_y, map_pow, ← hry, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj]
            exact Multiplicative.toAdd.injective (by simp; omega)
        obtain ⟨e, he_v⟩ := hdy_even
        obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
        rw [he_v, map_mul, hϖv, map_pow, ← hrx] at heq
        simp only [WithZero.exp] at heq
        rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj] at heq
        have hlog := congrArg Multiplicative.toAdd heq
        simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        omega
    · obtain ⟨s, rfl⟩ := ho
      have hm_t_le : m_t ≤ s := by omega
      have hux_le : Valued.v (u_r * x_F) ≤ WithZero.exp (-((m_t + (s + 1) : ℕ) : ℤ)) := by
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
      have hx_le : Valued.v x_F ≤ WithZero.exp (-((s + 1 : ℕ) : ℤ)) := by
        rw [map_mul, hu_r_v] at hux_le
        have h2 := mul_le_mul_of_nonneg_left hux_le (WithZero.exp_pos (a := (m_t : ℤ))).le
        rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add, show (m_t : ℤ) + -((m_t + (s + 1) : ℕ) : ℤ) =
            -((s + 1 : ℕ) : ℤ) by omega] at h2
      have hx2_lt : Valued.v ((ϖ : New.LocField v) * x_F ^ 2) < WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) := by
        rw [map_mul, hϖv, map_pow]
        calc WithZero.exp (-1) * Valued.v x_F ^ 2
            ≤ WithZero.exp (-1) * (WithZero.exp (-((s + 1 : ℕ) : ℤ))) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left' hx_le 2) WithZero.exp_pos.le
          _ = WithZero.exp (-((2 * s + 3 : ℕ) : ℤ)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul]; congr 1
              exact Multiplicative.toAdd.injective (by simp; omega)
          _ < WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
      exact (hx2_lt.trans_le hge).ne'
  have hfull_ge : WithZero.exp (-(d_Δ : ℤ)) ≤
      Valued.v (Δ - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) := by
    rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hne_term),
      Valuation.map_neg]
    exact hge.trans (le_max_left _ _)
  exact (hfull_ge.trans hq_le).not_gt (WithZero.exp_lt_exp.mpr (by omega))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
