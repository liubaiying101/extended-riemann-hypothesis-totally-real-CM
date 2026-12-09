module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP65Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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

lemma elliptic_E23_subC_impossible_odd {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (m_t r_Δ d_Δ L_min : ℕ) (hL_min_eq : L_min = m_t + r_Δ)
    (s : ℕ) (hr_eq : r_Δ = 2 * s + 1) (hd_odd : d_Δ = 2 * (m_t + s) + 1)
    {t t_u Δ : New.LocField (w.below F)}
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (ht_u_v : Valued.v t_u = 1)
    (htu_res_ns : ¬ IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨t_u, ht_u_v.le⟩))
    (ht_eq : t = (ϖ : New.LocField (w.below F)) ^ (m_t : ℤ) * t_u)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (b₀ b' : New.LocField w)
    (hbσb₀ : b₀ * New.locMap (quadExtGalAut F d).toRingHom hwσ b₀ =
      New.locMap (algebraMap F (quadExtField F d)) rfl ((ϖ : New.LocField (w.below F)) ^ (-(m_t : ℤ))) *
        (b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b'))
    (a₀_u u₂ : New.LocField (w.below F))
    (ha₀_u_v : Valued.v a₀_u = 1) (hu₂_v : Valued.v u₂ = 1) (hu₂_ne : u₂ ≠ 0)
    (hb'σb' : b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' =
      New.locMap (algebraMap F (quadExtField F d)) rfl
        ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField (w.below F)) ^ (-(r_Δ : ℤ))))
    (hu₂_res_ne : ∀ hle : Valued.v u₂ ≤ 1, IsLocalRing.residue (New.LocInt (w.below F)) ⟨u₂, hle⟩ ≠ 0)
    (n_bF w_i : New.LocField (w.below F))
    (hn_bF : b₀ * New.locMap (quadExtGalAut F d).toRingHom hwσ b₀ =
      New.locMap (algebraMap F (quadExtField F d)) rfl n_bF)
    (hΔ_eq_n : Δ = t * n_bF⁻¹ - (n_bF⁻¹) ^ 2 / 4 - (ϖ : New.LocField (w.below F)) * w_i ^ 2)
    (hnb_inv_v : Valued.v (n_bF⁻¹) = WithZero.exp (-(L_min : ℤ)))
    (hϖw2_le : Valued.v ((ϖ : New.LocField (w.below F)) * w_i ^ 2) ≤ WithZero.exp (-(d_Δ : ℤ)))
    (hw_i_le : Valued.v w_i ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)))
    (y_F x_F : New.LocField (w.below F)) :
    WithZero.exp (-(d_Δ : ℤ)) ≤
      Valued.v (Δ + 2 * (ϖ : New.LocField (w.below F)) * w_i * x_F - y_F ^ 2 -
        (ϖ : New.LocField (w.below F)) * x_F ^ 2) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  have hn_bF_eq : n_bF = (ϖ : New.LocField v) ^ (-(L_min : ℤ)) *
      (u₂ ^ 2 + (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2)) := by
    apply ι.injective
    rw [← hn_bF, hbσb₀, hb'σb', ← map_mul]
    congr 1
    have hpow1 : (ϖ : New.LocField v) ^ (-(m_t : ℤ)) * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)) =
        (ϖ : New.LocField v) ^ (-(L_min : ℤ)) := by
      rw [← zpow_add₀ ϖ.ne_zero]; congr 1; omega
    have hpow2 : (ϖ : New.LocField v) ^ (-(m_t : ℤ)) =
        (ϖ : New.LocField v) ^ (-(L_min : ℤ)) * (ϖ : New.LocField v) ^ (r_Δ : ℤ) := by
      rw [← zpow_add₀ ϖ.ne_zero]; congr 1; omega
    calc (ϖ : New.LocField v) ^ (-(m_t : ℤ)) *
          ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ)))
        = u₂ ^ 2 * ((ϖ : New.LocField v) ^ (-(m_t : ℤ)) * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ))) +
          (ϖ : New.LocField v) ^ (-(m_t : ℤ)) / (4 * a₀_u ^ 2) := by ring
      _ = (ϖ : New.LocField v) ^ (-(L_min : ℤ)) *
            (u₂ ^ 2 + (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2)) := by
          rw [hpow1, hpow2]; ring
  let R_b : New.LocField v := u₂ ^ 2 + (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2)
  have hR_b_diff_lt : Valued.v (R_b - u₂ ^ 2) < 1 := by
    rw [show R_b - u₂ ^ 2 = (ϖ : New.LocField v) ^ (r_Δ : ℤ) / (4 * a₀_u ^ 2) by dsimp only [R_b]; ring,
      map_div₀, map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (r_Δ : ℤ) • (-1 : ℤ) = -(r_Δ : ℤ) by simp,
      map_mul, show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow, one_mul,
      map_pow, ha₀_u_v, one_pow, div_one, WithZero.exp_lt_one_iff]
    omega
  have hR_b_v : Valued.v R_b = 1 := by
    rw [show R_b = u₂ ^ 2 + (R_b - u₂ ^ 2) by ring,
      Valued.v.map_add_of_distinct_val (by rw [map_pow, hu₂_v, one_pow]; exact hR_b_diff_lt.ne'),
      map_pow, hu₂_v, one_pow, max_eq_left hR_b_diff_lt.le]
  have hR_b_ne : R_b ≠ 0 := Valued.v.zero_iff.not.mp (hR_b_v ▸ one_ne_zero)
  let q₁ : New.LocField v := (Δ + (ϖ : New.LocField v) * w_i ^ 2) * (ϖ : New.LocField v) ^ (-(d_Δ : ℤ))
  have hq₁_v : Valued.v q₁ ≤ 1 := by
    dsimp only [q₁]
    rw [map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
      show (-(d_Δ : ℤ)) • (-1 : ℤ) = (d_Δ : ℤ) by simp]
    have hsum_le : Valued.v (Δ + (ϖ : New.LocField v) * w_i ^ 2) ≤ WithZero.exp (-(d_Δ : ℤ)) :=
      (Valuation.map_add _ _ _).trans (max_le (hΔ_v ▸ le_refl _) hϖw2_le)
    calc Valued.v (Δ + (ϖ : New.LocField v) * w_i ^ 2) * WithZero.exp (d_Δ : ℤ)
        ≤ WithZero.exp (-(d_Δ : ℤ)) * WithZero.exp (d_Δ : ℤ) :=
          mul_le_mul_of_nonneg_right hsum_le WithZero.exp_pos.le
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have hq₁_eq : q₁ = t_u / R_b - (n_bF⁻¹) ^ 2 / (4 * (ϖ : New.LocField v) ^ (d_Δ : ℤ)) := by
    dsimp only [q₁]
    have h1 : Δ + (ϖ : New.LocField v) * w_i ^ 2 = t * n_bF⁻¹ - (n_bF⁻¹) ^ 2 / 4 := by
      linear_combination hΔ_eq_n
    have hpow1 : (ϖ : New.LocField v) ^ (m_t : ℤ) * (ϖ : New.LocField v) ^ (L_min : ℤ) *
        (ϖ : New.LocField v) ^ (-(d_Δ : ℤ)) = 1 := by
      rw [← zpow_add₀ ϖ.ne_zero, ← zpow_add₀ ϖ.ne_zero,
        show (m_t : ℤ) + (L_min : ℤ) + -(d_Δ : ℤ) = 0 by omega, zpow_zero]
    have hnb_inv : n_bF⁻¹ = (ϖ : New.LocField v) ^ (L_min : ℤ) * R_b⁻¹ := by
      rw [hn_bF_eq, mul_inv_rev, zpow_neg, inv_inv, mul_comm]
    rw [h1, sub_mul]
    congr 1
    · rw [ht_eq, hnb_inv]
      calc ((ϖ : New.LocField v) ^ (m_t : ℤ) * t_u) *
            ((ϖ : New.LocField v) ^ (L_min : ℤ) * R_b⁻¹) * (ϖ : New.LocField v) ^ (-(d_Δ : ℤ))
          = t_u / R_b * ((ϖ : New.LocField v) ^ (m_t : ℤ) * (ϖ : New.LocField v) ^ (L_min : ℤ) *
              (ϖ : New.LocField v) ^ (-(d_Δ : ℤ))) := by ring
        _ = t_u / R_b := by rw [hpow1, mul_one]
    · rw [zpow_neg, inv_eq_one_div]; ring
  have hq₁_approx : Valued.v (q₁ - t_u / u₂ ^ 2) < 1 := by
    rw [hq₁_eq, show t_u / R_b - (n_bF⁻¹) ^ 2 / (4 * (ϖ : New.LocField v) ^ (d_Δ : ℤ)) - t_u / u₂ ^ 2 =
        (t_u / R_b - t_u / u₂ ^ 2) - (n_bF⁻¹) ^ 2 / (4 * (ϖ : New.LocField v) ^ (d_Δ : ℤ)) by ring,
      sub_eq_add_neg]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [show t_u / R_b - t_u / u₂ ^ 2 = t_u * (u₂ ^ 2 - R_b) / (R_b * u₂ ^ 2) by
        field_simp [hR_b_ne, hu₂_ne],
        map_div₀, map_mul, ht_u_v, one_mul, map_mul, hR_b_v, map_pow, hu₂_v, one_pow, mul_one, div_one,
        show u₂ ^ 2 - R_b = -(R_b - u₂ ^ 2) by ring, Valuation.map_neg]
      exact hR_b_diff_lt
    · rw [Valuation.map_neg, map_div₀, map_pow, hnb_inv_v, map_mul,
        show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow, one_mul,
        map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (d_Δ : ℤ) • (-1 : ℤ) = -(d_Δ : ℤ) by simp]
      simp only [WithZero.exp]
      rw [← WithZero.coe_pow, ← WithZero.coe_div, ← WithZero.coe_one, WithZero.coe_lt_coe]
      exact Multiplicative.toAdd_lt.mp (by simp; omega)
  have hq₁_res_ns : ¬ IsSquare (IsLocalRing.residue (New.LocInt v) ⟨q₁, hq₁_v⟩) := by
    have hres_eq' : IsLocalRing.residue (New.LocInt v) ⟨q₁, hq₁_v⟩ =
        IsLocalRing.residue (New.LocInt v) ⟨t_u, ht_u_v.le⟩ /
          (IsLocalRing.residue (New.LocInt v) ⟨u₂, hu₂_v.le⟩) ^ 2 := by
      have hq_tu : IsLocalRing.residue (New.LocInt v) ⟨q₁, hq₁_v⟩ *
          (IsLocalRing.residue (New.LocInt v) ⟨u₂, hu₂_v.le⟩) ^ 2 =
          IsLocalRing.residue (New.LocInt v) ⟨t_u, ht_u_v.le⟩ := by
        rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        refine (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr ?_
        change Valued.v (q₁ * u₂ ^ 2 - t_u) < 1
        rw [show q₁ * u₂ ^ 2 - t_u = (q₁ - t_u / u₂ ^ 2) * u₂ ^ 2 by field_simp [hu₂_ne],
          map_mul, map_pow, hu₂_v, one_pow, mul_one]
        exact hq₁_approx
      exact eq_div_of_mul_eq (pow_ne_zero 2 (hu₂_res_ne hu₂_v.le)) hq_tu
    rw [hres_eq']
    rintro ⟨r, hr⟩
    exact htu_res_ns ⟨r * IsLocalRing.residue (New.LocInt v) ⟨u₂, hu₂_v.le⟩, by
      rw [← div_mul_cancel₀ (IsLocalRing.residue (New.LocInt v) ⟨t_u, ht_u_v.le⟩)
        (pow_ne_zero 2 (hu₂_res_ne hu₂_v.le)), hr]; ring⟩
  have hleft_odd : ∃ e : ℤ,
      Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) =
        WithZero.exp (2 * e - 1) ∧
      WithZero.exp (-(d_Δ : ℤ)) ≤
        Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) := by
    by_cases hx_le : Valued.v x_F ≤ WithZero.exp (-((m_t + s : ℕ) : ℤ))
    · let x₁ : New.LocField v := (x_F - w_i) * (ϖ : New.LocField v) ^ (-((m_t + s : ℕ) : ℤ))
      have hx₁_v : Valued.v x₁ ≤ 1 := by
        dsimp only [x₁]
        rw [map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
          show (-((m_t + s : ℕ) : ℤ)) • (-1 : ℤ) = ((m_t + s : ℕ) : ℤ) by simp]
        have hdiff_le : Valued.v (x_F - w_i) ≤ WithZero.exp (-((m_t + s : ℕ) : ℤ)) := by
          rw [sub_eq_add_neg]
          refine (Valuation.map_add _ _ _).trans (max_le hx_le ?_)
          rw [Valuation.map_neg]; exact hw_i_le.trans (WithZero.exp_le_exp.mpr (by omega))
        calc Valued.v (x_F - w_i) * WithZero.exp ((m_t + s : ℕ) : ℤ)
            ≤ WithZero.exp (-((m_t + s : ℕ) : ℤ)) * WithZero.exp ((m_t + s : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right hdiff_le WithZero.exp_pos.le
          _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      have hqx_v : Valued.v (q₁ - x₁ ^ 2) = 1 := by
        refine le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hq₁_v ?_)) ?_
        · rw [map_pow]; exact pow_le_one₀ zero_le hx₁_v
        · by_contra! hlt
          have hres0 : IsLocalRing.residue (New.LocInt v) (⟨q₁, hq₁_v⟩ - ⟨x₁, hx₁_v⟩ ^ 2) = 0 :=
            (IsLocalRing.residue_eq_zero_iff _).mpr
              ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt)
          rw [map_sub, map_pow, sub_eq_zero] at hres0
          exact hq₁_res_ns ⟨IsLocalRing.residue (New.LocInt v) ⟨x₁, hx₁_v⟩, by rw [hres0, sq]⟩
      have hfact : Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2 =
          (ϖ : New.LocField v) ^ (d_Δ : ℤ) * (q₁ - x₁ ^ 2) := by
        have hp1 : (ϖ : New.LocField v) ^ (d_Δ : ℤ) * (ϖ : New.LocField v) ^ (-(d_Δ : ℤ)) = 1 := by
          rw [← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero]
        have hp2 : (ϖ : New.LocField v) ^ (d_Δ : ℤ) *
            ((ϖ : New.LocField v) ^ (-((m_t + s : ℕ) : ℤ))) ^ 2 = (ϖ : New.LocField v) := by
          rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ ϖ.ne_zero,
            show (d_Δ : ℤ) + (-((m_t + s : ℕ) : ℤ)) * ((2 : ℕ) : ℤ) = 1 by
              rw [hd_odd]; push_cast; ring,
            zpow_one]
        calc Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2
            = (Δ + (ϖ : New.LocField v) * w_i ^ 2) - (ϖ : New.LocField v) * (x_F - w_i) ^ 2 := by ring
          _ = (Δ + (ϖ : New.LocField v) * w_i ^ 2) *
                ((ϖ : New.LocField v) ^ (d_Δ : ℤ) * (ϖ : New.LocField v) ^ (-(d_Δ : ℤ))) -
              ((ϖ : New.LocField v) ^ (d_Δ : ℤ) * ((ϖ : New.LocField v) ^ (-((m_t + s : ℕ) : ℤ))) ^ 2) *
                (x_F - w_i) ^ 2 := by rw [hp1, hp2, mul_one]
          _ = (ϖ : New.LocField v) ^ (d_Δ : ℤ) * (q₁ - x₁ ^ 2) := by
              dsimp only [q₁, x₁]; ring
      have hval_d : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F -
          (ϖ : New.LocField v) * x_F ^ 2) = WithZero.exp (-(d_Δ : ℤ)) := by
        rw [hfact, map_mul, map_zpow₀, hϖv, hqx_v, mul_one, ← WithZero.exp_zsmul]
        congr 1; simp
      refine ⟨-((m_t + s : ℕ) : ℤ), ?_, hval_d.symm.le⟩
      rw [hval_d]; congr 1; omega
    · have hx_gt : WithZero.exp (-((m_t + s : ℕ) : ℤ)) < Valued.v x_F := lt_of_not_ge hx_le
      have hx0 : x_F ≠ 0 := fun h0 ↦ by simp [h0] at hx_gt
      have hϖx2_gt : WithZero.exp (-(d_Δ : ℤ)) < Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
        obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
        rw [← hrx, WithZero.exp, WithZero.coe_lt_coe] at hx_gt
        have hlog := Multiplicative.toAdd_lt.mpr hx_gt
        simp only [toAdd_ofAdd] at hlog
        rw [map_mul, hϖv, map_pow, ← hrx]
        simp only [WithZero.exp]
        rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
        exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
      have hcross_lt : Valued.v (2 * (ϖ : New.LocField v) * w_i * x_F) <
          Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
        rw [map_mul, map_mul, map_mul, h2v, one_mul, map_mul, map_pow, sq, ← mul_assoc]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
          ((hw_i_le.trans (WithZero.exp_le_exp.mpr (by omega))).trans_lt hx_gt)
          (hϖv ▸ WithZero.exp_pos)) (Valued.v.pos_iff.mpr hx0)
      have hΔ_lt_x : Valued.v Δ < Valued.v ((ϖ : New.LocField v) * x_F ^ 2) :=
        hΔ_v ▸ hϖx2_gt
      have heq_val : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F -
          (ϖ : New.LocField v) * x_F ^ 2) = Valued.v ((ϖ : New.LocField v) * x_F ^ 2) := by
        have h12 : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F) <
            Valued.v ((ϖ : New.LocField v) * x_F ^ 2) :=
          (Valuation.map_add _ _ _).trans_lt (max_lt hΔ_lt_x hcross_lt)
        rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact h12.ne),
          Valuation.map_neg, max_eq_right h12.le]
      obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
      refine ⟨Multiplicative.toAdd rx, ?_, hϖx2_gt.le.trans_eq heq_val.symm⟩
      rw [heq_val, map_mul, hϖv, map_pow, ← hrx]
      simp only [WithZero.exp]
      rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj]
      exact Multiplicative.toAdd.injective (by simp; ring)
  obtain ⟨e, he_val, he_ge⟩ := hleft_odd
  have hne_y : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) ≠
      Valued.v (y_F ^ 2) := by
    by_cases hy0 : y_F = 0
    · rw [hy0, zero_pow two_ne_zero, Valuation.map_zero, he_val]; exact WithZero.exp_ne_zero
    · obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
      rw [he_val, map_pow, ← hry, WithZero.exp, ← WithZero.coe_pow, ne_eq, WithZero.coe_inj]
      intro heq
      have hlog := congrArg Multiplicative.toAdd heq
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      omega
  rw [show Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2 =
      (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - (ϖ : New.LocField v) * x_F ^ 2) + -(y_F ^ 2) by ring,
    Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hne_y), Valuation.map_neg]
  exact he_ge.trans (le_max_left _ _)

lemma elliptic_E23_subC_impossible {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ m_t r_Δ L_min : ℕ) (hm_t_2 : 2 * m_t = k) (hr_Δ_def : r_Δ = d_Δ - k)
    (hL_min_eq : L_min = m_t + r_Δ) (hk_lt : k < d_Δ)
    {t t_u Δ : New.LocField (w.below F)}
    (hΔ_ne : Δ ≠ 0) (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (ht_u_v : Valued.v t_u = 1)
    (htu_res_ns : ¬ IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨t_u, ht_u_v.le⟩))
    (ht_eq : t = (ϖ : New.LocField (w.below F)) ^ (m_t : ℤ) * t_u)
    (γ₀' : GL (Fin 2) (New.LocField w)) {a₀ b₀ : New.LocField w} (b' : New.LocField w)
    (hγ'_mat : γ₀'.1 = !![a₀, b₀ * New.locMap (algebraMap F (quadExtField F d)) rfl Δ; b₀, a₀])
    (hb₀_v : Valued.v b₀ = WithZero.exp (L_min : ℤ))
    (hbσb₀ : b₀ * New.locMap (quadExtGalAut F d).toRingHom hwσ b₀ =
      New.locMap (algebraMap F (quadExtField F d)) rfl ((ϖ : New.LocField (w.below F)) ^ (-(m_t : ℤ))) *
        (b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b'))
    (hodd_info : Odd r_Δ → ∃ a₀_u u₂ : New.LocField (w.below F),
      Valued.v a₀_u = 1 ∧ Valued.v u₂ = 1 ∧ u₂ ≠ 0 ∧
      b' * New.locMap (quadExtGalAut F d).toRingHom hwσ b' =
        New.locMap (algebraMap F (quadExtField F d)) rfl
          ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField (w.below F)) ^ (-(r_Δ : ℤ))) ∧
      ∀ hle : Valued.v u₂ ≤ 1, IsLocalRing.residue (New.LocInt (w.below F)) ⟨u₂, hle⟩ ≠ 0)
    {n_bF u_r w_i : New.LocField (w.below F)}
    (hn_bF : b₀ * New.locMap (quadExtGalAut F d).toRingHom hwσ b₀ =
      New.locMap (algebraMap F (quadExtField F d)) rfl n_bF)
    (ha₀_eq : a₀ = b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl u_r +
      New.locMap (algebraMap F (quadExtField F d)) rfl w_i * (π : New.LocField w)))
    (hΔ_eq_n : Δ = t * n_bF⁻¹ - (n_bF⁻¹) ^ 2 / 4 - (ϖ : New.LocField (w.below F)) * w_i ^ 2)
    (hnb_inv_v : Valued.v (n_bF⁻¹) = WithZero.exp (-(L_min : ℤ)))
    (hϖw2_le : Valued.v ((ϖ : New.LocField (w.below F)) * w_i ^ 2) ≤ WithZero.exp (-(d_Δ : ℤ)))
    (hw_i_le : Valued.v w_i ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)))
    (ℓ_tot : ℤ) (z : New.LocField w) (_hℓ_lo : (L_min : ℤ) ≤ ℓ_tot)
    (_hz_le : Valued.v z ≤ WithZero.exp (-(L_min : ℤ)))
    (hval : Valued.v (b₀ * (New.locMap (algebraMap F (quadExtField F d)) rfl Δ -
        z * New.locMap (quadExtGalAut F d).toRingHom hwσ z) +
      a₀ * (New.locMap (quadExtGalAut F d).toRingHom hwσ z - z)) ≤ WithZero.exp (-ℓ_tot)) :
    ℓ_tot ≤ ((L_min + k : ℕ) : ℤ) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  by_contra! hgt
  obtain ⟨⟨y_F, x_F⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ z
  have hmat2 := (elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ₀' hγ'_mat ℓ_tot z).2
    u_r w_i y_F x_F ha₀_eq hdec
  rw [hmat2, map_mul, hb₀_v, sub_eq_add_neg, ← neg_mul, ← map_neg ι,
    v_locMap_add_anti w hram hπv, Valuation.map_neg] at hval
  have hq_le : Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
      (ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-((d_Δ + 1 : ℕ) : ℤ)) := by
    have h1 : WithZero.exp (L_min : ℤ) * Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
        (ϖ : New.LocField v) * x_F ^ 2) ^ 2 ≤ WithZero.exp (-ℓ_tot) := by
      calc WithZero.exp (L_min : ℤ) * Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
            (ϖ : New.LocField v) * x_F ^ 2) ^ 2
          ≤ WithZero.exp (L_min : ℤ) * max _ _ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) WithZero.exp_pos.le
        _ ≤ WithZero.exp (-ℓ_tot) := hval
    have h2 := mul_le_mul_of_nonneg_left h1 (WithZero.exp_pos (a := -(L_min : ℤ))).le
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
  have hfull_ge : WithZero.exp (-(d_Δ : ℤ)) ≤
      Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 - (ϖ : New.LocField v) * x_F ^ 2) := by
    rcases Nat.even_or_odd r_Δ with he | ho
    · exact elliptic_E23_subC_impossible_even v d_Δ
        (by obtain ⟨s, hs⟩ := he; exact ⟨m_t + s, by omega⟩) hΔ_ne hΔ_ns hΔ_v h2v hϖv hw_i_le y_F x_F
    · obtain ⟨a₀_u, u₂, ha₀_u_v, hu₂_v, hu₂_ne, hb'σb', hu₂_res_ne⟩ := hodd_info ho
      obtain ⟨s, hr_eq⟩ := ho
      exact elliptic_E23_subC_impossible_odd w hwσ m_t r_Δ d_Δ L_min hL_min_eq
        s hr_eq (by omega) hϖv h2v ht_u_v htu_res_ns ht_eq hΔ_v b₀ b' hbσb₀ a₀_u u₂
        ha₀_u_v hu₂_v hu₂_ne hb'σb' hu₂_res_ne n_bF w_i hn_bF hΔ_eq_n hnb_inv_v hϖw2_le hw_i_le y_F x_F
  exact (hfull_ge.trans hq_le).not_gt (WithZero.exp_lt_exp.mpr (by omega))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
