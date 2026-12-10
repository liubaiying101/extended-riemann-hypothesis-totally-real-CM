module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP61
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP62
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP63Aux1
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

lemma elliptic_twisted_E23_subA {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_eq : k = d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (hk_even : Even k)
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ₀
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ₀ * σ_loc q.out)) =
    2 * (∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2)) +
      (if k = d_Δ then 0
       else 2 * localQuadCharVal F d w hwσ t *
         ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2)) := by
  intro v σ_loc K_w Z_γ c_Δ
  subst hk_eq
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero]
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  obtain ⟨π, ϖ, hπv, hπσ, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  let m_t := k / 2
  have hm_t_2 : 2 * m_t = k := by obtain ⟨s, rfl⟩ := hk_even; dsimp only [m_t]; omega
  obtain ⟨hb₀_ne, hγ_mat, n_bF, u_r, w_i, hn_bF_ne, hn_bF, hu_r, ha₀_eq, hΔ_eq, hsq_eq⟩ :=
    elliptic_norm_ab_eqs hd hd8 hσ w hwσ hram hπv hπσ hϖ hΔ_ns δ₀ hδ₀ γ₀ hnorm₀
  let a₀ := γ₀.1 0 0
  let b₀ := γ₀.1 1 0
  have ht_le_m : Valued.v t ≤ WithZero.exp (-(m_t : ℤ)) := by
    by_contra! hgt
    have ht2_gt : Valued.v Δ < Valued.v (t ^ 2) := by
      have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      obtain ⟨rt, hrt⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
      rw [← hrt, WithZero.exp, WithZero.coe_lt_coe] at hgt
      have hlog := Multiplicative.toAdd_lt.mpr hgt
      simp only [toAdd_ofAdd] at hlog
      rw [hΔ_v, map_pow, ← hrt, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
      exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
    have hdet_eq : Valued.v (t ^ 2 - Δ) = Valued.v (t ^ 2) := by
      rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact ht2_gt.ne'),
        max_eq_left (by rw [Valuation.map_neg]; exact ht2_gt.le)]
    rw [hdet_v] at hdet_eq
    exact ht2_gt.ne (by rw [hΔ_v, ← hdet_eq])
  have hanti (x y : New.LocField v) :
      Valued.v (x ^ 2 + (ϖ : New.LocField v) * y ^ 2) =
        max (Valued.v x ^ 2) (Valued.v y ^ 2 * WithZero.exp (-1)) := by
    by_cases hx0 : x = 0
    · simp [hx0, hϖv, mul_comm]
    · by_cases hy0 : y = 0
      · simp [hy0]
      · have hne : Valued.v (x ^ 2) ≠ Valued.v ((ϖ : New.LocField v) * y ^ 2) := by
          intro heq
          obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
          obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
          rw [map_pow, map_mul, map_pow, hϖv, ← hrx, ← hry, WithZero.exp, ← WithZero.coe_pow,
            ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj] at heq
          have hlog := congrArg Multiplicative.toAdd heq
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          omega
        rw [Valued.v.map_add_of_distinct_val hne, map_pow, map_mul, map_pow, hϖv, mul_comm (WithZero.exp (-1))]
  have hmax_k : max (Valued.v (n_bF⁻¹ / 2 - t) ^ 2) (Valued.v w_i ^ 2 * WithZero.exp (-1)) =
      WithZero.exp (-(k : ℤ)) := by
    rw [← hanti, hsq_eq, hdet_v]
  have hw_i_le : Valued.v w_i ≤ WithZero.exp (-(m_t : ℤ)) := by
    have hle : Valued.v w_i ^ 2 * WithZero.exp (-1) ≤ WithZero.exp (-(k : ℤ)) := hmax_k ▸ le_max_right _ _
    by_cases hw0 : w_i = 0
    · simp [hw0]
    · obtain ⟨rw, hrw⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hw0)
      rw [← hrw, ← WithZero.coe_pow] at hle
      simp only [WithZero.exp] at hle
      rw [← WithZero.coe_mul, WithZero.coe_le_coe] at hle
      have hlog := Multiplicative.toAdd_le.mpr hle
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hrw, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
  have hnb_inv_le : Valued.v (n_bF⁻¹) ≤ WithZero.exp (-(m_t : ℤ)) := by
    have h1 : Valued.v (n_bF⁻¹ / 2 - t) ^ 2 ≤ WithZero.exp (-(k : ℤ)) := hmax_k ▸ le_max_left _ _
    have hdiff_le : Valued.v (n_bF⁻¹ / 2 - t) ≤ WithZero.exp (-(m_t : ℤ)) := by
      by_cases h0 : n_bF⁻¹ / 2 - t = 0
      · simp [h0]
      · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr h0)
        rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at h1
        have hlog := Multiplicative.toAdd_le.mpr h1
        simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        rw [← hr, WithZero.exp, WithZero.coe_le_coe]
        exact Multiplicative.toAdd_le.mp (by simp; omega)
    have hhalf_le : Valued.v (n_bF⁻¹ / 2) ≤ WithZero.exp (-(m_t : ℤ)) := by
      rw [show n_bF⁻¹ / 2 = (n_bF⁻¹ / 2 - t) + t by ring]
      exact (Valuation.map_add _ _ _).trans (max_le hdiff_le ht_le_m)
    simpa [map_div₀, h2v] using hhalf_le
  have hnb_inv_v : Valued.v (n_bF⁻¹) = WithZero.exp (-(m_t : ℤ)) := by
    refine le_antisymm hnb_inv_le ?_
    by_contra! hlt
    have ht_term : Valued.v (t * n_bF⁻¹) < WithZero.exp (-(k : ℤ)) := by
      rw [map_mul]
      calc Valued.v t * Valued.v n_bF⁻¹
          < WithZero.exp (-(m_t : ℤ)) * WithZero.exp (-(m_t : ℤ)) := by
            by_cases ht0 : t = 0
            · simp [ht0, WithZero.exp_pos]
            · exact (mul_le_mul_of_nonneg_right ht_le_m zero_le).trans_lt
                (mul_lt_mul_of_pos_left hlt WithZero.exp_pos)
        _ = WithZero.exp (-(k : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    have hsq_term : Valued.v ((n_bF⁻¹) ^ 2 / 4) < WithZero.exp (-(k : ℤ)) := by
      rw [map_div₀, show Valued.v (4 : New.LocField v) = 1 from by
          rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow],
        div_one, map_pow]
      calc Valued.v n_bF⁻¹ ^ 2 < (WithZero.exp (-(m_t : ℤ))) ^ 2 := by
            have h0 : 0 ≤ Valued.v n_bF⁻¹ := zero_le
            exact pow_lt_pow_left₀ hlt h0 two_ne_zero
        _ = WithZero.exp (-(k : ℤ)) := by
            simp only [WithZero.exp]; rw [← WithZero.coe_pow]; congr 1
            exact Multiplicative.toAdd.injective (by simp; omega)
    have hwi_term : Valued.v ((ϖ : New.LocField v) * w_i ^ 2) < WithZero.exp (-(k : ℤ)) := by
      rw [map_mul, hϖv, map_pow]
      calc WithZero.exp (-1) * Valued.v w_i ^ 2
          ≤ WithZero.exp (-1) * (WithZero.exp (-(m_t : ℤ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hw_i_le 2) WithZero.exp_pos.le
        _ = WithZero.exp (-1 + -(k : ℤ)) := by
            simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul]; congr 1
            exact Multiplicative.toAdd.injective (by simp; omega)
        _ < WithZero.exp (-(k : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
    have hbad : Valued.v Δ < WithZero.exp (-(k : ℤ)) := by
      rw [hΔ_eq, sub_eq_add_neg, sub_eq_add_neg]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt
        ((Valuation.map_add _ _ _).trans_lt (max_lt ht_term (by rw [Valuation.map_neg]; exact hsq_term)))
        (by rw [Valuation.map_neg]; exact hwi_term))
    exact hbad.ne hΔ_v
  have hu_r_v : Valued.v u_r = WithZero.exp (-(m_t : ℤ)) := by
    rw [hu_r, map_div₀, h2v, div_one, hnb_inv_v]
  have hb₀_v : Valued.v b₀ = WithZero.exp (m_t : ℤ) := by
    have hsq : Valued.v b₀ ^ 2 = WithZero.exp (m_t : ℤ) ^ 2 := by
      rw [sq, show Valued.v b₀ * Valued.v b₀ = Valued.v (b₀ * σ b₀) by rw [map_mul, hσv],
        hn_bF, v_locMap_ram_eq_sq w hram]
      have hn : Valued.v n_bF = WithZero.exp (m_t : ℤ) := by
        rw [← inv_inv n_bF, map_inv₀, hnb_inv_v, ← WithZero.exp_neg, neg_neg]
      rw [hn]
    obtain ⟨rb, hrb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb₀_ne)
    rw [← hrb, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hrb, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have ha₀_v : Valued.v a₀ = WithZero.exp (-(m_t : ℤ)) := by
    have hw_le' : Valued.v w_i ^ 2 * WithZero.exp (-1) ≤ WithZero.exp (-(m_t : ℤ)) ^ 2 := by
      have hm1 : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
      calc Valued.v w_i ^ 2 * WithZero.exp (-1)
          ≤ (WithZero.exp (-(m_t : ℤ))) ^ 2 * 1 :=
            mul_le_mul (pow_le_pow_left' hw_i_le 2) hm1 WithZero.exp_pos.le zero_le
        _ = WithZero.exp (-(m_t : ℤ)) ^ 2 := mul_one _
    dsimp only [a₀]
    rw [ha₀_eq, map_mul, hb₀_v, v_locMap_add_anti w hram hπv, hu_r_v, max_eq_left hw_le']
    simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have ha₀_le : Valued.v a₀ ≤ 1 := ha₀_v.le.trans (WithZero.exp_le_one_iff.mpr (by omega))
  have hγ_det : Valued.v (γ₀.det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
    have hι_det : (ι_loc δ₀).det = γ₀.det * Units.map σ.toMonoidHom γ₀.det := by
      have hd_eq := congrArg Matrix.GeneralLinearGroup.det hnorm₀
      simpa [ι_loc, Matrix.GeneralLinearGroup.map_det, ι, σ] using hd_eq
    have hsq : Valued.v (γ₀.det : New.LocField w) ^ 2 = WithZero.exp (-(k : ℤ)) ^ 2 := by
      have h1 := congrArg (fun u : (New.LocField w)ˣ ↦ Valued.v (u : New.LocField w)) hι_det
      rw [Units.val_mul, map_mul] at h1
      change Valued.v ((ι_loc δ₀).det : New.LocField w) =
          Valued.v (γ₀.det : New.LocField w) * Valued.v (σ (γ₀.det : New.LocField w)) at h1
      rw [hσv, ← sq] at h1
      have hδ_det : Valued.v (δ₀.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
        change Valued.v δ₀.1.det = _; rw [hδ₀, Matrix.det_fin_two_of, mul_one, ← sq]; exact hdet_v
      rw [← h1, show Valued.v ((ι_loc δ₀).det : New.LocField w) = Valued.v (δ₀.det : New.LocField v) ^ 2 from by
        simpa [ι_loc, Matrix.GeneralLinearGroup.map_det] using v_locMap_ram_eq_sq w hram (δ₀.det : New.LocField v), hδ_det]
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr γ₀.det.ne_zero)
    rw [← hr, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hr, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have himpossible : ∀ (ℓ_tot : ℤ) (z : New.LocField w), (m_t : ℤ) ≤ ℓ_tot →
      Valued.v z ≤ WithZero.exp (-(m_t : ℤ)) →
      Valued.v (b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z)) ≤ WithZero.exp (-ℓ_tot) →
      ℓ_tot ≤ (m_t + k : ℤ) := fun ℓ_tot z hℓ_lo _hz_le hval ↦
    elliptic_E23_subA_impossible hd hd8 hσ w hwσ hram k m_t hm_t_2 hΔ_ne hΔ_ns hΔ_v hπv hπσ
      hϖv hϖ h2v γ₀ hγ_mat ha₀_eq hw_i_le hu_r_v hb₀_v ℓ_tot z hℓ_lo hval
  rw [elliptic_w_Lmin_sum_eq hd hd8 hσ w hwσ hram k k m_t k hΔ_ns hΔ_v δ₀ hδ₀ γ₀ hnorm₀
    hπv hπσ hϖ hγ_mat ha₀_le hb₀_v hγ_det himpossible]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (Nat.card {z' : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) *
            σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) +
          a₀ * (σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) -
            (π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) ≤
          WithZero.exp (-((m_t + j : ℕ) : ℤ))} : ℂ))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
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
  have hP_iff (y_F x_F : New.LocField v)
      (_hy : Valued.v y_F ≤ WithZero.exp (-(((m_t + 1) / 2 : ℕ) : ℤ)))
      (_hx : Valued.v x_F ≤ WithZero.exp (-((m_t / 2 : ℕ) : ℤ))) :
      Valued.v (b₀ * (ι Δ - (ι y_F + ι x_F * (π : New.LocField w)) *
            σ (ι y_F + ι x_F * (π : New.LocField w))) +
          a₀ * (σ (ι y_F + ι x_F * (π : New.LocField w)) -
            (ι y_F + ι x_F * (π : New.LocField w)))) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) ↔
        Valued.v y_F ≤ WithZero.exp (-(((M_w + 1) / 2 : ℕ) : ℤ)) ∧
        Valued.v x_F ≤ WithZero.exp (-((M_w / 2 : ℕ) : ℤ)) := by
    rw [(elliptic_w_glUpperBot_conj_mat hσ w hwσ hram hπσ hϖ γ₀ hγ_mat 0 _).2 u_r w_i y_F x_F ha₀_eq rfl,
      map_mul, hb₀_v, sub_eq_add_neg, ← neg_mul, ← map_neg ι, v_locMap_add_anti w hram hπv, Valuation.map_neg]
    have hshift :
        WithZero.exp (m_t : ℤ) * max
          (Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
            (ϖ : New.LocField v) * x_F ^ 2) ^ 2)
          (Valued.v (2 * u_r * x_F) ^ 2 * WithZero.exp (-1)) ≤ WithZero.exp (-((m_t + j : ℕ) : ℤ)) ↔
        Valued.v (Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
          (ϖ : New.LocField v) * x_F ^ 2) ≤ WithZero.exp (-(M_w : ℤ)) ∧
        Valued.v (u_r * x_F) ≤ WithZero.exp (-((m_t + j / 2 : ℕ) : ℤ)) := by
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
        · by_cases hq0 : Δ + 2 * (ϖ : New.LocField v) * w_i * x_F - y_F ^ 2 -
              (ϖ : New.LocField v) * x_F ^ 2 = 0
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
    rw [hshift]
    exact elliptic_quad_box_iff hd8 w hram hϖv hΔ_v (by omega) (by omega) hu_r_v hw_i_le
  rw [elliptic_w_shifted_box_card hd hd8 hσ w hwσ hram hπv hπσ hϖv hϖ
    (by omega) (by omega) (by omega) (by omega) _ hP_cong hP_iff, Nat.cast_pow]
  congr 2; omega

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
