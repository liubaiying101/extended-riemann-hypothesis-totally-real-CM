module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP54
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP58Aux2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP58Aux3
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

lemma elliptic_twisted_E1_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (_h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (_ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (hΔ_sq : IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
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
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  obtain ⟨π, ϖ, hπv, hπσ, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
  have h2w : Valued.v (2 : New.LocField w) = 1 := v_two_eq_one_w hd8 w hram
  have h2_ne_w : (2 : New.LocField w) ≠ 0 := by norm_num
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  obtain ⟨π₀, hπ₀_sq⟩ := hΔ_sq
  rw [← sq] at hπ₀_sq
  have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ hΔ_ne (ι.injective (by rw [hπ₀_sq, h0, zero_pow two_ne_zero, map_zero]))
  have hπ₀_σ : σ π₀ = -π₀ := by
    have hsq : (σ π₀) ^ 2 = π₀ ^ 2 := by
      rw [← map_pow, ← hπ₀_sq, locMap_gal_comp_incl, hπ₀_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hfix | hanti
    · exfalso
      obtain ⟨x, hx⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hfix
      exact hΔ_ns ⟨x, ι.injective (by rw [hπ₀_sq, map_mul, hx, sq])⟩
    · exact hanti
  have hπ₀_v : Valued.v π₀ = WithZero.exp (-(d_Δ : ℤ)) := by
    have hsq : Valued.v π₀ ^ 2 = WithZero.exp (-(d_Δ : ℤ)) ^ 2 := by
      rw [← map_pow, ← hπ₀_sq, v_locMap_ram_eq_sq w hram, hΔ_v]
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hπ₀_ne)
    rw [← hr, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hr, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hd_odd : Odd d_Δ := by
    obtain ⟨⟨a, b⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ π₀
    have ha0 : a = 0 := by
      have hσ_dec : σ π₀ = ι a - ι b * (π : New.LocField w) := by
        rw [hdec, map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
      have h2a : 2 * ι a = 0 := by
        calc 2 * ι a = (ι a + ι b * (π : New.LocField w)) + (ι a - ι b * (π : New.LocField w)) := by ring
          _ = π₀ + σ π₀ := by rw [← hdec, ← hσ_dec]
          _ = 0 := by rw [hπ₀_σ, add_neg_cancel]
      exact ι.injective (by rw [map_zero]; exact (mul_eq_zero.mp h2a).resolve_left h2_ne_w)
    have hb_ne : b ≠ 0 := fun h0 ↦ hπ₀_ne (by rw [hdec, ha0, h0, map_zero, zero_mul, add_zero])
    have hv_eq : Valued.v π₀ = Valued.v b ^ 2 * WithZero.exp (-1) := by
      rw [hdec, v_locMap_add_anti w hram hπv, ha0, Valuation.map_zero, zero_pow two_ne_zero,
        max_eq_right zero_le]
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb_ne)
    rw [hπ₀_v, ← hr, ← WithZero.coe_pow] at hv_eq
    simp only [WithZero.exp] at hv_eq
    rw [← WithZero.coe_mul, WithZero.coe_inj] at hv_eq
    have hlog := congrArg Multiplicative.toAdd hv_eq
    simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    exact ⟨(-Multiplicative.toAdd r).toNat, by omega⟩
  obtain ⟨Pw, hPw_γ⟩ := elliptic_twisted_E1_exists_Pw hσ w hwσ h2_ne_w k hdet_v δ₀ hδ₀ γ₀ hnorm₀
    hπ₀_sq hπ₀_ne hπ₀_σ
  have hγ₀_det : Valued.v (γ₀.det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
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
      have hι_v : Valued.v ((ι_loc δ₀).det : New.LocField w) = Valued.v (δ₀.det : New.LocField v) ^ 2 := by
        simpa [ι_loc, Matrix.GeneralLinearGroup.map_det] using v_locMap_ram_eq_sq w hram (δ₀.det : New.LocField v)
      rw [← h1, hι_v, hδ_det]
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr γ₀.det.ne_zero)
    rw [← hr, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hr, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hdet_conj_w (g : GL (Fin 2) (New.LocField w)) :
      Valued.v ((g⁻¹ * γ₀ * σ_loc g).det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, map_mul, map_inv₀, show ((σ_loc g).det : New.LocField w) = σ (g.det : New.LocField w) from by
        change (g.1.map σ).det = σ g.1.det; rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [map_sub, map_mul],
      hσv, mul_right_comm, inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr g.det.ne_zero), one_mul, hγ₀_det]
  have hvalid_ball (ℓ : ℤ) (z : New.LocField w)
      (hb : matBallFn w k ((Pw * glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ₀ *
        σ_loc (Pw * glUpperBot w (π ^ ℓ) 1 z)) = 1) :
      ∃ ℓ_fin : Fin (d_Δ + 1), ℓ = (ℓ_fin.val : ℤ) ∧ Valued.v z ≤ 1 ∧
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ℓ_fin z := by
    dsimp only [matBallFn] at hb
    split_ifs at hb with h
    · have hmat := h.1
      rw [elliptic_twisted_E1_conj_mat w hwσ hπσ γ₀ Pw hPw_γ] at hmat
      have h10 := hmat 1 0
      have h11 := hmat 1 1
      have h01 := hmat 0 1
      change Valued.v ((-1 : New.LocField w) ^ ℓ * (π : New.LocField w) ^ ℓ) ≤ 1 at h10
      change Valued.v (σ z) ≤ 1 at h11
      change Valued.v ((π : New.LocField w) ^ (-ℓ) * (ι t + π₀ - z * σ z)) ≤ 1 at h01
      rw [map_mul, map_zpow₀, map_zpow₀, Valuation.map_neg, Valuation.map_one, one_zpow,
        one_mul, hπv, ← WithZero.exp_zsmul, WithZero.exp_le_one_iff, smul_eq_mul, mul_neg, mul_one] at h10
      have hℓ_nonneg : 0 ≤ ℓ := by omega
      have hz_le1 : Valued.v z ≤ 1 := by rwa [hσv] at h11
      have hval_le : Valued.v (ι t + π₀ - z * σ z) ≤ WithZero.exp (-ℓ) := by
        rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
          show (-ℓ) • (-1 : ℤ) = ℓ by simp] at h01
        have := mul_le_mul_of_nonneg_left h01 (WithZero.exp_pos (a := -ℓ)).le
        rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul, mul_one] at this
      obtain ⟨⟨a, b⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ z
      have hsplit : ι t + π₀ - z * σ z = ι (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) + π₀ := by
        rw [hdec, elliptic_twisted_E1_norm_basis w hwσ hπσ hϖ, map_sub]; ring
      rw [hsplit, elliptic_twisted_E1_max_v w hram d_Δ hd_odd hπ₀_v, max_le_iff] at hval_le
      have hℓ_ub : ℓ ≤ d_Δ := WithZero.exp_le_exp.mp hval_le.2 |> fun hh ↦ by omega
      let ℓ_fin : Fin (d_Δ + 1) := ⟨ℓ.toNat, by omega⟩
      refine ⟨ℓ_fin, (Int.toNat_of_nonneg hℓ_nonneg).symm, hz_le1, ?_⟩
      dsimp only [ellipticTwistedE1Valid, ℓ_fin]
      rw [hsplit, elliptic_twisted_E1_max_v w hram d_Δ hd_odd hπ₀_v, max_le_iff]
      exact ⟨hval_le.1.trans (WithZero.exp_le_exp.mpr (by omega)),
        hval_le.2.trans (WithZero.exp_le_exp.mpr (by omega))⟩
    · exact (one_ne_zero hb.symm).elim
  have hball_valid (ℓ_fin : Fin (d_Δ + 1)) (z : New.LocField w)
      (hz : Valued.v z ≤ 1) (hv : ellipticTwistedE1Valid w hwσ d_Δ t π₀ ℓ_fin z) :
      matBallFn w k ((Pw * glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 z)⁻¹ * γ₀ *
        σ_loc (Pw * glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 z)) = 1 := by
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨?_, hdet_conj_w _⟩)
    rw [elliptic_twisted_E1_conj_mat w hwσ hπσ γ₀ Pw hPw_γ]
    intro i j; fin_cases i <;> fin_cases j
    · change Valued.v (-((-1 : New.LocField w) ^ (ℓ_fin.val : ℤ)) * z) ≤ 1
      rw [neg_mul, Valuation.map_neg, map_mul, map_zpow₀, Valuation.map_neg, Valuation.map_one,
        one_zpow, one_mul]
      exact hz
    · change Valued.v ((π : New.LocField w) ^ (-(ℓ_fin.val : ℤ)) * (ι t + π₀ - z * σ z)) ≤ 1
      rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul, show (-(ℓ_fin.val : ℤ)) • (-1 : ℤ) = (ℓ_fin.val : ℤ) by simp]
      calc WithZero.exp (ℓ_fin.val : ℤ) * Valued.v (ι t + π₀ - z * σ z)
          ≤ WithZero.exp (ℓ_fin.val : ℤ) * WithZero.exp (-(ℓ_fin.val : ℤ)) :=
            mul_le_mul_of_nonneg_left hv WithZero.exp_pos.le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · change Valued.v ((-1 : New.LocField w) ^ (ℓ_fin.val : ℤ) * (π : New.LocField w) ^ (ℓ_fin.val : ℤ)) ≤ 1
      rw [map_mul, map_zpow₀, Valuation.map_neg, Valuation.map_one, one_zpow, one_mul,
        map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show (ℓ_fin.val : ℤ) • (-1 : ℤ) = -(ℓ_fin.val : ℤ) by simp, WithZero.exp_le_one_iff]
      omega
    · change Valued.v (σ z) ≤ 1; rwa [hσv]
  rw [elliptic_w_sum_eq hd hd8 hσ w hwσ hram k d_Δ hΔ_ns hΔ_v δ₀ hδ₀ γ₀ hnorm₀
    hπv hπσ Pw d_Δ (ellipticTwistedE1Valid w hwσ d_Δ t π₀) hvalid_ball
    (fun ℓ_fin z₁ z₂ hz₁ hz₂ hd_z ↦
      elliptic_twisted_E1_valid_cong w hwσ d_Δ t π₀ ℓ_fin z₁ z₂ hz₁ hz₂ hd_z) hball_valid]
  let B₀_w := locIntBallSubgroup w 0
  let f_card (ℓ : ℕ) : ℂ :=
    if hℓ : ℓ < d_Δ + 1 then
      (Nat.card {z : B₀_w ⧸ (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w //
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ⟩ z.out.1} : ℂ)
    else 0
  have hsum_range :
      ∑ ℓ : Fin (d_Δ + 1), (Nat.card {z : B₀_w ⧸ (locIntBallSubgroup w (ℓ.val : ℤ)).addSubgroupOf B₀_w //
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ℓ z.out.1} : ℂ) = ∑ ℓ ∈ Finset.range (d_Δ + 1), f_card ℓ := by
    rw [← Fin.sum_univ_eq_sum_range f_card]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [f_card]
    simp only [ℓ.isLt, ↓reduceDIte, Fin.eta]
  rw [hsum_range]
  have hf_le_k (ℓ : ℕ) (hℓ_lt : ℓ < d_Δ + 1) (hℓ_k : ℓ ≤ k) : f_card ℓ = (v.q : ℂ) ^ (ℓ / 2) := by
    simp only [f_card, hℓ_lt, ↓reduceDIte]
    exact elliptic_twisted_E1_card_le hd hd8 hσ w hwσ hram k d_Δ hd_odd hΔ_v hk_le hdet_v
      hπ₀_v hπv hπσ hϖv hϖ ℓ hℓ_lt hℓ_k
  by_cases hkd : k = d_Δ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkd h, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    rw [hf_le_k ℓ hℓ (by omega)]
  · have hk_lt : k < d_Δ := lt_of_le_of_ne hk_le hkd
    have hΔ_lt : Valued.v Δ < Valued.v (t ^ 2 - Δ) := by
      rw [hΔ_v, hdet_v]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ht2_v : Valued.v (t ^ 2) = WithZero.exp (-(k : ℤ)) := by
      rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring, Valued.v.map_add_of_distinct_val hΔ_lt.ne',
        max_eq_left hΔ_lt.le, hdet_v]
    have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using ht2_v.symm)
    have hk_even : Even k := by
      obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
      rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
      have hlog := congrArg Multiplicative.toAdd ht2_v
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      exact ⟨(-Multiplicative.toAdd r).toNat, by omega⟩
    let m_t := k / 2
    have hm_t_2 : 2 * m_t = k := by obtain ⟨s, rfl⟩ := hk_even; dsimp only [m_t]; omega
    have ht_v : Valued.v t = WithZero.exp (-(m_t : ℤ)) := by
      obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
      rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
      have hlog := congrArg Multiplicative.toAdd ht2_v
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hr, WithZero.exp, WithZero.coe_inj]
      exact Multiplicative.toAdd.injective (by simp; omega)
    let tu : (New.LocField v)ˣ := Units.mk0 t ht_ne
    have hf_gt_k (ℓ : ℕ) (hℓ_lt : ℓ < d_Δ + 1) (hk_l : k < ℓ) :
        f_card ℓ = if localQuadCharVal F d w hwσ t = 1 then 2 * (v.q : ℂ) ^ (ℓ / 2) else 0 := by
      simp only [f_card, hℓ_lt, ↓reduceDIte]
      by_cases hχ1 : localQuadCharVal F d w hwσ t = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hχ1 h]
        have hχu : localQuadChar F d w hwσ tu = 1 := by
          simpa [localQuadCharVal, ht_ne, tu] using hχ1
        let t₀_u := tu * ϖ ^ (-(m_t : ℤ))
        have ht₀_v : Valued.v (t₀_u : New.LocField v) = 1 := by
          dsimp only [t₀_u, tu]
          rw [Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, map_mul, ht_v, map_zpow₀, hϖv,
            ← WithZero.exp_zsmul, show (-(m_t : ℤ)) • (-1 : ℤ) = (m_t : ℤ) by simp,
            ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
        have hχ_t₀ : localQuadChar F d w hwσ t₀_u = 1 := by
          dsimp only [t₀_u]
          rw [localQuadChar_mul hd hd8 hσ w hwσ hram]
          have hpow : localQuadChar F d w hwσ (ϖ ^ (-(m_t : ℤ))) = 1 := by
            simp only [localQuadChar]
            exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨π ^ (-(m_t : ℤ)), Units.ext (by
              change ι ((ϖ ^ (-(m_t : ℤ)) : (New.LocField v)ˣ).1) =
                (π ^ (-(m_t : ℤ)) : (New.LocField w)ˣ).1 * σ ((π ^ (-(m_t : ℤ)) : (New.LocField w)ˣ).1)
              rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hϖ, mul_zpow])⟩ h
          rw [hχu, hpow, mul_one]
        have ht₀_sq : IsSquare (IsLocalRing.residue (New.LocInt v) ⟨t₀_u.1, ht₀_v.le⟩) :=
          (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram t₀_u ht₀_v).mp hχ_t₀
        rcases Nat.even_or_odd m_t with ⟨s, hs⟩ | ⟨s, hs⟩
        · have hm_t_eq : m_t = 2 * s := by omega
          have ht_eq : t = (ϖ : New.LocField v) ^ (2 * (s : ℤ)) * t₀_u.1 := by
            dsimp only [t₀_u, tu]
            rw [Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, mul_left_comm, ← zpow_add₀ ϖ.ne_zero,
              show (2 * (s : ℤ) + -(m_t : ℤ)) = 0 by omega, zpow_zero, mul_one]
          exact elliptic_twisted_E1_card_gt_even hd hd8 hσ w hwσ hram k d_Δ hd_odd hπ₀_v hπv hπσ hϖv hϖ
            ℓ hℓ_lt hk_l m_t hm_t_2 ht_v t₀_u ht₀_v ht₀_sq s hm_t_eq ht_eq
        · have hm_t_eq : m_t = 2 * s + 1 := by omega
          have ht_eq : t = (ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) * t₀_u.1 := by
            dsimp only [t₀_u, tu]
            rw [Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, mul_left_comm,
              ← zpow_add₀ ϖ.ne_zero, show ((2 * s + 1 : ℕ) : ℤ) + -(m_t : ℤ) = 0 by omega, zpow_zero, mul_one]
          exact elliptic_twisted_E1_card_gt_odd hd hd8 hσ w hwσ hram k d_Δ hd_odd hπ₀_v hπv hπσ hϖv hϖ
            ℓ hℓ_lt hk_l m_t hm_t_2 ht_v t₀_u ht₀_v ht₀_sq s hm_t_eq ht_eq
      · have hχ_neg1 : localQuadCharVal F d w hwσ t = -1 := by
          rcases localQuadChar_sq w hwσ tu with h | h
          · exact absurd (by simp [localQuadCharVal, ht_ne, tu, h]) hχ1
          · simp [localQuadCharVal, ht_ne, tu, h]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hχ1]
        exact elliptic_twisted_E1_card_gt_neg hd hd8 hσ w hwσ hram d_Δ hd_odd ht_ne m_t ht_v
          hπ₀_v hπv hπσ hϖ ℓ hℓ_lt (by omega) hχ_neg1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd]
    have hsplit_sum : ∑ ℓ ∈ Finset.range (d_Δ + 1), f_card ℓ =
        ∑ ℓ ∈ Finset.range (k + 1), f_card ℓ + ∑ ℓ ∈ Finset.Icc (k + 1) d_Δ, f_card ℓ := by
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) d_Δ) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr (by
        ext ℓ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega) fun _ _ ↦ rfl
    rw [hsplit_sum, mul_add]
    have h1_sum : ∑ ℓ ∈ Finset.range (k + 1), f_card ℓ = ∑ ℓ ∈ Finset.range (k + 1), (v.q : ℂ) ^ (ℓ / 2) :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [Finset.mem_range] at hℓ; exact hf_le_k ℓ (by omega) (by omega)
    have h2_sum : ∑ ℓ ∈ Finset.Icc (k + 1) d_Δ, f_card ℓ =
        ∑ ℓ ∈ Finset.Icc (k + 1) d_Δ,
          (if localQuadCharVal F d w hwσ t = 1 then 2 * (v.q : ℂ) ^ (ℓ / 2) else 0) :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [Finset.mem_Icc] at hℓ; exact hf_gt_k ℓ (by omega) (by omega)
    rw [h1_sum, h2_sum]
    have hrhs_split : ∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2) =
        ∑ m ∈ Finset.range (k + 1), (v.q : ℂ) ^ (m / 2) +
        ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2) := by
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) d_Δ) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr (by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega) fun _ _ ↦ rfl
    rw [hrhs_split]
    by_cases hχ1 : localQuadCharVal F d w hwσ t = 1
    · simp only [hχ1, ↓reduceIte, mul_one, ← Finset.mul_sum]; ring
    · have hχ_neg1 : localQuadCharVal F d w hwσ t = -1 := by
        rcases localQuadChar_sq w hwσ tu with h | h
        · exact absurd (by simp [localQuadCharVal, ht_ne, tu, h]) hχ1
        · simp [localQuadCharVal, ht_ne, tu, h]
      have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
      simp only [hχ_neg1, hne1, ↓reduceIte, Finset.sum_const_zero]; ring

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
