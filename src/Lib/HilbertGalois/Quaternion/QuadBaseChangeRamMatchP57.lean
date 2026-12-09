module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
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

lemma elliptic_even_k_of_nonsquare_w {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {k d_Δ : ℕ} {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (hΔ_nsw : ¬ IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
    Even k := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  by_cases hkd : k = d_Δ
  · subst hkd
    by_contra! hk_odd
    have hkd_odd : Odd k := hk_odd
    have ht2_lt : Valued.v (t ^ 2) < Valued.v Δ := by
      have hne : Valued.v (t ^ 2) ≠ Valued.v Δ := by
        intro heq
        rw [hΔ_v] at heq
        have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using heq.symm)
        obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
        rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at heq
        have hlog := congrArg Multiplicative.toAdd heq
        simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        obtain ⟨s, hs⟩ := hkd_odd
        omega
      refine lt_of_le_of_ne ?_ hne
      by_contra! hgt
      have hv_eq : Valued.v (t ^ 2 - Δ) = Valued.v (t ^ 2) := by
        rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hgt.ne')]
        exact max_eq_left (by rw [Valuation.map_neg]; exact hgt.le)
      rw [hdet_v] at hv_eq
      have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simp [h0] at hv_eq)
      obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
      rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hv_eq
      have hlog := congrArg Multiplicative.toAdd hv_eq
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      obtain ⟨s, hs⟩ := hkd_odd
      omega
    obtain ⟨π, ϖ, hπv, hπσ, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
    have hdet_norm : localQuadChar F d w hwσ (δ₀.det) = 1 := by
      have hι_det : Units.map ι.toMonoidHom δ₀.det =
          γ₀.det * Units.map σ.toMonoidHom γ₀.det := by
        have hd_eq := congrArg Matrix.GeneralLinearGroup.det hnorm₀
        simpa [Matrix.GeneralLinearGroup.map_det, ι, σ] using hd_eq
      simp only [localQuadChar]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨γ₀.det, hι_det⟩ h
    have hdet_val : (δ₀.det : New.LocField v) = t ^ 2 - Δ := by
      change δ₀.1.det = _; rw [hδ₀, Matrix.det_fin_two_of, mul_one, sq]
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
    let mΔ := Units.mk0 (-Δ) (neg_ne_zero.mpr hΔ_ne)
    let q_1 : (New.LocField v)ˣ := δ₀.det * mΔ⁻¹
    have hq1_val : (q_1 : New.LocField v) = 1 - t ^ 2 / Δ := by
      dsimp only [q_1, mΔ]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, hdet_val]
      field_simp [hΔ_ne]; ring
    have hq1_lt : Valued.v ((q_1 : New.LocField v) - 1) < 1 := by
      rw [hq1_val, show 1 - t ^ 2 / Δ - 1 = -(t ^ 2 / Δ) by ring, Valuation.map_neg, map_div₀]
      by_cases ht0 : t = 0
      · simp [ht0]
      · obtain ⟨rt, hrt⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr (pow_ne_zero 2 ht0))
        obtain ⟨rΔ, hrΔ⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hΔ_ne)
        rw [← hrt, ← hrΔ, WithZero.coe_lt_coe] at ht2_lt
        have hlog := Multiplicative.toAdd_lt.mpr ht2_lt
        rw [← hrt, ← hrΔ, ← WithZero.coe_div, ← WithZero.coe_one, WithZero.coe_lt_coe]
        exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_div, toAdd_one]; omega)
    have hχ_q1 : localQuadChar F d w hwσ q_1 = 1 :=
      localQuadChar_one_add_lt hd hd8 hσ w hwσ hram hq1_lt
    have hχ_mΔ : localQuadChar F d w hwσ mΔ = 1 := by
      have hmul := localQuadChar_mul hd hd8 hσ w hwσ hram q_1 mΔ
      rw [show q_1 * mΔ = δ₀.det from by dsimp only [q_1]; group, hdet_norm, hχ_q1, one_mul] at hmul
      exact hmul.symm
    have hχ_ϖ : localQuadChar F d w hwσ ϖ = 1 := by
      simp only [localQuadChar]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨π, Units.ext hϖ⟩ h
    let u_neg := mΔ * ϖ ^ (-(k : ℤ))
    have hu_v : Valued.v (u_neg : New.LocField v) = 1 := by
      dsimp only [u_neg, mΔ]
      rw [Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, map_mul, Valuation.map_neg, hΔ_v,
        map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (-(k : ℤ)) • (-1 : ℤ) = (k : ℤ) by simp,
        ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have hχ_u : localQuadChar F d w hwσ u_neg = 1 := by
      dsimp only [u_neg]
      rw [localQuadChar_mul hd hd8 hσ w hwσ hram]
      have hpow : ∀ n : ℤ, localQuadChar F d w hwσ (ϖ ^ n) = 1 := fun n ↦ by
        simp only [localQuadChar]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨π ^ n, Units.ext (by
          change ι ((ϖ ^ n : (New.LocField v)ˣ).1) =
            (π ^ n : (New.LocField w)ˣ).1 * σ ((π ^ n : (New.LocField w)ˣ).1)
          rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hϖ, mul_zpow])⟩ h
      rw [hχ_mΔ, hpow, mul_one]
    have hu_sq : IsSquare (IsLocalRing.residue (New.LocInt v) ⟨u_neg.1, hu_v.le⟩) :=
      (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram u_neg hu_v).mp hχ_u
    obtain ⟨r_res, hr_res⟩ := hu_sq
    obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective r_res
    have hx₀_v : Valued.v (x₀ : New.LocField v) = 1 := by
      by_contra! hne
      have hlt : Valued.v (x₀ : New.LocField v) < 1 := lt_of_le_of_ne x₀.2 hne
      have hr0 : r_res = 0 := hx₀ ▸ (IsLocalRing.residue_eq_zero_iff x₀).mpr
        ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt)
      rw [hr0, mul_zero] at hr_res
      exact ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hr_res)).ne hu_v
    have hsub_lt : Valued.v ((x₀ : New.LocField v) ^ 2 - u_neg.1) < Valued.v (4 : New.LocField v) := by
      rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
      have hsub_res : IsLocalRing.residue (New.LocInt v) (x₀ ^ 2 - ⟨u_neg.1, hu_v.le⟩) = 0 := by
        rw [map_sub, map_pow, hx₀, hr_res, sq, sub_self]
      exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hsub_res)
    obtain ⟨r₀, hr₀_sq, _⟩ := hensel_sq_locField v hx₀_v hsub_lt
    have hιϖ_sq : ι (-ϖ : New.LocField v) = (π : New.LocField w) ^ 2 := by
      rw [map_neg, hϖ, hπσ]; ring
    apply hΔ_nsw
    refine ⟨(π : New.LocField w) ^ k * ι r₀, ?_⟩
    have hΔ_eq : Δ = (-(ϖ : New.LocField v)) ^ k * u_neg.1 := by
      dsimp only [u_neg, mΔ]
      rw [Units.val_mul, Units.val_mk0, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
      obtain ⟨s, hs⟩ := hkd_odd
      have hpow1 : (-1 : New.LocField v) ^ k = -1 := by
        rw [hs, pow_add, pow_mul]; norm_num
      rw [show (-(ϖ : New.LocField v)) ^ k = (-1 : New.LocField v) ^ k * (ϖ : New.LocField v) ^ k by
        rw [← mul_pow]; simp, hpow1]
      field_simp [show (ϖ : New.LocField v) ≠ 0 from ϖ.ne_zero]
    rw [hΔ_eq, map_mul, map_pow, hιϖ_sq, ← hr₀_sq, map_pow]; ring
  · have hk_lt : k < d_Δ := lt_of_le_of_ne hk_le hkd
    have hΔ_lt : Valued.v Δ < Valued.v (t ^ 2 - Δ) := by
      rw [hΔ_v, hdet_v]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ht2_v : Valued.v (t ^ 2) = WithZero.exp (-(k : ℤ)) := by
      rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring, Valued.v.map_add_of_distinct_val hΔ_lt.ne',
        max_eq_left hΔ_lt.le, hdet_v]
    have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using ht2_v.symm)
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
    rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
    have hlog := congrArg Multiplicative.toAdd ht2_v
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    exact ⟨(-Multiplicative.toAdd r).toNat, by omega⟩

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
