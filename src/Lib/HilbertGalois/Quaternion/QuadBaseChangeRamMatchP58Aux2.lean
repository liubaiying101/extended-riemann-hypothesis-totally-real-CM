module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP58Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP56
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

lemma elliptic_twisted_E1_card_le {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) (hd_odd : Odd d_Δ) {t Δ : New.LocField (w.below F)}
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    {π₀ : New.LocField w} (hπ₀_v : Valued.v π₀ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (ℓ : ℕ) (hℓ_lt : ℓ < d_Δ + 1) (hℓ_k : ℓ ≤ k) :
    (Nat.card {z : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z.out.1} : ℂ) =
      ((w.below F).q : ℂ) ^ (ℓ / 2) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  have ht_bound : Valued.v t ≤ WithZero.exp (-(((ℓ + 1) / 2 : ℕ) : ℤ)) := by
    by_cases hkd : k = d_Δ
    · subst hkd
      have ht2_lt : Valued.v (t ^ 2) < Valued.v Δ := by
        have hne : Valued.v (t ^ 2) ≠ Valued.v Δ := by
          intro heq; rw [hΔ_v] at heq
          have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using heq.symm)
          obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
          rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at heq
          have hlog := congrArg Multiplicative.toAdd heq
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          obtain ⟨s, hs⟩ := hd_odd; omega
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
        obtain ⟨s, hs⟩ := hd_odd; omega
      by_cases ht0 : t = 0
      · simp [ht0, WithZero.exp_pos.le]
      · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht0)
        rw [map_pow, ← hr, hΔ_v, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe] at ht2_lt
        have hlog := Multiplicative.toAdd_lt.mpr ht2_lt
        simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        rw [← hr, WithZero.exp, WithZero.coe_le_coe]
        exact Multiplicative.toAdd_le.mp (by simp; omega)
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
      rw [← hr, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
  let M := (ℓ + 1) / 2
  have hP_iff (a b : New.LocField v) (_ha : Valued.v a ≤ 1) (_hb : Valued.v b ≤ 1) :
      ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ (ι a + ι b * (π : New.LocField w)) ↔
        Valued.v a ≤ WithZero.exp (-(((M + 1) / 2 : ℕ) : ℤ)) ∧
        Valued.v b ≤ WithZero.exp (-((M / 2 : ℕ) : ℤ)) := by
    rw [elliptic_twisted_E1_valid_ab w hwσ hram d_Δ hd_odd hπ₀_v hπσ hϖ ⟨ℓ, hℓ_lt⟩ a b]
    have hdiff_iff : Valued.v (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) ≤ WithZero.exp (-(M : ℤ)) ↔
        Valued.v (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) ≤ WithZero.exp (-(M : ℤ)) := by
      constructor <;> intro h
      · rw [show a ^ 2 + (ϖ : New.LocField v) * b ^ 2 = t - (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) by ring,
          sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le ht_bound (by rw [Valuation.map_neg]; exact h))
      · rw [sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le ht_bound (by rw [Valuation.map_neg]; exact h))
    rw [hdiff_iff, elliptic_twisted_E1_anti_v v hϖv a b, max_le_iff]
    constructor <;> rintro ⟨ha2, hb2⟩
    · refine ⟨?_, ?_⟩
      · by_cases ha0 : a = 0
        · simp [ha0, WithZero.exp_pos.le]
        · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0)
          rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at ha2
          have hlog := Multiplicative.toAdd_le.mpr ha2
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hr, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      · by_cases hb0 : b = 0
        · simp [hb0, WithZero.exp_pos.le]
        · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
          rw [← hr, ← WithZero.coe_pow] at hb2
          simp only [WithZero.exp] at hb2
          rw [← WithZero.coe_mul, WithZero.coe_le_coe] at hb2
          have hlog := Multiplicative.toAdd_le.mpr hb2
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hr, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
    · refine ⟨?_, ?_⟩
      · calc Valued.v a ^ 2 ≤ (WithZero.exp (-(((M + 1) / 2 : ℕ) : ℤ))) ^ 2 := pow_le_pow_left' ha2 2
          _ ≤ WithZero.exp (-(M : ℤ)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
              exact Multiplicative.toAdd_le.mp (by simp; omega)
      · calc Valued.v b ^ 2 * WithZero.exp (-1)
            ≤ (WithZero.exp (-((M / 2 : ℕ) : ℤ))) ^ 2 * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left' hb2 2) WithZero.exp_pos.le
          _ ≤ WithZero.exp (-(M : ℤ)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe]
              exact Multiplicative.toAdd_le.mp (by simp; omega)
  rw [wBallQuot_box_card hd hd8 hσ w hwσ hram hπv hπσ
    (show (M + 1) / 2 ≤ (ℓ + 1) / 2 by omega) (show M / 2 ≤ ℓ / 2 by omega)
    (ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩)
    (fun z₁ z₂ hz₁ hz₂ hd_z ↦ elliptic_twisted_E1_valid_cong w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z₁ z₂ hz₁ hz₂ hd_z)
    hP_iff, Nat.cast_pow, show ℓ - ((M + 1) / 2 + M / 2) = ℓ / 2 by omega]

lemma elliptic_twisted_E1_card_gt_even {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) (hd_odd : Odd d_Δ) {t : New.LocField (w.below F)}
    {π₀ : New.LocField w} (hπ₀_v : Valued.v π₀ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (ℓ : ℕ) (hℓ_lt : ℓ < d_Δ + 1) (hk_l : k < ℓ)
    (m_t : ℕ) (hm_t_2 : 2 * m_t = k) (ht_v : Valued.v t = WithZero.exp (-(m_t : ℤ)))
    (t₀_u : (New.LocField (w.below F))ˣ)
    (ht₀_v : Valued.v (t₀_u : New.LocField (w.below F)) = 1)
    (ht₀_sq : IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨t₀_u.1, ht₀_v.le⟩))
    (s : ℕ) (hm_t_eq : m_t = 2 * s)
    (ht_eq : t = (ϖ : New.LocField (w.below F)) ^ (2 * (s : ℤ)) * t₀_u.1) :
    (Nat.card {z : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z.out.1} : ℂ) =
      2 * ((w.below F).q : ℂ) ^ (ℓ / 2) := by
  let v := w.below F
  let M := (ℓ + 1) / 2
  let N := ℓ / 2
  have hM_gt : m_t + 1 ≤ M := by omega
  have hN_ge : m_t ≤ N := by omega
  have hs_M : s ≤ M := by omega
  have hs_N : s ≤ N := by omega
  let B₀_v := locIntBallSubgroup v 0
  let BM_v := (locIntBallSubgroup v (M : ℤ)).addSubgroupOf B₀_v
  let BN_v := (locIntBallSubgroup v (N : ℤ)).addSubgroupOf B₀_v
  rw [wBallQuot_card_pair hd hd8 hσ w hwσ hram hπv hπσ ℓ (ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩)
    (fun a b ↦ Valued.v (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) ≤ WithZero.exp (-(M : ℤ)))
    (fun z₁ z₂ hz₁ hz₂ hd_z ↦ elliptic_twisted_E1_valid_cong w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z₁ z₂ hz₁ hz₂ hd_z)
    (fun a b _ _ ↦ elliptic_twisted_E1_valid_ab w hwσ hram d_Δ hd_odd hπ₀_v hπσ hϖ ⟨ℓ, hℓ_lt⟩ a b)]
  have hreduce (a b : New.LocField v) (_ha : Valued.v a ≤ 1) (_hb : Valued.v b ≤ 1) :
      Valued.v (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) ≤ WithZero.exp (-(M : ℤ)) ↔
        Valued.v b ≤ WithZero.exp (-(s : ℤ)) ∧ Valued.v a ≤ WithZero.exp (-(s : ℤ)) ∧
        Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * a) ^ 2 -
          (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2)) ≤
            WithZero.exp (-((M - 2 * s : ℕ) : ℤ)) := by
    have hp_sq (x : New.LocField v) : ((ϖ : New.LocField v) ^ (-(s : ℤ)) * x) ^ 2 =
        (ϖ : New.LocField v) ^ (-(2 * (s : ℤ))) * x ^ 2 := by
      rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
    have h2s : (ϖ : New.LocField v) ^ (2 * (s : ℤ)) * (ϖ : New.LocField v) ^ (-(2 * (s : ℤ))) = 1 := by
      rw [← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero]
    have hfac : t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) =
        (ϖ : New.LocField v) ^ (2 * (s : ℤ)) *
          (-((((ϖ : New.LocField v) ^ (-(s : ℤ)) * a) ^ 2 -
            (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2)))) := by
      rw [ht_eq, hp_sq a, hp_sq b]
      calc (ϖ : New.LocField v) ^ (2 * (s : ℤ)) * t₀_u.1 - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)
          = (ϖ : New.LocField v) ^ (2 * (s : ℤ)) * t₀_u.1 -
              (((ϖ : New.LocField v) ^ (2 * (s : ℤ)) * (ϖ : New.LocField v) ^ (-(2 * (s : ℤ)))) * a ^ 2 +
              (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (2 * (s : ℤ)) *
                (ϖ : New.LocField v) ^ (-(2 * (s : ℤ)))) * b ^ 2) := by
                rw [h2s, one_mul, mul_one]
        _ = _ := by ring
    constructor
    · intro hdiff
      have hsum_v : Valued.v (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) = WithZero.exp (-((2 * s : ℕ) : ℤ)) := by
        have hlt : Valued.v (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) < Valued.v t := by
          rw [ht_v]; exact hdiff.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        rw [show a ^ 2 + (ϖ : New.LocField v) * b ^ 2 = t - (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) by ring,
          sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
          Valuation.map_neg, max_eq_left hlt.le, ht_v]
        congr 1; omega
      rw [elliptic_twisted_E1_anti_v v hϖv a b] at hsum_v
      have hb2_lt : Valued.v b ^ 2 * WithZero.exp (-1) < WithZero.exp (-((2 * s : ℕ) : ℤ)) := by
        have hle_b : Valued.v b ^ 2 * WithZero.exp (-1) ≤ WithZero.exp (-((2 * s : ℕ) : ℤ)) :=
          hsum_v ▸ le_max_right _ _
        by_cases hb0 : b = 0
        · simp [hb0, WithZero.exp_pos]
        · obtain ⟨rb, hrb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
          rw [← hrb, ← WithZero.coe_pow] at hle_b
          simp only [WithZero.exp] at hle_b
          rw [← WithZero.coe_mul, WithZero.coe_le_coe] at hle_b
          have hlog := Multiplicative.toAdd_le.mpr hle_b
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hrb, ← WithZero.coe_pow]
          simp only [WithZero.exp]
          rw [← WithZero.coe_mul, WithZero.coe_lt_coe]
          exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
      have hb_le : Valued.v b ≤ WithZero.exp (-(s : ℤ)) := by
        by_cases hb0 : b = 0
        · simp [hb0, WithZero.exp_pos.le]
        · obtain ⟨rb, hrb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
          rw [← hrb, ← WithZero.coe_pow] at hb2_lt
          simp only [WithZero.exp] at hb2_lt
          rw [← WithZero.coe_mul, WithZero.coe_lt_coe] at hb2_lt
          have hlog := Multiplicative.toAdd_lt.mpr hb2_lt
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hrb, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      have ha_le : Valued.v a ≤ WithZero.exp (-(s : ℤ)) := by
        have ha2 : Valued.v a ^ 2 ≤ WithZero.exp (-((2 * s : ℕ) : ℤ)) := hsum_v ▸ le_max_left _ _
        by_cases ha0 : a = 0
        · simp [ha0, WithZero.exp_pos.le]
        · obtain ⟨ra, hra⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0)
          rw [← hra, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at ha2
          have hlog := Multiplicative.toAdd_le.mpr ha2
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hra, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      refine ⟨hb_le, ha_le, ?_⟩
      rw [hfac, mul_neg, Valuation.map_neg, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
        show (2 * (s : ℤ)) • (-1 : ℤ) = -(2 * (s : ℤ)) by simp] at hdiff
      have hmul := mul_le_mul_of_nonneg_left hdiff (WithZero.exp_pos (a := 2 * (s : ℤ))).le
      rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
        ← WithZero.exp_add, show (2 * (s : ℤ) + -(M : ℤ)) = -((M - 2 * s : ℕ) : ℤ) by omega] at hmul
    · rintro ⟨_, _, hsub⟩
      rw [hfac, mul_neg, Valuation.map_neg, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
        show (2 * (s : ℤ)) • (-1 : ℤ) = -(2 * (s : ℤ)) by simp]
      calc WithZero.exp (-(2 * (s : ℤ))) *
            Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * a) ^ 2 -
              (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2))
          ≤ WithZero.exp (-(2 * (s : ℤ))) * WithZero.exp (-((M - 2 * s : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left hsub WithZero.exp_pos.le
        _ = WithZero.exp (-(M : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  let Qb := {b : B₀_v ⧸ BN_v // Valued.v b.out.1 ≤ WithZero.exp (-(s : ℤ))}
  let F_a (b : Qb) := {a : B₀_v ⧸ BM_v // Valued.v a.out.1 ≤ WithZero.exp (-(s : ℤ)) ∧
      Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * a.out.1) ^ 2 -
        (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-(s : ℤ)) * b.1.out.1) ^ 2)) ≤
          WithZero.exp (-((M - 2 * s : ℕ) : ℤ))}
  let e_sig : {p : (B₀_v ⧸ BM_v) × (B₀_v ⧸ BN_v) //
      Valued.v (t - (p.1.out.1 ^ 2 + (ϖ : New.LocField v) * p.2.out.1 ^ 2)) ≤ WithZero.exp (-(M : ℤ))} ≃
      Σ b : Qb, F_a b :=
    { toFun := fun p ↦
        have h := (hreduce p.1.1.out.1 p.1.2.out.1
          ((mem_locIntBallSubgroup_zero v).mp p.1.1.out.2)
          ((mem_locIntBallSubgroup_zero v).mp p.1.2.out.2)).mp p.2
        ⟨⟨p.1.2, h.1⟩, ⟨p.1.1, h.2.1, h.2.2⟩⟩
      invFun := fun q ↦
        ⟨(q.2.1, q.1.1), (hreduce q.2.1.out.1 q.1.1.out.1
          ((mem_locIntBallSubgroup_zero v).mp q.2.1.out.2)
          ((mem_locIntBallSubgroup_zero v).mp q.1.1.out.2)).mpr ⟨q.1.2, q.2.2.1, q.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Finite (B₀_v ⧸ BM_v) := finite_locIntBall_quot v M
  have _ : Finite (B₀_v ⧸ BN_v) := finite_locIntBall_quot v N
  have _ : Finite Qb := inferInstance
  have _ (b : Qb) : Finite (F_a b) := inferInstance
  let _ : Fintype Qb := Fintype.ofFinite _
  let _ (b : Qb) : Fintype (F_a b) := Fintype.ofFinite _
  have hfiber (b : Qb) : Nat.card (F_a b) = 2 * v.q ^ ((M - s) - (M - 2 * s)) := by
    let b₀ := (ϖ : New.LocField v) ^ (-(s : ℤ)) * b.1.out.1
    have hb₀_v : Valued.v b₀ ≤ 1 := by
      dsimp only [b₀]
      rw [map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (-(s : ℤ)) • (-1 : ℤ) = (s : ℤ) by simp]
      calc WithZero.exp (s : ℤ) * Valued.v b.1.out.1 ≤ WithZero.exp (s : ℤ) * WithZero.exp (-(s : ℤ)) :=
            mul_le_mul_of_nonneg_left b.2 WithZero.exp_pos.le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hrem_lt : Valued.v ((ϖ : New.LocField v) * b₀ ^ 2) < 1 := by
      rw [map_mul, hϖv, map_pow]
      exact mul_lt_one_of_lt_of_le (WithZero.exp_lt_exp.mpr (by omega))
        (pow_le_one₀ zero_le hb₀_v)
    let c_b := t₀_u.1 - (ϖ : New.LocField v) * b₀ ^ 2
    have hc_b1 : Valued.v c_b = 1 := by
      rw [show c_b = t₀_u.1 - (ϖ : New.LocField v) * b₀ ^ 2 by rfl, sub_eq_add_neg,
        Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg, ht₀_v]; exact hrem_lt.ne'),
        ht₀_v, Valuation.map_neg]
      exact max_eq_left hrem_lt.le
    have hc_b_sq : IsSquare (IsLocalRing.residue (New.LocInt v) ⟨c_b, hc_b1.le⟩) := by
      have hres_eq : IsLocalRing.residue (New.LocInt v) ⟨c_b, hc_b1.le⟩ =
          IsLocalRing.residue (New.LocInt v) ⟨t₀_u.1, ht₀_v.le⟩ := by
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        refine (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr ?_
        change Valued.v (c_b - t₀_u.1) < 1
        rw [show c_b - t₀_u.1 = -((ϖ : New.LocField v) * b₀ ^ 2) by ring, Valuation.map_neg]
        exact hrem_lt
      rw [hres_eq]; exact ht₀_sq
    exact card_ball_quot_mul_sq_lift hd hd8 hσ w hwσ hram ϖ hϖv
      hs_M (by omega) (by omega) hc_b1 hc_b_sq
  have hQb : Fintype.card Qb = v.q ^ (N - s) := by
    rw [Fintype.card_eq_nat_card]; exact card_ball_quot_filter v hs_N
  rw [Nat.card_congr e_sig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_eq_nat_card, hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hQb]
  push_cast
  rw [show (M - s) - (M - 2 * s) = s by omega, ← mul_left_comm, ← pow_add,
    show (N - s) + s = ℓ / 2 by omega]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
