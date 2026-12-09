module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP58Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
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

lemma elliptic_twisted_E1_card_gt_odd {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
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
    (s : ℕ) (hm_t_eq : m_t = 2 * s + 1)
    (ht_eq : t = (ϖ : New.LocField (w.below F)) ^ ((2 * s + 1 : ℕ) : ℤ) * t₀_u.1) :
    (Nat.card {z : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z.out.1} : ℂ) =
      2 * ((w.below F).q : ℂ) ^ (ℓ / 2) := by
  let v := w.below F
  let M := (ℓ + 1) / 2
  let N := ℓ / 2
  have hs_M : s + 1 ≤ M := by omega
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
        Valued.v a ≤ WithZero.exp (-((s + 1 : ℕ) : ℤ)) ∧ Valued.v b ≤ WithZero.exp (-(s : ℤ)) ∧
        Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2 -
          (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-((s + 1 : ℕ) : ℤ)) * a) ^ 2)) ≤
            WithZero.exp (-((M - (2 * s + 1) : ℕ) : ℤ)) := by
    have hp_a : ((ϖ : New.LocField v) ^ (-((s + 1 : ℕ) : ℤ)) * a) ^ 2 =
        (ϖ : New.LocField v) ^ (-((2 * s + 2 : ℕ) : ℤ)) * a ^ 2 := by
      rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
    have hp_b : ((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2 =
        (ϖ : New.LocField v) ^ (-((2 * s : ℕ) : ℤ)) * b ^ 2 := by
      rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
    have h_canc_a : (ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) * (ϖ : New.LocField v) *
        (ϖ : New.LocField v) ^ (-((2 * s + 2 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_add_one₀ ϖ.ne_zero, ← zpow_add₀ ϖ.ne_zero,
        show ((2 * s + 1 : ℕ) : ℤ) + 1 + -((2 * s + 2 : ℕ) : ℤ) = 0 by push_cast; omega, zpow_zero]
    have h_canc_b : (ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) *
        (ϖ : New.LocField v) ^ (-((2 * s : ℕ) : ℤ)) = ϖ := by
      rw [← zpow_add₀ ϖ.ne_zero, show ((2 * s + 1 : ℕ) : ℤ) + -((2 * s : ℕ) : ℤ) = 1 by push_cast; omega,
        zpow_one]
    have hfac : t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) =
        (ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) *
          (-((((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2 -
            (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-((s + 1 : ℕ) : ℤ)) * a) ^ 2)))) := by
      rw [ht_eq, hp_a, hp_b]
      calc (ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) * t₀_u.1 - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)
          = (ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) * t₀_u.1 -
              (((ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) * (ϖ : New.LocField v) *
                (ϖ : New.LocField v) ^ (-((2 * s + 2 : ℕ) : ℤ))) * a ^ 2 +
              ((ϖ : New.LocField v) ^ ((2 * s + 1 : ℕ) : ℤ) *
                (ϖ : New.LocField v) ^ (-((2 * s : ℕ) : ℤ))) * b ^ 2) := by
                rw [h_canc_a, one_mul, h_canc_b]
        _ = _ := by ring
    constructor
    · intro hdiff
      have hsum_v : Valued.v (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) =
          WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) := by
        have hlt : Valued.v (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) < Valued.v t := by
          rw [ht_v]; exact hdiff.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        rw [show a ^ 2 + (ϖ : New.LocField v) * b ^ 2 = t - (t - (a ^ 2 + (ϖ : New.LocField v) * b ^ 2)) by ring,
          sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
          Valuation.map_neg, max_eq_left hlt.le, ht_v]
        congr 1; omega
      rw [elliptic_twisted_E1_anti_v v hϖv a b] at hsum_v
      have ha2_lt : Valued.v a ^ 2 < WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) := by
        have hle_a : Valued.v a ^ 2 ≤ WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) := hsum_v ▸ le_max_left _ _
        by_cases ha0 : a = 0
        · simp [ha0, WithZero.exp_pos]
        · obtain ⟨ra, hra⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0)
          rw [← hra, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at hle_a
          have hlog := Multiplicative.toAdd_le.mpr hle_a
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hra, ← WithZero.coe_pow, WithZero.exp, WithZero.coe_lt_coe]
          exact Multiplicative.toAdd_lt.mp (by simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega)
      have ha_le : Valued.v a ≤ WithZero.exp (-((s + 1 : ℕ) : ℤ)) := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · obtain ⟨ra, hra⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0)
          rw [← hra, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe] at ha2_lt
          have hlog := Multiplicative.toAdd_lt.mpr ha2_lt
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hra, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      have hb_le : Valued.v b ≤ WithZero.exp (-(s : ℤ)) := by
        have hb2 : Valued.v b ^ 2 * WithZero.exp (-1) ≤ WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) :=
          hsum_v ▸ le_max_right _ _
        by_cases hb0 : b = 0
        · simp [hb0, WithZero.exp_pos.le]
        · obtain ⟨rb, hrb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
          rw [← hrb, ← WithZero.coe_pow] at hb2
          simp only [WithZero.exp] at hb2
          rw [← WithZero.coe_mul, WithZero.coe_le_coe] at hb2
          have hlog := Multiplicative.toAdd_le.mpr hb2
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hrb, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      refine ⟨ha_le, hb_le, ?_⟩
      rw [hfac, mul_neg, Valuation.map_neg, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
        show ((2 * s + 1 : ℕ) : ℤ) • (-1 : ℤ) = -((2 * s + 1 : ℕ) : ℤ) by simp] at hdiff
      have hmul := mul_le_mul_of_nonneg_left hdiff (WithZero.exp_pos (a := ((2 * s + 1 : ℕ) : ℤ))).le
      rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
        ← WithZero.exp_add, show (((2 * s + 1 : ℕ) : ℤ) + -(M : ℤ)) =
          -((M - (2 * s + 1) : ℕ) : ℤ) by omega] at hmul
    · rintro ⟨_, _, hsub⟩
      rw [hfac, mul_neg, Valuation.map_neg, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
        show ((2 * s + 1 : ℕ) : ℤ) • (-1 : ℤ) = -((2 * s + 1 : ℕ) : ℤ) by simp]
      calc WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) *
            Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * b) ^ 2 -
              (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-((s + 1 : ℕ) : ℤ)) * a) ^ 2))
          ≤ WithZero.exp (-((2 * s + 1 : ℕ) : ℤ)) * WithZero.exp (-((M - (2 * s + 1) : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left hsub WithZero.exp_pos.le
        _ = WithZero.exp (-(M : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  let Qa := {a : B₀_v ⧸ BM_v // Valued.v a.out.1 ≤ WithZero.exp (-((s + 1 : ℕ) : ℤ))}
  let F_b (a : Qa) := {b : B₀_v ⧸ BN_v // Valued.v b.out.1 ≤ WithZero.exp (-(s : ℤ)) ∧
      Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * b.out.1) ^ 2 -
        (t₀_u.1 - (ϖ : New.LocField v) * ((ϖ : New.LocField v) ^ (-((s + 1 : ℕ) : ℤ)) * a.1.out.1) ^ 2)) ≤
          WithZero.exp (-((M - (2 * s + 1) : ℕ) : ℤ))}
  let e_sig : {p : (B₀_v ⧸ BM_v) × (B₀_v ⧸ BN_v) //
      Valued.v (t - (p.1.out.1 ^ 2 + (ϖ : New.LocField v) * p.2.out.1 ^ 2)) ≤ WithZero.exp (-(M : ℤ))} ≃
      Σ a : Qa, F_b a :=
    { toFun := fun p ↦
        have h := (hreduce p.1.1.out.1 p.1.2.out.1
          ((mem_locIntBallSubgroup_zero v).mp p.1.1.out.2)
          ((mem_locIntBallSubgroup_zero v).mp p.1.2.out.2)).mp p.2
        ⟨⟨p.1.1, h.1⟩, ⟨p.1.2, h.2.1, h.2.2⟩⟩
      invFun := fun q ↦
        ⟨(q.1.1, q.2.1), (hreduce q.1.1.out.1 q.2.1.out.1
          ((mem_locIntBallSubgroup_zero v).mp q.1.1.out.2)
          ((mem_locIntBallSubgroup_zero v).mp q.2.1.out.2)).mpr ⟨q.1.2, q.2.2.1, q.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Finite (B₀_v ⧸ BM_v) := finite_locIntBall_quot v M
  have _ : Finite (B₀_v ⧸ BN_v) := finite_locIntBall_quot v N
  have _ : Finite Qa := inferInstance
  have _ (a : Qa) : Finite (F_b a) := inferInstance
  let _ : Fintype Qa := Fintype.ofFinite _
  let _ (a : Qa) : Fintype (F_b a) := Fintype.ofFinite _
  have hfiber (a : Qa) : Nat.card (F_b a) = 2 * v.q ^ ((N - s) - (M - (2 * s + 1))) := by
    let a₀ := (ϖ : New.LocField v) ^ (-((s + 1 : ℕ) : ℤ)) * a.1.out.1
    have ha₀_v : Valued.v a₀ ≤ 1 := by
      dsimp only [a₀]
      rw [map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
        show (-((s + 1 : ℕ) : ℤ)) • (-1 : ℤ) = ((s + 1 : ℕ) : ℤ) by simp]
      calc WithZero.exp ((s + 1 : ℕ) : ℤ) * Valued.v a.1.out.1
          ≤ WithZero.exp ((s + 1 : ℕ) : ℤ) * WithZero.exp (-((s + 1 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left a.2 WithZero.exp_pos.le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hrem_lt : Valued.v ((ϖ : New.LocField v) * a₀ ^ 2) < 1 := by
      rw [map_mul, hϖv, map_pow]
      exact mul_lt_one_of_lt_of_le (WithZero.exp_lt_exp.mpr (by omega))
        (pow_le_one₀ zero_le ha₀_v)
    let c_a := t₀_u.1 - (ϖ : New.LocField v) * a₀ ^ 2
    have hc_a1 : Valued.v c_a = 1 := by
      rw [show c_a = t₀_u.1 - (ϖ : New.LocField v) * a₀ ^ 2 by rfl, sub_eq_add_neg,
        Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg, ht₀_v]; exact hrem_lt.ne'),
        ht₀_v, Valuation.map_neg]
      exact max_eq_left hrem_lt.le
    have hc_a_sq : IsSquare (IsLocalRing.residue (New.LocInt v) ⟨c_a, hc_a1.le⟩) := by
      have hres_eq : IsLocalRing.residue (New.LocInt v) ⟨c_a, hc_a1.le⟩ =
          IsLocalRing.residue (New.LocInt v) ⟨t₀_u.1, ht₀_v.le⟩ := by
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
        refine (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr ?_
        change Valued.v (c_a - t₀_u.1) < 1
        rw [show c_a - t₀_u.1 = -((ϖ : New.LocField v) * a₀ ^ 2) by ring, Valuation.map_neg]
        exact hrem_lt
      rw [hres_eq]; exact ht₀_sq
    exact card_ball_quot_mul_sq_lift hd hd8 hσ w hwσ hram ϖ hϖv
      hs_N (by omega) (by omega) hc_a1 hc_a_sq
  rw [Nat.card_congr e_sig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_eq_nat_card, hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card]
  rw [show Nat.card Qa = v.q ^ (M - (s + 1)) from card_ball_quot_filter v hs_M]
  push_cast
  rw [← mul_left_comm, ← pow_add, show (M - (s + 1)) + ((N - s) - (M - (2 * s + 1))) = ℓ / 2 by omega]

lemma elliptic_twisted_E1_card_gt_neg {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (d_Δ : ℕ) (hd_odd : Odd d_Δ) {t : New.LocField (w.below F)} (ht_ne : t ≠ 0)
    (m_t : ℕ) (ht_v : Valued.v t = WithZero.exp (-(m_t : ℤ)))
    {π₀ : New.LocField w} (hπ₀_v : Valued.v π₀ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (ℓ : ℕ) (hℓ_lt : ℓ < d_Δ + 1) (hM_gt : m_t + 1 ≤ (ℓ + 1) / 2)
    (hχ_neg1 : localQuadCharVal F d w hwσ t = -1) :
    (Nat.card {z : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z.out.1} : ℂ) = 0 := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let tu : (New.LocField v)ˣ := Units.mk0 t ht_ne
  let M := (ℓ + 1) / 2
  norm_cast
  have : IsEmpty {z : (locIntBallSubgroup w 0) ⧸
      (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
      ellipticTwistedE1Valid w hwσ d_Δ t π₀ ⟨ℓ, hℓ_lt⟩ z.out.1} := ⟨fun z ↦ by
    obtain ⟨⟨a, b⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ z.1.out.1
    have hv_a : Valued.v (a ^ 2 + (ϖ : New.LocField v) * b ^ 2 - t) ≤ WithZero.exp (-(M : ℤ)) := by
      rw [Valuation.map_sub_swap]
      exact (elliptic_twisted_E1_valid_ab w hwσ hram d_Δ hd_odd hπ₀_v hπσ hϖ ⟨ℓ, hℓ_lt⟩ a b).mp
        (by rw [← hdec]; exact z.2)
    have hnorm_ne0 : a ^ 2 + (ϖ : New.LocField v) * b ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg, ht_v, WithZero.exp_le_exp] at hv_a
      omega
    let nu := Units.mk0 (a ^ 2 + (ϖ : New.LocField v) * b ^ 2) hnorm_ne0
    have hχ_nu : localQuadChar F d w hwσ nu = 1 := by
      have hι_nu : Units.map ι.toMonoidHom nu =
          Units.mk0 z.1.out.1 (fun h0 ↦ hnorm_ne0 (ι.injective (by
            rw [← elliptic_twisted_E1_norm_basis w hwσ hπσ hϖ a b, ← hdec, h0, zero_mul, map_zero]))) *
          Units.map σ.toMonoidHom (Units.mk0 z.1.out.1 (fun h0 ↦ hnorm_ne0 (ι.injective (by
            rw [← elliptic_twisted_E1_norm_basis w hwσ hπσ hϖ a b, ← hdec, h0, zero_mul, map_zero])))) :=
        Units.ext (by
          change ι (nu : New.LocField v) = z.1.out.1 * σ z.1.out.1
          rw [hdec, elliptic_twisted_E1_norm_basis w hwσ hπσ hϖ]; rfl)
      simp only [localQuadChar]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨_, hι_nu⟩ h
    have hq_lt : Valued.v ((nu * tu⁻¹ : (New.LocField v)ˣ) - 1 : New.LocField v) < 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val,
        show (nu : New.LocField v) * (tu : New.LocField v)⁻¹ - 1 =
          (a ^ 2 + (ϖ : New.LocField v) * b ^ 2 - t) / t from by dsimp [nu, tu]; field_simp [ht_ne],
        map_div₀, ht_v]
      exact (div_le_div_of_nonneg_right hv_a (WithZero.exp_pos (a := -(m_t : ℤ))).le).trans_lt (by
        rw [← WithZero.exp_sub, WithZero.exp_lt_one_iff]; omega)
    have hχ_eq : localQuadChar F d w hwσ nu = localQuadChar F d w hwσ tu := by
      have := localQuadChar_mul hd hd8 hσ w hwσ hram (nu * tu⁻¹) tu
      rw [localQuadChar_one_add_lt hd hd8 hσ w hwσ hram hq_lt, one_mul,
        show nu * tu⁻¹ * tu = nu by group] at this
      exact this
    have htu1 : (localQuadChar F d w hwσ tu : ℂ) = 1 := by exact_mod_cast hχ_eq ▸ hχ_nu
    have htu_neg1 : (localQuadChar F d w hwσ tu : ℂ) = -1 := by
      simpa [localQuadCharVal, ht_ne, tu] using hχ_neg1
    norm_num [htu1] at htu_neg1⟩
  simp

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
