module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP48
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP50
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

lemma elliptic_K_and_I_Δ_sq_iff {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (d_Δ : ℕ) {Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (N : ℕ) (z : New.LocField (w.below F)) :
    Valued.v (Δ - z ^ 2) ≤ WithZero.exp (-(N : ℤ)) ↔
      N ≤ d_Δ ∧ Valued.v z ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) := by
  let v := w.below F
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  constructor
  · intro hdiff
    have hΔ_le : Valued.v Δ ≤ WithZero.exp (-(N : ℤ)) :=
      (val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns z).trans (by rwa [Valuation.map_sub_swap] at hdiff)
    rw [hΔ_v, WithZero.exp_le_exp] at hΔ_le
    have hN : N ≤ d_Δ := by omega
    have hz2 : Valued.v (z ^ 2) ≤ WithZero.exp (-(N : ℤ)) := by
      rw [show z ^ 2 = Δ - (Δ - z ^ 2) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le
        (by rw [hΔ_v]; exact WithZero.exp_le_exp.mpr hΔ_le) (by rw [Valuation.map_neg]; exact hdiff))
    refine ⟨hN, ?_⟩
    by_contra! hgt
    have hlt2 : WithZero.exp (-(N : ℤ)) < Valued.v (z ^ 2) := by
      by_cases hz0 : z = 0
      · simp [hz0] at hgt
      · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hz0)
        rw [← hr, WithZero.exp, WithZero.coe_lt_coe] at hgt
        have hlog := Multiplicative.toAdd_lt.mpr hgt
        simp only [toAdd_ofAdd] at hlog
        rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
        have hgt2 : -(((N + 1) / 2 : ℕ) : ℤ) < Multiplicative.toAdd r := hlog
        have h2 : -(N : ℤ) < 2 * Multiplicative.toAdd r := by omega
        refine Multiplicative.toAdd_lt.mp ?_
        simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul]
        exact h2
    exact not_lt_of_ge hz2 hlt2
  · rintro ⟨hN, hz_le⟩
    have hz2 : Valued.v (z ^ 2) ≤ WithZero.exp (-(N : ℤ)) := by
      rw [map_pow]
      calc Valued.v z ^ 2 ≤ (WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ))) ^ 2 :=
            pow_le_pow_left' hz_le 2
        _ ≤ WithZero.exp (-(N : ℤ)) := by
            simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
            exact Multiplicative.toAdd_le.mp (by simp; omega)
    rw [sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [hΔ_v]; exact WithZero.exp_le_exp.mpr (by omega)) (by rw [Valuation.map_neg]; exact hz2))

omit [Algebra F New.Ω] in
lemma elliptic_K_and_I_lt_exp_iff (v : New.FinPlace F) (M : ℤ) (z : New.LocField v) :
    Valued.v z < WithZero.exp M ↔ Valued.v z ≤ WithZero.exp (M - 1) := by
  constructor
  · intro hlt
    by_cases hz0 : z = 0
    · simp [hz0]
    · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hz0)
      rw [← hr, WithZero.exp, WithZero.coe_lt_coe] at hlt
      have hlog := Multiplicative.toAdd_lt.mpr hlt
      simp only [toAdd_ofAdd] at hlog
      rw [← hr, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
  · intro hle
    exact hle.trans_lt (WithZero.exp_lt_exp.mpr (by omega))

lemma elliptic_K_and_I_none_val {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hkd : k ≠ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))})
    (hrep_int : ∀ i j : Fin 2,
      Valued.v (((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1).1 i j) ≤ 1)
    (hrep_det : Valued.v (((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1).det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ))) :
    let v := w.below F
    let ϖ := New.uniformizer v
    let rep_a := glUpperBot v (ϖ ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1
    let m_t : ℕ := k / 2
    let val := (v.q : ℂ) ^ m_t * localQuadCharVal F d w hwσ t
    iwahoriPsi F d w hwσ k (rep_a⁻¹ * δ₀ * rep_a) =
      if m_t + 1 ≤ a.1.1.val ∧ a.1.1.val ≤ d_Δ - m_t ∧
          Valued.v a.1.2.out.1 ≤ WithZero.exp (-(((a.1.1.val + m_t + 1) / 2 : ℕ) : ℤ))
      then val else 0 := by
  intro v ϖ rep_a m_t val
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hconj := elliptic_F_conj_δ₀ v δ₀ hδ₀ (a.1.1.val : ℤ) a.1.2.out.1
  have h0110 : (rep_a⁻¹ * δ₀ * rep_a).1 0 1 * (rep_a⁻¹ * δ₀ * rep_a).1 1 0 =
      Δ - a.1.2.out.1 ^ 2 := by
    rw [hconj]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [mul_assoc, mul_comm (Δ - _), ← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp
  have h := elliptic_iwahoriPsi_eq hd hd8 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v hk_le hdet_v
    (rep_a⁻¹ * δ₀ * rep_a) hrep_int hrep_det
    (by rw [hconj]; rfl) (by rw [hconj]; rfl) h0110
  rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc hkd]
  have hiff : (Valued.v ((rep_a⁻¹ * δ₀ * rep_a).1 0 1) ≤ WithZero.exp (-(m_t : ℤ)) ∧
        Valued.v ((rep_a⁻¹ * δ₀ * rep_a).1 1 0) < WithZero.exp (-(m_t : ℤ))) ↔
      (m_t + 1 ≤ a.1.1.val ∧ a.1.1.val ≤ d_Δ - m_t ∧
        Valued.v a.1.2.out.1 ≤ WithZero.exp (-(((a.1.1.val + m_t + 1) / 2 : ℕ) : ℤ))) := by
    rw [hconj]
    change (Valued.v ((ϖ : New.LocField v) ^ (-(a.1.1.val : ℤ)) * (Δ - a.1.2.out.1 ^ 2)) ≤
          WithZero.exp (-(m_t : ℤ)) ∧
        Valued.v ((ϖ : New.LocField v) ^ (a.1.1.val : ℤ)) < WithZero.exp (-(m_t : ℤ))) ↔ _
    have h10_iff : Valued.v ((ϖ : New.LocField v) ^ (a.1.1.val : ℤ)) < WithZero.exp (-(m_t : ℤ)) ↔
        m_t + 1 ≤ a.1.1.val := by
      rw [map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
        show (a.1.1.val : ℤ) • (-1 : ℤ) = -(a.1.1.val : ℤ) by simp, WithZero.exp_lt_exp]
      omega
    have h01_eq : Valued.v ((ϖ : New.LocField v) ^ (-(a.1.1.val : ℤ)) * (Δ - a.1.2.out.1 ^ 2)) =
        WithZero.exp (a.1.1.val : ℤ) * Valued.v (Δ - a.1.2.out.1 ^ 2) := by
      rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
        show (-(a.1.1.val : ℤ)) • (-1 : ℤ) = (a.1.1.val : ℤ) by simp]
    rw [h10_iff, h01_eq]
    constructor
    · rintro ⟨h01, hm_gt⟩
      have hdiff : Valued.v (Δ - a.1.2.out.1 ^ 2) ≤
          WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) := by
        have := mul_le_mul_of_nonneg_left h01 (WithZero.exp_pos (a := -(a.1.1.val : ℤ))).le
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at this
        rwa [show (-(a.1.1.val : ℤ) + -(m_t : ℤ)) = -((a.1.1.val + m_t : ℕ) : ℤ) by omega] at this
      have hΔ_le : Valued.v Δ ≤ WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) :=
        (val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns _).trans
          (by rwa [Valuation.map_sub_swap] at hdiff)
      rw [hΔ_v, WithZero.exp_le_exp] at hΔ_le
      have hm_ub : a.1.1.val ≤ d_Δ - m_t := by omega
      have hx2 : Valued.v (a.1.2.out.1 ^ 2) ≤ WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) := by
        rw [show a.1.2.out.1 ^ 2 = Δ - (Δ - a.1.2.out.1 ^ 2) by ring, sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le
          (by rw [hΔ_v]; exact WithZero.exp_le_exp.mpr hΔ_le)
          (by rw [Valuation.map_neg]; exact hdiff))
      have hx_le : Valued.v a.1.2.out.1 ≤
          WithZero.exp (-(((a.1.1.val + m_t + 1) / 2 : ℕ) : ℤ)) := by
        by_contra! hgt
        have hlt2 : WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) < Valued.v (a.1.2.out.1 ^ 2) := by
          by_cases hx0 : a.1.2.out.1 = 0
          · simp [hx0] at hgt
          · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
            rw [← hr, WithZero.exp, WithZero.coe_lt_coe] at hgt
            have hlog := Multiplicative.toAdd_lt.mpr hgt
            simp only [toAdd_ofAdd] at hlog
            rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
            have hgt2 : -(((a.1.1.val + m_t + 1) / 2 : ℕ) : ℤ) < Multiplicative.toAdd r := hlog
            have h2 : -((a.1.1.val + m_t : ℕ) : ℤ) < 2 * Multiplicative.toAdd r := by omega
            refine Multiplicative.toAdd_lt.mp ?_
            simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul]
            exact h2
        exact not_lt_of_ge hx2 hlt2
      exact ⟨hm_gt, hm_ub, hx_le⟩
    · rintro ⟨hm_gt, hm_ub, hx_le⟩
      refine ⟨?_, hm_gt⟩
      have hx2 : Valued.v (a.1.2.out.1 ^ 2) ≤ WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) := by
        rw [map_pow]
        calc Valued.v a.1.2.out.1 ^ 2
            ≤ (WithZero.exp (-(((a.1.1.val + m_t + 1) / 2 : ℕ) : ℤ))) ^ 2 :=
              pow_le_pow_left' hx_le 2
          _ ≤ WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
              exact Multiplicative.toAdd_le.mp (by simp; omega)
      have hdiff : Valued.v (Δ - a.1.2.out.1 ^ 2) ≤
          WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) := by
        rw [sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le
          (by rw [hΔ_v]; exact WithZero.exp_le_exp.mpr (by omega))
          (by rw [Valuation.map_neg]; exact hx2))
      calc WithZero.exp (a.1.1.val : ℤ) * Valued.v (Δ - a.1.2.out.1 ^ 2)
          ≤ WithZero.exp (a.1.1.val : ℤ) * WithZero.exp (-((a.1.1.val + m_t : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left hdiff WithZero.exp_pos.le
        _ = WithZero.exp (-(m_t : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma elliptic_K_and_I_some_val {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hkd : k ≠ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F)))
    (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))})
    (y : New.ResField (w.below F))
    (hrep_ball : matBallFn (w.below F) k
      ((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1) = 1)
    (hrep_det : Valued.v (((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1).det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    (hm_mat : ((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1 * (localIwahoriSwap (w.below F) y).1)⁻¹ * δ₀ *
        (glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1 * (localIwahoriSwap (w.below F) y).1)).1 =
      !![t + (a.1.2.out.1 + (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ) *
            (repRes (w.below F) y : New.LocInt (w.below F))),
         (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ);
         (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (-(a.1.1.val : ℤ)) *
            (Δ - (a.1.2.out.1 + (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ) *
              (repRes (w.below F) y : New.LocInt (w.below F))) ^ 2),
         t - (a.1.2.out.1 + (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ) *
            (repRes (w.below F) y : New.LocInt (w.below F)))]) :
    let v := w.below F
    let ϖ := New.uniformizer v
    let rep_a := glUpperBot v (ϖ ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1
    let m := a.1.1.val
    let x' := a.1.2.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)
    let m_t : ℕ := k / 2
    let val := (v.q : ℂ) ^ m_t * localQuadCharVal F d w hwσ t
    iwahoriPsi F d w hwσ k ((rep_a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep_a * (localIwahoriSwap v y).1)) =
      if m_t ≤ m ∧ m + 1 ≤ d_Δ - m_t ∧
          Valued.v x' ≤ WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))
      then val else 0 := by
  intro v ϖ rep_a m x' m_t val
  let K_v := New.localIntGL (Fin 2) v
  let B := (rep_a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep_a * (localIwahoriSwap v y).1)
  have hB_eq : B = (localIwahoriSwap v y).1⁻¹ * (rep_a⁻¹ * δ₀ * rep_a) *
      (localIwahoriSwap v y).1 := by dsimp only [B]; group
  have hB_int : ∀ i j : Fin 2, Valued.v (B.1 i j) ≤ 1 := by
    have hb := matBallFn_biinv v k (rep_a⁻¹ * δ₀ * rep_a) (localIwahoriSwap v y).1⁻¹
      (localIwahoriSwap v y).1 (K_v.inv_mem (localIwahoriSwap v y).2) (localIwahoriSwap v y).2
    rw [← hB_eq] at hb
    have h1 : matBallFn v k B = 1 := hb.trans hrep_ball
    dsimp only [matBallFn] at h1
    split_ifs at h1 with h
    · exact h.1
    · exfalso; exact one_ne_zero h1.symm
  have hB_det : Valued.v (B.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
    have hdet_conj (g z₀ : GL (Fin 2) (New.LocField v)) :
        ((g⁻¹ * z₀ * g).det : New.LocField v) = z₀.det :=
      congrArg Units.val (show (g⁻¹ * z₀ * g).det = z₀.det by simp [map_mul, map_inv, mul_comm])
    rw [hB_eq, hdet_conj, hrep_det]
  have h0110 : B.1 0 1 * B.1 1 0 = Δ - (-x') ^ 2 := by
    rw [hm_mat]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp [x']; ring
  have h := elliptic_iwahoriPsi_eq hd hd8 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v hk_le hdet_v B
    hB_int hB_det (by rw [hm_mat]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; ring)
    (by rw [hm_mat]; dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; ring) h0110
  rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc hkd]
  have hiff : (Valued.v (B.1 0 1) ≤ WithZero.exp (-(m_t : ℤ)) ∧
        Valued.v (B.1 1 0) < WithZero.exp (-(m_t : ℤ))) ↔
      (m_t ≤ m ∧ m + 1 ≤ d_Δ - m_t ∧
        Valued.v x' ≤ WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))) := by
    rw [hm_mat]
    change (Valued.v ((ϖ : New.LocField v) ^ (m : ℤ)) ≤ WithZero.exp (-(m_t : ℤ)) ∧
        Valued.v ((ϖ : New.LocField v) ^ (-(m : ℤ)) * (Δ - x' ^ 2)) < WithZero.exp (-(m_t : ℤ))) ↔ _
    have h01_iff : Valued.v ((ϖ : New.LocField v) ^ (m : ℤ)) ≤ WithZero.exp (-(m_t : ℤ)) ↔
        m_t ≤ m := by
      rw [map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
        show (m : ℤ) • (-1 : ℤ) = -(m : ℤ) by simp, WithZero.exp_le_exp]
      omega
    have h10_iff : Valued.v ((ϖ : New.LocField v) ^ (-(m : ℤ)) * (Δ - x' ^ 2)) <
          WithZero.exp (-(m_t : ℤ)) ↔
        Valued.v (Δ - x' ^ 2) ≤ WithZero.exp (-((m + 1 + m_t : ℕ) : ℤ)) := by
      rw [elliptic_K_and_I_lt_exp_iff, map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
        show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
      constructor <;> intro hle
      · have hmul := mul_le_mul_of_nonneg_left hle (WithZero.exp_pos (a := -(m : ℤ))).le
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at hmul
        rwa [show -(m : ℤ) + (-(m_t : ℤ) - 1) = -((m + 1 + m_t : ℕ) : ℤ) by omega] at hmul
      · calc WithZero.exp (m : ℤ) * Valued.v (Δ - x' ^ 2)
            ≤ WithZero.exp (m : ℤ) * WithZero.exp (-((m + 1 + m_t : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hle (WithZero.exp_pos (a := (m : ℤ))).le
          _ = WithZero.exp (-(m_t : ℤ) - 1) := by rw [← WithZero.exp_add]; congr 1; omega
    rw [h01_iff, h10_iff, elliptic_K_and_I_Δ_sq_iff hd8 w hram d_Δ hΔ_ns hΔ_v (m + 1 + m_t) x']
    constructor <;> rintro ⟨hm0, hN, hx'⟩ <;> exact ⟨hm0, by omega, hx'⟩
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
