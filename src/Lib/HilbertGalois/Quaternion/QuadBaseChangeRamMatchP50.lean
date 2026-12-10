module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP31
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

lemma elliptic_iwahoriPsi_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ z : New.LocField (w.below F)}
    (_ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (B : GL (Fin 2) (New.LocField (w.below F)))
    (_hB_int : ∀ i j : Fin 2, Valued.v (B.1 i j) ≤ 1)
    (hB_det : Valued.v (B.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    (hB00 : B.1 0 0 = t - z) (hB11 : B.1 1 1 = t + z)
    (hB01_10 : B.1 0 1 * B.1 1 0 = Δ - z ^ 2) :
    let v := w.below F
    iwahoriPsi F d w hwσ k B =
      if k = d_Δ then 0
      else if Valued.v (B.1 0 1) ≤ WithZero.exp (-((k / 2 : ℕ) : ℤ)) ∧
          Valued.v (B.1 1 0) < WithZero.exp (-((k / 2 : ℕ) : ℤ)) then
        (v.q : ℂ) ^ (k / 2) * localQuadCharVal F d w hwσ t
      else 0 := by
  intro v
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hsummand_zero {a : ℕ} (ha : a ≤ k)
      (hlt_m : 2 * min a (k - a) < k)
      (ht_lt : Valued.v t < WithZero.exp (-((min a (k - a) : ℕ) : ℤ))) :
      localConv v (localIwahori v) (localIwahoriU1Pow F d w hwσ a)
        (localIwahoriU2Pow F d w hwσ (k - a)) B = 0 := by
    rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a ha B]
    set m₀ := min a (k - a)
    refine ite_eq_right_iff.mpr fun hcond ↦ False.elim ?_
    rcases hcond with ⟨hint, _, h10, hdiag⟩
    have h01 : Valued.v (B.1 0 1) ≤ WithZero.exp (-(m₀ : ℤ)) := hint 0 1
    have hmul_lt : Valued.v (Δ - z ^ 2) < WithZero.exp (-((2 * m₀ : ℕ) : ℤ)) := by
      rw [← hB01_10, map_mul, show (-((2 * m₀ : ℕ) : ℤ)) = -(m₀ : ℤ) + -(m₀ : ℤ) by omega,
        WithZero.exp_add]
      calc Valued.v (B.1 0 1) * Valued.v (B.1 1 0)
          ≤ WithZero.exp (-(m₀ : ℤ)) * Valued.v (B.1 1 0) :=
            mul_le_mul_of_nonneg_right h01 zero_le
        _ < WithZero.exp (-(m₀ : ℤ)) * WithZero.exp (-(m₀ : ℤ)) :=
            mul_lt_mul_of_pos_left h10 WithZero.exp_pos
    have hdiag_val : Valued.v (B.1 0 0) = WithZero.exp (-(m₀ : ℤ)) ∨
        Valued.v (B.1 1 1) = WithZero.exp (-(m₀ : ℤ)) := by
      split_ifs at hdiag
      · exact Or.inr hdiag
      · exact Or.inl hdiag
      · exact Or.inl hdiag.1
    have hz_val : Valued.v z = WithZero.exp (-(m₀ : ℤ)) := by
      rcases hdiag_val with h0 | h1
      · rw [hB00, sub_eq_add_neg] at h0
        have hz_nlt : ¬ Valued.v (-z) < WithZero.exp (-(m₀ : ℤ)) := fun hlt ↦
          ((Valuation.map_add _ t (-z)).trans_lt (max_lt ht_lt hlt)).ne h0
        have hnz_gt : ¬ WithZero.exp (-(m₀ : ℤ)) < Valued.v (-z) := fun hgt ↦ by
          have hne' : Valued.v t ≠ Valued.v (-z) := (ht_lt.trans hgt).ne
          rw [Valued.v.map_add_of_distinct_val hne', max_eq_right (ht_lt.trans hgt).le] at h0
          exact hgt.ne' h0
        rw [Valuation.map_neg] at hz_nlt hnz_gt
        exact le_antisymm (not_lt.mp hnz_gt) (not_lt.mp hz_nlt)
      · rw [hB11] at h1
        have hz_nlt : ¬ Valued.v z < WithZero.exp (-(m₀ : ℤ)) := fun hlt ↦
          ((Valuation.map_add _ t z).trans_lt (max_lt ht_lt hlt)).ne h1
        have hnz_gt : ¬ WithZero.exp (-(m₀ : ℤ)) < Valued.v z := fun hgt ↦ by
          have hne' : Valued.v t ≠ Valued.v z := (ht_lt.trans hgt).ne
          rw [Valued.v.map_add_of_distinct_val hne', max_eq_right (ht_lt.trans hgt).le] at h1
          exact hgt.ne' h1
        exact le_antisymm (not_lt.mp hnz_gt) (not_lt.mp hz_nlt)
    have hΔ_lt : Valued.v Δ < Valued.v (z ^ 2) := by
      rw [hΔ_v, map_pow, hz_val, show (WithZero.exp (-(m₀ : ℤ))) ^ 2 =
          WithZero.exp (-((2 * m₀ : ℕ) : ℤ)) by
        simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_inj]
        exact Multiplicative.toAdd.injective (by simp)]
      exact WithZero.exp_lt_exp.mpr (by dsimp only [m₀] at hlt_m; omega)
    have hdiff_eq : Valued.v (Δ - z ^ 2) = WithZero.exp (-((2 * m₀ : ℕ) : ℤ)) := by
      rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hΔ_lt.ne),
        Valuation.map_neg, max_eq_right hΔ_lt.le, map_pow, hz_val]
      simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_inj]
      exact Multiplicative.toAdd.injective (by simp)
    exact hmul_lt.ne hdiff_eq
  by_cases hkd : k = d_Δ
  · subst hkd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have ht2_le : Valued.v (t ^ 2) ≤ WithZero.exp (-(k : ℤ)) := by
      rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring]
      exact (Valuation.map_add _ _ _).trans (max_le hdet_v.le hΔ_v.le)
    rw [iwahoriPsi]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hlt_m : 2 * min a (k - a) < k
    · have ht_lt : Valued.v t < WithZero.exp (-((min a (k - a) : ℕ) : ℤ)) := by
        by_contra! hge
        have hpow_ge : WithZero.exp (-((2 * min a (k - a) : ℕ) : ℤ)) ≤ Valued.v (t ^ 2) := by
          rw [map_pow]
          calc WithZero.exp (-((2 * min a (k - a) : ℕ) : ℤ))
              = (WithZero.exp (-((min a (k - a) : ℕ) : ℤ))) ^ 2 := by
                simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_inj]
                exact Multiplicative.toAdd.injective (by simp)
            _ ≤ Valued.v t ^ 2 := pow_le_pow_left' hge 2
        have hbad := hpow_ge.trans ht2_le
        rw [WithZero.exp_le_exp] at hbad; omega
      exact hsummand_zero ha_le hlt_m ht_lt
    · rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a ha_le B]
      set m₀ := min a (k - a)
      have hm_eq : 2 * m₀ = k := by omega
      refine ite_eq_right_iff.mpr fun hcond ↦ False.elim ?_
      rcases hcond with ⟨hint, _, h10, _⟩
      have h01 : Valued.v (B.1 0 1) ≤ WithZero.exp (-(m₀ : ℤ)) := hint 0 1
      have hmul_lt : Valued.v (Δ - z ^ 2) < Valued.v Δ := by
        rw [← hB01_10, map_mul, hΔ_v, ← hm_eq,
          show -((2 * m₀ : ℕ) : ℤ) = -(m₀ : ℤ) + -(m₀ : ℤ) by omega, WithZero.exp_add]
        calc Valued.v (B.1 0 1) * Valued.v (B.1 1 0)
            ≤ WithZero.exp (-(m₀ : ℤ)) * Valued.v (B.1 1 0) :=
              mul_le_mul_of_nonneg_right h01 (zero_le (a := Valued.v (B.1 1 0)))
          _ < WithZero.exp (-(m₀ : ℤ)) * WithZero.exp (-(m₀ : ℤ)) :=
              mul_lt_mul_of_pos_left h10 WithZero.exp_pos
      have hge := val_sq_sub_nonsquare_ge v h2v hΔ_ne hΔ_ns z
      rw [Valuation.map_sub_swap] at hmul_lt
      exact not_lt_of_ge hge hmul_lt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd]
    have hk_lt : k < d_Δ := lt_of_le_of_ne hk_le hkd
    have hΔ_lt : Valued.v Δ < Valued.v (t ^ 2 - Δ) := by
      rw [hΔ_v, hdet_v]; exact WithZero.exp_lt_exp.mpr (by omega)
    have ht2_v : Valued.v (t ^ 2) = WithZero.exp (-(k : ℤ)) := by
      have heq : t ^ 2 = (t ^ 2 - Δ) + Δ := by ring
      rw [heq, Valued.v.map_add_of_distinct_val hΔ_lt.ne', max_eq_left hΔ_lt.le, hdet_v]
    have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using ht2_v.symm)
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
    have hk_even : Even k := by
      rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
      have hlog := congrArg Multiplicative.toAdd ht2_v
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      exact ⟨(-Multiplicative.toAdd r).toNat, by omega⟩
    let m_t : ℕ := k / 2
    have hm_t_2 : 2 * m_t = k := by obtain ⟨s, rfl⟩ := hk_even; dsimp only [m_t]; omega
    have ht_v : Valued.v t = WithZero.exp (-(m_t : ℤ)) := by
      rw [← hr, WithZero.exp, WithZero.coe_inj]
      rw [map_pow, ← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
      have hlog := congrArg Multiplicative.toAdd ht2_v
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      exact Multiplicative.toAdd.injective (by simp; omega)
    by_cases hcond : Valued.v (B.1 0 1) ≤ WithZero.exp (-((k / 2 : ℕ) : ℤ)) ∧
        Valued.v (B.1 1 0) < WithZero.exp (-((k / 2 : ℕ) : ℤ))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hcond' : Valued.v (B.1 0 1) ≤ WithZero.exp (-(m_t : ℤ)) ∧
          Valued.v (B.1 1 0) < WithZero.exp (-(m_t : ℤ)) := hcond
      have hmul_lt : Valued.v (Δ - z ^ 2) < WithZero.exp (-(k : ℤ)) := by
        rw [← hB01_10, map_mul, ← hm_t_2,
          show -((2 * m_t : ℕ) : ℤ) = -(m_t : ℤ) + -(m_t : ℤ) by omega, WithZero.exp_add]
        calc Valued.v (B.1 0 1) * Valued.v (B.1 1 0)
            ≤ WithZero.exp (-(m_t : ℤ)) * Valued.v (B.1 1 0) :=
              mul_le_mul_of_nonneg_right hcond'.1 zero_le
          _ < WithZero.exp (-(m_t : ℤ)) * WithZero.exp (-(m_t : ℤ)) :=
              mul_lt_mul_of_pos_left hcond'.2 WithZero.exp_pos
      have hz_lt : Valued.v z < WithZero.exp (-(m_t : ℤ)) := by
        by_contra! hge
        have hz2_ge : WithZero.exp (-(k : ℤ)) ≤ Valued.v (z ^ 2) := by
          rw [map_pow, ← hm_t_2,
            show -((2 * m_t : ℕ) : ℤ) = -(m_t : ℤ) + -(m_t : ℤ) by omega, WithZero.exp_add, sq]
          exact mul_le_mul' hge hge
        have hΔ_lt2 : Valued.v Δ < Valued.v (z ^ 2) :=
          (hΔ_v.trans_lt (WithZero.exp_lt_exp.mpr (by omega))).trans_le hz2_ge
        have hdiff_eq : Valued.v (Δ - z ^ 2) = Valued.v (z ^ 2) := by
          rw [sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hΔ_lt2.ne),
            Valuation.map_neg, max_eq_right hΔ_lt2.le]
        rw [hdiff_eq] at hmul_lt
        exact not_lt_of_ge hz2_ge hmul_lt
      have h00_eq : Valued.v (B.1 0 0) = WithZero.exp (-(m_t : ℤ)) := by
        rw [hB00, sub_eq_add_neg, Valued.v.map_add_of_distinct_val
            (by rw [Valuation.map_neg, ht_v]; exact hz_lt.ne'),
          ht_v, max_eq_left (by rw [Valuation.map_neg]; exact hz_lt.le)]
      have h11_eq : Valued.v (B.1 1 1) = WithZero.exp (-(m_t : ℤ)) := by
        rw [hB11, Valued.v.map_add_of_distinct_val (by rw [ht_v]; exact hz_lt.ne'),
          ht_v, max_eq_left hz_lt.le]
      have hint_m : ∀ i j : Fin 2, Valued.v (B.1 i j) ≤ WithZero.exp (-(m_t : ℤ)) := by
        intro i j; fin_cases i <;> fin_cases j
        · exact h00_eq.le
        · exact hcond.1
        · exact hcond.2.le
        · exact h11_eq.le
      rw [(iwahoriPsi_eq_of_val hd hd8 hσ w hwσ hram k B).1 m_t (by omega) hint_m hB_det hcond.2 h00_eq]
      congr 1
      have h00_ne : B.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00_eq]; exact WithZero.exp_pos.ne')
      have hdiv_lt : Valued.v (B.1 0 0 / t - 1) < 1 := by
        rw [hB00, show (t - z) / t - 1 = -z / t by field_simp [ht_ne]; ring,
          map_div₀, Valuation.map_neg, ht_v, div_eq_mul_inv]
        calc Valued.v z * (WithZero.exp (-(m_t : ℤ)))⁻¹
            < WithZero.exp (-(m_t : ℤ)) * (WithZero.exp (-(m_t : ℤ)))⁻¹ :=
              mul_lt_mul_of_pos_right hz_lt (inv_pos.mpr WithZero.exp_pos)
          _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
      have hmul_div : B.1 0 0 = t * (B.1 0 0 / t) := by field_simp [ht_ne]
      have hunit_eq : Units.mk0 (B.1 0 0) h00_ne = Units.mk0 t ht_ne *
          Units.mk0 (B.1 0 0 / t) (div_ne_zero h00_ne ht_ne) := Units.ext hmul_div
      simp only [localQuadCharVal, h00_ne, ↓reduceDIte, ht_ne, hunit_eq,
        localQuadChar_mul hd hd8 hσ w hwσ hram]
      rw [localQuadChar_one_add_lt hd hd8 hσ w hwσ hram
        (u := Units.mk0 (B.1 0 0 / t) (div_ne_zero h00_ne ht_ne)) hdiv_lt, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, iwahoriPsi]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases ha_eq : a = m_t
      · subst ha_eq
        rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k m_t ha_le B]
        have hm_min : min m_t (k - m_t) = m_t := by omega
        rw [hm_min]
        refine ite_eq_right_iff.mpr fun hc ↦ False.elim (hcond ⟨hc.1 0 1, hc.2.2.1⟩)
      · have hlt_m : 2 * min a (k - a) < k := by omega
        have ht_lt : Valued.v t < WithZero.exp (-((min a (k - a) : ℕ) : ℤ)) := by
          rw [ht_v]; exact WithZero.exp_lt_exp.mpr (by omega)
        exact hsummand_zero ha_le hlt_m ht_lt

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
