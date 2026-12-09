module

public import Lib.HilbertModularForms.Interface.CuspLabels
import Mathlib.Algebra.Order.Star.Int

/-!
# Adelic cusp valuations and `cuspC` divisibility (`DK23Props` helpers)

Connects `cuspC P 𝒜` divisibility at a finite place `v` to the `v`-adic valuation inequality
between the entries of `invCol (cuspRepToGL P 𝒜)`, and proves `jSet_prodIdeal_eq_of_C0Set`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem invCol_cuspRepToGL {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    (𝒜 : CuspRep F) (v : HeightOneSpectrum (𝓞 F)) :
    invCol (cuspRepToGL P 𝒜) 0 v =
        ((P.ϖ 𝒜.cl)⁻¹.1 v) * algebraMap F (v.adicCompletion F) 𝒜.a ∧
      invCol (cuspRepToGL P 𝒜) 1 v = algebraMap F (v.adicCompletion F) 𝒜.c := by
  have hinv : (cuspRepToGL P 𝒜)⁻¹ =
      diagGL (P.ϖ 𝒜.cl)⁻¹ 1 * diagEmb 𝒜.mat := by
    apply inv_eq_of_mul_eq_one_right
    simp only [cuspRepToGL, componentRep]
    rw [mul_assoc (diagEmb 𝒜.mat⁻¹), ← mul_assoc (diagGL (P.ϖ 𝒜.cl) 1)]
    have hdiag : diagGL (P.ϖ 𝒜.cl) 1 * diagGL (P.ϖ 𝒜.cl)⁻¹ 1 = 1 := by
      rw [diagGL, diagGL, ← map_mul]
      convert map_one (TauCeti.diagGL (k := FiniteAdeleRing (𝓞 F) F) (ι := Fin 2))
      ext i; fin_cases i <;> simp
    rw [hdiag, one_mul, ← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one]
  constructor
  · unfold invCol
    rw [hinv]
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      diagGL, TauCeti.diagGL_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true,
      zero_mul, add_zero, Matrix.cons_val_zero, FiniteAdeleRing.mul_apply]
    rfl
  · unfold invCol
    rw [hinv]
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      diagGL, TauCeti.diagGL_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true,
      zero_mul, zero_add, Matrix.cons_val_one, FiniteAdeleRing.mul_apply]
    change 1 * algebraMap F (v.adicCompletion F) 𝒜.c = _
    rw [one_mul]

theorem invCol_ne_zero_pair {F : Type} [Field F] [NumberField F]
    (g : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) (v : HeightOneSpectrum (𝓞 F)) :
    invCol g 0 v ≠ 0 ∨ invCol g 1 v ≠ 0 := by
  by_contra h; push Not at h
  have hdet0 : ((↑g⁻¹.det : FiniteAdeleRing (𝓞 F) F) v) = 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    change invCol g 0 v * _ - _ * invCol g 1 v = 0; simp [h.1, h.2]
  exact IsDedekindDomain.FiniteAdeleRing.coe_units_apply_ne_zero g⁻¹.det v hdet0

theorem cuspC_coe_eq {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    (𝒜 : CuspRep F) :
    (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) *
        ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
  set J : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
      (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) *
      ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
  have hJle : J ≤ 1 := by
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) :=
      le_sup_right
    have hm : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) *
        ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤
        (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by gcongr
    rwa [mul_inv_cancel₀ (Units.ne_zero (cuspB P 𝒜))] at hm
  exact FractionalIdeal.ext fun x ↦ by
    rw [FractionalIdeal.mem_coeIdeal]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJle hx)
    exact ⟨a, show Algebra.linearMap (𝓞 F) F a ∈ (J : Submodule (𝓞 F) F) by
      rw [Algebra.linearMap_apply, ha]; exact hx, ha⟩

theorem valuation_eq_exp_neg_count {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    v.valuation F x =
      WithZero.exp (-FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ x)) := by
  obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb0
  have ha0 : a ≠ 0 := fun ha ↦ hx (by simp [ha])
  have hspan_div : FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b) =
      (Ideal.span {a} : FractionalIdeal (𝓞 F)⁰ F) *
        (Ideal.span {b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [div_eq_mul_inv, map_mul, map_inv₀,
      ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton]
  have haI : (Ideal.span {a} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp ha0
  have hbI : (Ideal.span {b} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hbne
  rw [hspan_div, FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr haI)
      (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hbI)),
    FractionalIdeal.count_inv F v (Ideal.span {b} : FractionalIdeal (𝓞 F)⁰ F),
    FractionalIdeal.count_coeIdeal F v haI, FractionalIdeal.count_coeIdeal F v hbI]
  rw [div_eq_mul_inv, map_mul, map_inv₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    v.intValuation_if_neg ha0, v.intValuation_if_neg hbne,
    ← WithZero.exp_neg, ← WithZero.exp_add]
  congr 1; ring

theorem cuspC_dvd_iff_val_lt {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    (𝒜 : CuspRep F) (hc0 : 𝒜.c ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ cuspC P 𝒜 ↔
      Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) < Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) := by
  have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
    have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
    rw [cuspC_coe_eq] at hJ0
    simp [hc0, Units.ne_zero] at hJ0
  have hc_coe_ne : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hc_ne
  obtain ⟨hinvc0, hinvc1⟩ := invCol_cuspRepToGL P 𝒜 v
  have hval_emb : ∀ x : F, Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
    fun x ↦ HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  have hvarpi : Valued.v ((P.ϖ 𝒜.cl)⁻¹.1 v) =
      WithZero.exp (FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)) := by
    rw [IsDedekindDomain.FiniteAdeleRing.valued_coe_units_inv_apply]
    nth_rw 1 [← WithZero.exp_log
      (IsDedekindDomain.FiniteAdeleRing.valued_coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v)]
    rw [← WithZero.exp_neg, ← IsDedekindDomain.FiniteAdeleRing.adicOrd_def,
      ← IsDedekindDomain.FiniteAdeleRing.count_coe_toFractionalIdeal,
      P.toFractionalIdeal_ϖ 𝒜.cl]; rfl
  set I₁ : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)
  have hI₁_ne : I₁ ≠ 0 := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0)
    (Units.ne_zero _)
  have hcount_I₁ : FractionalIdeal.count F v I₁ =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c) +
        FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0) (Units.ne_zero _)
  by_cases ha0 : 𝒜.a = 0
  · rw [hinvc0, hinvc1, ha0, map_zero, mul_zero, map_zero]
    have hcb : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = I₁ := by
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔ I₁ = I₁
      simp [ha0]
    have hcc : cuspC P 𝒜 = 1 := by
      rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 F) (K := F), cuspC_coe_eq, hcb,
        mul_inv_cancel₀ hI₁_ne, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
    simp only [hcc, Ideal.one_eq_top, not_lt_zero, iff_false]
    exact fun hv ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hv))
  · set I₀ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a
    have hI₀_ne : I₀ ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha0
    have hv1 : Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) =
        WithZero.exp (-FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c)) := by
      rw [hinvc1, hval_emb, valuation_eq_exp_neg_count v hc0]
    have hv0 : Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) =
        WithZero.exp (FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) -
          FractionalIdeal.count F v I₀) := by
      rw [hinvc0, map_mul, hvarpi, hval_emb, valuation_eq_exp_neg_count v ha0, ← WithZero.exp_add]
      congr 1
    have hlt_iff : Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) < Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) ↔
        FractionalIdeal.count F v I₀ < FractionalIdeal.count F v I₁ := by
      rw [hv1, hv0, WithZero.exp_lt_exp, hcount_I₁]; omega
    rw [hlt_iff, ← not_iff_not, ← FractionalIdeal.count_coeIdeal_eq_zero_iff (K := F) (v := v) hc_ne,
      not_lt]
    have hCeq : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = I₁ * (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
      cuspC_coe_eq P 𝒜
    have hcount_C : FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.count F v I₁ - FractionalIdeal.count F v (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hCeq, FractionalIdeal.count_mul F v hI₁_ne (inv_ne_zero (Units.ne_zero _)),
        FractionalIdeal.count_inv F v (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)]; ring
    have hB_le : FractionalIdeal.count F v (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≤
        min (FractionalIdeal.count F v I₀) (FractionalIdeal.count F v I₁) :=
      le_min (FractionalIdeal.count_mono F v hI₀_ne le_sup_left)
        (FractionalIdeal.count_mono F v hI₁_ne le_sup_right)
    constructor
    · intro hcz
      by_contra hlt
      exact absurd (lt_of_lt_of_le (hB_le.trans_lt (min_lt_iff.mpr (Or.inl (lt_of_not_ge hlt))))
        (by linarith [hcount_C, hcz])) (lt_irrefl _)
    · intro hge
      by_contra hcz
      have hv_dvd : v.asIdeal ∣ cuspC P 𝒜 :=
        by_contra fun hnd ↦ hcz ((FractionalIdeal.count_coeIdeal_eq_zero_iff hc_ne).mpr hnd)
      have hv_le : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≤ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) :=
        fun _ hx ↦ by
          rw [FractionalIdeal.mem_coeIdeal] at hx ⊢
          rcases hx with ⟨a, ha, rfl⟩
          exact ⟨a, Ideal.le_of_dvd hv_dvd ha, rfl⟩
      have hv_inv_le : ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤
          (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
        calc ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
            = ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
                ((cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
                  (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
                rw [mul_inv_cancel₀ hc_coe_ne, mul_one]
          _ ≤ ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
                ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) *
                  (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by gcongr
          _ = (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
                rw [← mul_assoc, inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
                  one_mul]
      have hC_inv : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
          (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * I₁⁻¹ := by
        rw [hCeq, mul_inv, inv_inv, mul_comm]
      have hval_le_of_nonneg : ∀ {J : FractionalIdeal (𝓞 F)⁰ F}, J ≠ 0 →
          0 ≤ FractionalIdeal.count F v J → ∀ z ∈ J, v.valuation F z ≤ 1 := by
        intro J hJ hcJ z hz
        by_cases hz0 : z = 0
        · simp [hz0]
        have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ z ≤ J :=
          FractionalIdeal.spanSingleton_le_iff_mem.mpr hz
        have hc := hcJ.trans (FractionalIdeal.count_mono F v
          (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hz0) hsp)
        rw [valuation_eq_exp_neg_count v hz0, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega
      have hB_le_one : ∀ z ∈ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * I₁⁻¹, v.valuation F z ≤ 1 := by
        intro z hz
        have hz' : z ∈ (I₀ * I₁⁻¹) ⊔ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hBdef : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * I₁⁻¹ =
              (I₀ * I₁⁻¹) ⊔ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            have hsup : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = I₀ ⊔ I₁ := rfl
            rw [hsup]
            apply le_antisymm
            · rw [FractionalIdeal.mul_le]
              intro a ha b hb
              rcases Submodule.mem_sup.mp ha with ⟨a₀, ha₀, a₁, ha₁, rfl⟩
              rw [add_mul]
              exact Submodule.add_mem _
                (Submodule.mem_sup_left (FractionalIdeal.mul_mem_mul ha₀ hb))
                (Submodule.mem_sup_right (by
                  have hm := FractionalIdeal.mul_mem_mul ha₁ hb
                  rwa [mul_inv_cancel₀ hI₁_ne] at hm))
            · refine sup_le ?_ ?_
              · exact mul_le_mul_of_nonneg_right le_sup_left (FractionalIdeal.zero_le _)
              · have h1le := mul_le_mul_of_nonneg_right (le_sup_right : I₁ ≤ I₀ ⊔ I₁)
                  (FractionalIdeal.zero_le I₁⁻¹)
                rwa [mul_inv_cancel₀ hI₁_ne] at h1le
          exact hBdef ▸ hz
        rcases Submodule.mem_sup.mp hz' with ⟨a, ha, b, hb, rfl⟩
        have hI01_count : 0 ≤ FractionalIdeal.count F v (I₀ * I₁⁻¹) := by
          rw [FractionalIdeal.count_mul F v hI₀_ne (inv_ne_zero hI₁_ne),
            FractionalIdeal.count_inv F v I₁]; omega
        have ha_val : v.valuation F a ≤ 1 :=
          hval_le_of_nonneg (mul_ne_zero hI₀_ne (inv_ne_zero hI₁_ne)) hI01_count a ha
        have hb_val : v.valuation F b ≤ 1 :=
          hval_le_of_nonneg one_ne_zero (by rw [FractionalIdeal.count_one F v]) b hb
        exact (Valuation.map_add _ a b).trans (max_le ha_val hb_val)
      have hmul_lt : ∀ x ∈ ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
          (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F), v.valuation F x < 1 := by
        intro x hx
        have hx' : x ∈ (((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
            Submodule (𝓞 F) F) *
          ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
          rwa [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.mem_coeToSubmodule]
        refine Submodule.mul_induction_on hx' ?_ ?_
        · intro z hz r hr
          have hz_val : v.valuation F z ≤ 1 := hB_le_one z (hC_inv ▸ hv_inv_le hz)
          change r ∈ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) at hr
          rw [FractionalIdeal.mem_coeIdeal] at hr
          obtain ⟨r₀, hr₀, hrr₀⟩ := hr
          have hr_val : v.valuation F r < 1 := by
            rw [← hrr₀, v.valuation_of_algebraMap]
            exact (v.intValuation_lt_one_iff_mem r₀).mpr hr₀
          rw [map_mul]
          calc v.valuation F z * v.valuation F r
              ≤ 1 * v.valuation F r := by gcongr
            _ = v.valuation F r := one_mul _
            _ < 1 := hr_val
        · intro a b ha hb
          exact (Valuation.map_add _ a b).trans_lt (max_lt ha hb)
      have h1mem : (1 : F) ∈ ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
          (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]
        exact FractionalIdeal.one_mem_one _
      have h1lt := hmul_lt 1 h1mem
      rw [map_one] at h1lt
      exact lt_irrefl _ h1lt

theorem cuspZeroPred_antitone_left {F : Type} [Field F] [NumberField F]
    {𝔞 𝔟 𝔫 : (Ideal (𝓞 F))⁰} (h : 𝔞.1 ∣ 𝔟.1) {g : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)} :
    cuspZeroPred 𝔟 𝔫 g → cuspZeroPred 𝔞 𝔫 g :=
  fun hg v hva hv𝔫 ↦ hg v (dvd_trans hva h) hv𝔫

theorem jSet_prodIdeal_eq_of_C0Set {F : Type} [Field F] [NumberField F]
    (P : PolarizationData F) {𝔞 𝔫 : (Ideal (𝓞 F))⁰} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : (prodIdeal S).1 ∣ 𝔞.1) {𝒜 : CuspRep F} (h0 : 𝒜.toCusp P 𝔫 ∈ C0Set 𝔞 𝔫) :
    JSet P 𝔫 (prodIdeal S) 𝒜 = S := by
  ext v
  simp only [JSet, Finset.mem_filter, Modulus.mem_support_iff]
  rw [show (narrowRayModulus (prodIdeal S)).finitePart = (prodIdeal S).1 from rfl,
    prime_dvd_prodIdeal_iff]
  refine ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, ?_⟩⟩
  refine cuspZeroPred_antitone_left (dvd_trans ?_ hS) h0
  have hpv : (primeIdeal0 v).1 ∣ (prodIdeal S).1 :=
    prodIdeal_dvd_prodIdeal (Finset.singleton_subset_iff.mpr hv) |> fun hh ↦ by
      simpa [prodIdeal] using hh
  exact hpv

theorem spanSingleton_neg_eq {F : Type} [Field F] [NumberField F] (x : F) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ (-x) = FractionalIdeal.spanSingleton (𝓞 F)⁰ x := by
  ext y; simp only [FractionalIdeal.mem_spanSingleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩⟩

end Lib.HilbertModularForms
