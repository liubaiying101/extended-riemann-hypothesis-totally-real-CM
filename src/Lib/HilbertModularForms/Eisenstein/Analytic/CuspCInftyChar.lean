module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Characterization of `CInftySet` via `cuspC` divisibility and character sign helpers

Proves `charSign_inducedProdChar`, `mem_idealsPrimeTo_one`, and the divisibility equivalence
`cInftySet_iff_dvd_cuspC` (`𝒜 ∈ CInftySet 𝔫₂ (𝔫₁ * 𝔫₂) ↔ 𝔫₂ ∣ cuspC P 𝒜`).
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

theorem charSign_inducedProdChar {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    charSign (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) w = charSign χ₁ w + charSign χ₂ w := by
  have h1 : charSign (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹) w =
      charSign (χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂))) w +
      charSign (χ₂⁻¹.comp (classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂))) w := by
    simp only [charSign, inducedProdChar, map_mul, HeckeCharacter.infinityType_mul]; rfl
  rw [h1, charSign_comp_classMap, charSign_comp_classMap, charSign_inv]

theorem mem_idealsPrimeTo_one {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : 𝔫 = 1)
    (K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : K ∈ idealsPrimeTo (narrowRayModulus 𝔫) :=
  TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
    have hv' : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := by simpa [narrowRayModulus, h𝔫] using hv
    rw [Ideal.one_eq_top] at hv'
    exact absurd (top_le_iff.mp (Ideal.le_of_dvd hv')) v.isPrime.ne_top

theorem cInftySet_iff_dvd_cuspC (P : PolarizationData F) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (𝒜 : CuspRep F) :
    𝒜.toCusp P (𝔫₁ * 𝔫₂) ∈ CInftySet 𝔫₂ (𝔫₁ * 𝔫₂) ↔ 𝔫₂.1 ∣ cuspC P 𝒜 := by
  by_cases hc0 : 𝒜.c = 0
  · have hc_bot : cuspC P 𝒜 = ⊥ := bot_unique fun x hx ↦ by
      have hx' : algebraMap (𝓞 F) F x ∈ (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [FractionalIdeal.mem_coeIdeal]; exact ⟨x, hx, rfl⟩
      rw [cuspC_coe_eq, hc0, map_zero, zero_mul, zero_mul, FractionalIdeal.mem_zero_iff] at hx'
      simpa using (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mp hx'
    rw [hc_bot]
    refine ⟨fun _ ↦ dvd_zero _, fun _ v ↦ ?_⟩
    change Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) ≤ _
    rw [(invCol_cuspRepToGL P 𝒜 v).2, hc0, map_zero, map_zero]; exact zero_le
  · have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
      have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
      rw [cuspC_coe_eq] at hJ0; simp [hc0, Units.ne_zero] at hJ0
    have hmin_exp : ∀ v, min ((narrowRayModulus 𝔫₂).exponent v) ((narrowRayModulus (𝔫₁ * 𝔫₂)).exponent v) =
        (narrowRayModulus 𝔫₂).exponent v := fun v ↦
      min_eq_left (Modulus.exponent_mono (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂) v)
    let mc : Modulus F := narrowRayModulus ⟨cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hc_ne)⟩
    have hcount_c : ∀ v, FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = (mc.exponent v : ℤ) := fun v ↦ by
      rw [FractionalIdeal.count_coeIdeal F v hc_ne, Modulus.exponent_def]; rfl
    have hdvd_iff : 𝔫₂.1 ∣ cuspC P 𝒜 ↔ ∀ v, ((narrowRayModulus 𝔫₂).exponent v : ℤ) ≤
        FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
      simp_rw [hcount_c, Int.ofNat_le]
      refine ⟨fun h v ↦ Modulus.exponent_mono (Modulus.dvd_iff (𝔪 := narrowRayModulus 𝔫₂) (𝔫 := mc) |>.mpr
        ⟨h, Finset.Subset.refl _⟩) v, fun h ↦ Ideal.dvd_iff_le.mpr fun y hy ↦
        (narrowRayModulus 𝔫₂).mem_finitePart_of_forall_mem_pow_exponent fun v _ ↦
          (Ideal.pow_le_pow_right (h v)) (Ideal.dvd_iff_le.mp (mc.pow_exponent_dvd_finitePart v) hy)⟩
    have hval_emb : ∀ (v : HeightOneSpectrum (𝓞 F)) (x : F),
        Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
      fun v x ↦ HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
    have hvarpi : ∀ v, Valued.v ((P.ϖ 𝒜.cl)⁻¹.1 v) =
        WithZero.exp (FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)) := fun v ↦ by
      rw [IsDedekindDomain.FiniteAdeleRing.valued_coe_units_inv_apply]
      nth_rw 1 [← WithZero.exp_log (IsDedekindDomain.FiniteAdeleRing.valued_coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v)]
      rw [← WithZero.exp_neg, ← IsDedekindDomain.FiniteAdeleRing.adicOrd_def,
        ← IsDedekindDomain.FiniteAdeleRing.count_coe_toFractionalIdeal, P.toFractionalIdeal_ϖ 𝒜.cl]; rfl
    set I₁ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)
    have hI₁_ne : I₁ ≠ 0 := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0) (Units.ne_zero _)
    have hcount_I₁ : ∀ v, FractionalIdeal.count F v I₁ =
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c) +
          FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := fun v ↦
      FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0) (Units.ne_zero _)
    rw [hdvd_iff]
    change (∀ v, Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) ≤ _) ↔ _
    simp_rw [hmin_exp]
    by_cases ha0 : 𝒜.a = 0
    · have hcb : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = I₁ := by change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔ I₁ = I₁; simp [ha0]
      have hcc : cuspC P 𝒜 = 1 := by rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 F) (K := F), cuspC_coe_eq, hcb, mul_inv_cancel₀ hI₁_ne, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
      refine forall_congr' fun v ↦ ?_
      rw [(invCol_cuspRepToGL P 𝒜 v).1, (invCol_cuspRepToGL P 𝒜 v).2, ha0, map_zero, mul_zero, map_zero, max_eq_right zero_le, hcc, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
      have hv1_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) :=
        Valued.v.pos_iff.mpr ((map_ne_zero _).mpr hc0)
      have hle_iff : Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) ≤
          WithZero.exp (-((narrowRayModulus 𝔫₂).exponent v : ℤ)) *
            Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) ↔
          1 ≤ WithZero.exp (-((narrowRayModulus 𝔫₂).exponent v : ℤ)) :=
        ⟨fun h ↦ le_of_mul_le_mul_right (by simpa using h) hv1_pos,
         fun h ↦ by simpa using mul_le_mul_of_nonneg_right h zero_le⟩
      rw [hle_iff, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · set I₀ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a
      have hI₀_ne : I₀ ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha0
      have hcount_B : ∀ v, FractionalIdeal.count F v (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
          min (FractionalIdeal.count F v I₀) (FractionalIdeal.count F v I₁) := fun v ↦ by
        have hle : FractionalIdeal.count F v (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≤
            min (FractionalIdeal.count F v I₀) (FractionalIdeal.count F v I₁) :=
          le_min (FractionalIdeal.count_mono F v hI₀_ne le_sup_left) (FractionalIdeal.count_mono F v hI₁_ne le_sup_right)
        have hsum1 : I₀ * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ⊔ I₁ * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
          change I₀ * _ + I₁ * _ = 1; rw [← add_mul]
          change (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * _ = 1
          exact mul_inv_cancel₀ (Units.ne_zero _)
        obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (show (1 : F) ∈
          (I₀ * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ⊔ I₁ * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) by
          rw [hsum1]; exact FractionalIdeal.one_mem_one _)
        have hlt_one : ∀ {J : FractionalIdeal (𝓞 F)⁰ F}, J ≠ 0 → 0 < FractionalIdeal.count F v J → ∀ z ∈ J, v.valuation F z < 1 := by
          intro J hJ hcJ z hz; by_cases hz0 : z = 0; · simp [hz0]
          have hc := hcJ.trans_le (FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hz0) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hz))
          rw [valuation_eq_exp_neg_count v hz0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
        by_contra hlt
        have hc0' : 0 < FractionalIdeal.count F v (I₀ * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
          rw [FractionalIdeal.count_mul F v hI₀_ne (inv_ne_zero (Units.ne_zero _)),
            FractionalIdeal.count_inv]; omega
        have hc1' : 0 < FractionalIdeal.count F v (I₁ * ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
          rw [FractionalIdeal.count_mul F v hI₁_ne (inv_ne_zero (Units.ne_zero _)),
            FractionalIdeal.count_inv]; omega
        have h1lt := (Valuation.map_add _ x y).trans_lt (max_lt (hlt_one (mul_ne_zero hI₀_ne (inv_ne_zero (Units.ne_zero _))) hc0' x hx)
          (hlt_one (mul_ne_zero hI₁_ne (inv_ne_zero (Units.ne_zero _))) hc1' y hy))
        rw [hxy, map_one] at h1lt; exact lt_irrefl _ h1lt
      refine forall_congr' fun v ↦ ?_
      have hv1 : Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) =
          WithZero.exp (FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) - FractionalIdeal.count F v I₁) := by
        rw [(invCol_cuspRepToGL P 𝒜 v).2, hval_emb, valuation_eq_exp_neg_count v hc0, hcount_I₁]; congr 1; ring
      have hv0 : Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) =
          WithZero.exp (FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) - FractionalIdeal.count F v I₀) := by
        rw [(invCol_cuspRepToGL P 𝒜 v).1, map_mul, hvarpi, hval_emb, valuation_eq_exp_neg_count v ha0, ← WithZero.exp_add]; congr 1
      have hmax : max (Valued.v (invCol (cuspRepToGL P 𝒜) 0 v)) (Valued.v (invCol (cuspRepToGL P 𝒜) 1 v)) =
          WithZero.exp (FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) -
            min (FractionalIdeal.count F v I₀) (FractionalIdeal.count F v I₁)) := by
        rw [hv0, hv1]; rcases le_total (FractionalIdeal.count F v I₀) (FractionalIdeal.count F v I₁) with hle | hle
        · rw [max_eq_left (WithZero.exp_le_exp.mpr (by omega)), min_eq_left hle]
        · rw [max_eq_right (WithZero.exp_le_exp.mpr (by omega)), min_eq_right hle]
      have hcount_C : FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.count F v I₁ - min (FractionalIdeal.count F v I₀) (FractionalIdeal.count F v I₁) := by
        rw [cuspC_coe_eq, FractionalIdeal.count_mul F v hI₁_ne (inv_ne_zero (Units.ne_zero _)),
          FractionalIdeal.count_inv, hcount_B v]; ring
      rw [hmax, hv1, ← WithZero.exp_add, WithZero.exp_le_exp, hcount_C]; omega

end Lib.HilbertModularForms
