module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashDecomp
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashedU0
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0EvalEqOne
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisModular
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Constant-term computation of `heckeEisAdelic` at weight `k = 1` (`DK21 Thm 4.2(2)`)

Assembles `heckeEis_constTerm_eq_one_aux` from `exists_cuspRep_det_one`,
`exists_cuspSlashedU0_continuation`, `exists_cuspSlashedT0_continuation_eq_one`, and
`normConstTerm_heckeEisAdelic_eq_limit`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem cuspB_congr (P : PolarizationData F) {𝒜' 𝒜 : CuspRep F}
    (hcl : 𝒜'.cl = 𝒜.cl) (ha : 𝒜'.a = 𝒜.a) (hc : 𝒜'.c = 𝒜.c) :
    cuspB P 𝒜' = cuspB P 𝒜 :=
  Units.ext (by simp [cuspB, ha, hc, hcl])

omit [NumberField.IsTotallyReal F] in
private theorem cuspC_congr (P : PolarizationData F) {𝒜' 𝒜 : CuspRep F}
    (hcl : 𝒜'.cl = 𝒜.cl) (ha : 𝒜'.a = 𝒜.a) (hc : 𝒜'.c = 𝒜.c) :
    cuspC P 𝒜' = cuspC P 𝒜 := by
  simp only [cuspC, hc, hcl, cuspB_congr P hcl ha hc]

omit [NumberField.IsTotallyReal F] in
private theorem invCol_cuspRepToGL_congr (P : PolarizationData F) {𝒜' 𝒜 : CuspRep F}
    (hcl : 𝒜'.cl = 𝒜.cl) (ha : 𝒜'.a = 𝒜.a) (hc : 𝒜'.c = 𝒜.c) (i : Fin 2)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    invCol (cuspRepToGL P 𝒜') i v = invCol (cuspRepToGL P 𝒜) i v := by
  rcases i with ⟨_ | _ | _, hi⟩
  · change invCol (cuspRepToGL P 𝒜') 0 v = invCol (cuspRepToGL P 𝒜) 0 v
    rw [(invCol_cuspRepToGL P 𝒜' v).1, (invCol_cuspRepToGL P 𝒜 v).1, hcl, ha]
  · change invCol (cuspRepToGL P 𝒜') 1 v = invCol (cuspRepToGL P 𝒜) 1 v
    rw [(invCol_cuspRepToGL P 𝒜' v).2, (invCol_cuspRepToGL P 𝒜 v).2, hc]
  · omega

omit [NumberField.IsTotallyReal F] in
private theorem mem_cInftySet_congr (P : PolarizationData F) (𝔞 𝔫 : (Ideal (𝓞 F))⁰)
    {𝒜' 𝒜 : CuspRep F} (hcl : 𝒜'.cl = 𝒜.cl) (ha : 𝒜'.a = 𝒜.a) (hc : 𝒜'.c = 𝒜.c) :
    𝒜'.toCusp P 𝔫 ∈ CInftySet 𝔞 𝔫 ↔ 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔞 𝔫 := by
  change cuspInftyPred 𝔞 𝔫 (cuspRepToGL P 𝒜') ↔ cuspInftyPred 𝔞 𝔫 (cuspRepToGL P 𝒜)
  simp only [cuspInftyPred, invCol_cuspRepToGL_congr P hcl ha hc]

omit [NumberField.IsTotallyReal F] in
private theorem mem_c0Set_congr (P : PolarizationData F) (𝔞 𝔫 : (Ideal (𝓞 F))⁰)
    {𝒜' 𝒜 : CuspRep F} (hcl : 𝒜'.cl = 𝒜.cl) (ha : 𝒜'.a = 𝒜.a) (hc : 𝒜'.c = 𝒜.c) :
    𝒜'.toCusp P 𝔫 ∈ C0Set 𝔞 𝔫 ↔ 𝒜.toCusp P 𝔫 ∈ C0Set 𝔞 𝔫 := by
  change cuspZeroPred 𝔞 𝔫 (cuspRepToGL P 𝒜') ↔ cuspZeroPred 𝔞 𝔫 (cuspRepToGL P 𝒜)
  simp only [cuspZeroPred, invCol_cuspRepToGL_congr P hcl ha hc]

private theorem deltaC0_mul_eisPVal_eq (P : PolarizationData F) {k : ℤ}
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hprim : IsFinitePrimitive χ₂)
    (hcop : IsCoprime 𝔫₁.1 𝔫₂.1) (𝒜 : CuspRep F)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    deltaC0 P 𝔫₁ (𝔫₁ * 𝔫₂) 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 S T = eisPVal P k χ₁ χ₂ 𝒜 S T := by
  classical
  by_cases h0 : 𝒜.toCusp P (𝔫₁ * 𝔫₂) ∈ C0Set 𝔫₁ (𝔫₁ * 𝔫₂)
  · simp [deltaC0, h0]
  · simp only [deltaC0, h0, ↓reduceIte, zero_mul]
    have h0' : ¬ cuspZeroPred 𝔫₁ (𝔫₁ * 𝔫₂) (cuspRepToGL P 𝒜) := h0
    simp only [cuspZeroPred, not_forall, not_le] at h0'
    obtain ⟨v, hv1, _, hvlt⟩ := h0'
    have h𝔫₁_ne : 𝔫₁ ≠ 1 := fun h ↦ by
      have hvtop : v.asIdeal ∣ (⊤ : Ideal (𝓞 F)) := by
        simpa [h, Ideal.one_eq_top] using hv1
      exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hvtop))
    have hv2 : ¬ v.asIdeal ∣ 𝔫₂.1 := fun hv2' ↦ by
      have hsup : 𝔫₁.1 ⊔ 𝔫₂.1 = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
      have hle : ⊤ ≤ v.asIdeal := hsup ▸ sup_le (Ideal.le_of_dvd hv1) (Ideal.le_of_dvd hv2')
      exact v.isPrime.ne_top (top_le_iff.mp hle)
    have heval : evalSignedChar χ₁ (-𝒜.c)
        (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ *
          (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) = 0 := by
      by_cases hc0 : 𝒜.c = 0
      · simp [evalSignedChar, hc0, h𝔫₁_ne]
      · have hnegc0 : -𝒜.c ≠ 0 := neg_ne_zero.mpr hc0
        have hvc : v.asIdeal ∣ cuspC P 𝒜 := (cuspC_dvd_iff_val_lt P 𝒜 hc0 v).mpr hvlt
        have hC_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
          have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
          rw [cuspC_coe_eq] at hJ0
          simp [hc0, Units.ne_zero] at hJ0
        have h𝔟₀ : finiteConductor0 χ₂ = 𝔫₂ := Subtype.ext hprim
        let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
          toPrincipalIdeal (𝓞 F) F (Units.mk0 (-𝒜.c) hnegc0) *
            (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ *
              (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹)
        have hJ_val : (J : FractionalIdeal (𝓞 F)⁰ F) =
            (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
              ((FractionalIdeal.mk0 F 𝔫₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹ :
                FractionalIdeal (𝓞 F)⁰ F) := by
          simp only [J, Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
            Units.val_mk0, spanSingleton_neg_eq, cuspC_coe_eq, h𝔟₀]
          ring
        have hJ_not : J ∉ idealsPrimeTo (narrowRayModulus 𝔫₁) := fun hmem ↦ by
          have hcnt0 := (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem) v
            ((Modulus.mem_support_iff (narrowRayModulus 𝔫₁) v).mpr hv1)
          rw [hJ_val, FractionalIdeal.coe_mk0,
            FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr hC_ne)
              (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr
                (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₂.2))),
            FractionalIdeal.count_inv] at hcnt0
          have hc_pos : 0 < FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) :=
            lt_of_le_of_ne (FractionalIdeal.count_coeIdeal_nonneg F v (cuspC P 𝒜))
              (Ne.symm (mt (FractionalIdeal.count_coeIdeal_eq_zero_iff hC_ne).mp (not_not.mpr hvc)))
          have hn2_zero : FractionalIdeal.count F v (𝔫₂.1 : FractionalIdeal (𝓞 F)⁰ F) = 0 :=
            (FractionalIdeal.count_coeIdeal_eq_zero_iff
              (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₂.2)).mpr hv2
          omega
        have hchar0 : charOnFracIdeal χ₁ J = 0 := by
          simp only [charOnFracIdeal, hJ_not, ↓reduceDIte]
        simp only [evalSignedChar, hnegc0, ↓reduceDIte]
        change _ * charOnFracIdeal χ₁ J = 0
        rw [hchar0, mul_zero]
    symm
    simp only [eisPVal]
    rw [heval]
    ring

/-- Full (`u = 0` plus `u ≠ 0, t = 0`) constant-term evaluation of `heckeEisAdelic` at `k = 1`
(`DK21` L942–998). -/
theorem heckeEis_constTerm_eq_one_aux (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign 1 χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (hcop : IsCoprime 𝔫₁.1 𝔫₂.1) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    normConstTerm P 1 𝔫 (heckeEisAdelic P 1 χ₁ χ₂) 𝒜 =
      deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔫₂ 𝔫 𝒜 *
        eisPVal P 1 χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) +
      deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
        eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
        ∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
  intro 𝔫 𝔞₀ 𝔞₁ 𝔣
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (1 : ℤ) = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F) := fun ⟨_, h12, _⟩ ↦ by norm_num at h12
  obtain ⟨𝒜', hcl, ha, hc, hdet, hβ, hδ, hnc⟩ := exists_cuspRep_det_one P 1 𝔫 𝔫₂ 𝒜
  have hB : cuspB P 𝒜' = cuspB P 𝒜 := cuspB_congr P hcl ha hc
  have hC : cuspC P 𝒜' = cuspC P 𝒜 := cuspC_congr P hcl ha hc
  have hG : cuspG P 𝔫₂ 𝒜' =
      ⟨𝔫₂.1 ⊔ cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
        have hbot : 𝔫₂.1 ⊔ cuspC P 𝒜 = ⊥ := by simpa [Ideal.zero_eq_bot] using h
        exact nonZeroDivisors.ne_zero 𝔫₂.2
          (by rw [Ideal.zero_eq_bot]; exact le_antisymm (le_sup_left.trans hbot.le) bot_le)⟩ :=
    Subtype.ext (by simp [cuspG, hC])
  have hβ' : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [hcl, hB, hG]
  have hδ' : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [hB, hG]
  obtain ⟨U0, hU0_diff, hU0_eq, hU0_0⟩ :=
    exists_cuspSlashedU0_continuation P le_rfl χ₁ χ₂ hsgn hprim 𝒜'
  have hU0_cont : ContinuousAt U0 0 :=
    (hU0_diff.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show -(1 / 4 : ℝ) < (0 : ℂ).re by norm_num))).continuousAt
  obtain ⟨T0, hT0_diff, hT0_cont, hT0_eq, hT0_0⟩ :=
    exists_cuspSlashedT0_continuation_eq_one P χ₁ χ₂ hsgn hprim hcop 𝒜' hdet hβ' hδ'
  have hlim := normConstTerm_heckeEisAdelic_eq_limit P le_rfl χ₁ χ₂ hsgn hprim hnotex
    𝒜' hdet hβ' hδ'
    ⟨U0, hU0_diff.mono Set.sdiff_subset, hU0_cont, hU0_eq, rfl⟩
    ⟨T0, by simpa using hT0_diff, hT0_cont, by simpa using hT0_eq, hT0_0⟩
  have hmem : heckeEisAdelic P 1 χ₁ χ₂ ∈ ModularForms 1 (K1 𝔫) :=
    heckeEisAdelic_mem_ModularForms P le_rfl χ₁ χ₂ hsgn hprim hnotex
  rw [← hnc _ hmem, hlim, hU0_0]
  have hnf_ne : normFactor P 1 𝒜'.cl ≠ 0 := by
    simp only [normFactor, Complex.ofReal_ne_zero]
    have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
    exact (Real.rpow_pos_of_pos ht_pos _).ne'
  have hB_pos : (0 : ℝ) < (FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hB_ne : ((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≠ 0 :=
    hB_pos.ne'
  have hrpow1 : ((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
      ((1 : ℤ) : ℝ) = ((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    rw [Int.cast_one, Real.rpow_one]
  have hrpow_neg1 : ((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
      (-(1 : ℤ) : ℝ) = (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ))⁻¹ := by
    rw [Int.cast_one, Real.rpow_neg_one]
  rw [hrpow1, hrpow_neg1, Complex.ofReal_inv]
  have hBC_ne : (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hB_ne
  have hcancel :
      (deltaCInfty P 𝔫₂ 𝔫 𝒜' * eisPVal P 1 χ₁ χ₂ 𝒜' ∅ (primesDivNotDiv 𝔫 𝔣) *
          (normFactor P 1 𝒜'.cl)⁻¹ *
          (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) +
        deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' *
          eisPVal P 1 χ₂ χ₁ 𝒜' (JSetCompl P 𝔫 𝔞₁ 𝒜') ∅ *
          (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
          (normFactor P 1 𝒜'.cl)⁻¹ *
          (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)) *
        normFactor P 1 𝒜'.cl *
        (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)⁻¹ =
      deltaCInfty P 𝔫₂ 𝔫 𝒜' * eisPVal P 1 χ₁ χ₂ 𝒜' ∅ (primesDivNotDiv 𝔫 𝔣) +
        deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' *
          eisPVal P 1 χ₂ χ₁ 𝒜' (JSetCompl P 𝔫 𝔞₁ 𝒜') ∅ *
          (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) := by
    field_simp [hnf_ne, hBC_ne]
  rw [hcancel]
  have hd_inf : ∀ 𝔞, deltaCInfty P 𝔞 𝔫 𝒜' = deltaCInfty P 𝔞 𝔫 𝒜 := fun 𝔞 ↦ by
    simp only [deltaCInfty]
    split_ifs <;> first
      | rfl
      | exact absurd ((mem_cInftySet_congr P 𝔞 𝔫 hcl ha hc).mp ‹_›) ‹_›
      | exact absurd ((mem_cInftySet_congr P 𝔞 𝔫 hcl ha hc).mpr ‹_›) ‹_›
  have hd_0 : ∀ 𝔞, deltaC0 P 𝔞 𝔫 𝒜' = deltaC0 P 𝔞 𝔫 𝒜 := fun 𝔞 ↦ by
    simp only [deltaC0]
    split_ifs <;> first
      | rfl
      | exact absurd ((mem_c0Set_congr P 𝔞 𝔫 hcl ha hc).mp ‹_›) ‹_›
      | exact absurd ((mem_c0Set_congr P 𝔞 𝔫 hcl ha hc).mpr ‹_›) ‹_›
  have hJS : JSet P 𝔫 𝔞₁ 𝒜' = JSet P 𝔫 𝔞₁ 𝒜 := by
    ext v; simp only [JSet, Finset.mem_filter, mem_c0Set_congr P (primeIdeal0 v) 𝔫 hcl ha hc]
  have hJSc : JSetCompl P 𝔫 𝔞₁ 𝒜' = JSetCompl P 𝔫 𝔞₁ 𝒜 := by
    ext v; simp only [JSetCompl, Finset.mem_filter, mem_cInftySet_congr P (primeIdeal0 v) 𝔫 hcl ha hc]
  have heis1 : eisPVal P 1 χ₁ χ₂ 𝒜' ∅ (primesDivNotDiv 𝔫 𝔣) =
      eisPVal P 1 χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) := by
    simp only [eisPVal, hcl, ha, hc, hB]
  have heis2 : eisPVal P 1 χ₂ χ₁ 𝒜' (JSetCompl P 𝔫 𝔞₁ 𝒜') ∅ =
      eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ := by
    simp only [eisPVal, hcl, ha, hc, hB, hJSc]
  rw [hd_inf 𝔫₂, hd_inf 𝔞₀, hd_0 𝔫₂, hJS, heis1, heis2]
  conv_lhs => rw [← deltaC0_mul_eisPVal_eq P χ₁ χ₂ hprim hcop 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣)]
  dsimp only [𝔫]
  ring

end Lib.HilbertModularForms
