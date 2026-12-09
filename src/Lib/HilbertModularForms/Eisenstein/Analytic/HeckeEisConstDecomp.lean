module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashDecomp
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashedU0
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0VanishGtOne
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisModular
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Constant-term computation of `heckeEisAdelic` for `k ≥ 2` (`DK21 Thm 4.2(1)`)

Assembles `heckeEis_constTerm_gt_one_aux` from `exists_cuspRep_det_one`,
`exists_cuspSlashedU0_continuation`, `exists_cuspSlashedT0_continuation_gt_one`, and
`normConstTerm_heckeEisAdelic_eq_limit`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- First (`u = 0`) constant-term evaluation of `heckeEisAdelic` at `𝒜` for `k ≥ 2`
(`DK21` L894–940). -/
theorem heckeEis_constTerm_gt_one_aux (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    normConstTerm P k 𝔫 (heckeEisAdelic P k χ₁ χ₂) 𝒜 =
      deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) := by
  intro 𝔫 𝔣
  obtain ⟨𝒜', hcl, ha, hc, hdet, hβ, hδ, hconst⟩ := exists_cuspRep_det_one P k 𝔫 𝔫₂ 𝒜
  have hB_eq : cuspB P 𝒜' = cuspB P 𝒜 := Units.ext <| by simp [cuspB, ha, hc, hcl]
  have hC_eq : cuspC P 𝒜' = cuspC P 𝒜 := by simp [cuspC, hc, hcl, hB_eq]
  have hG_eq : cuspG P 𝔫₂ 𝒜' =
      ⟨𝔫₂.1 ⊔ cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
        have hbot : 𝔫₂.1 ⊔ cuspC P 𝒜 = ⊥ := by simpa [Ideal.zero_eq_bot] using h
        exact nonZeroDivisors.ne_zero 𝔫₂.2
          (by rw [Ideal.zero_eq_bot]; exact le_antisymm (le_sup_left.trans hbot.le) bot_le)⟩ :=
    Subtype.ext (by simp [cuspG, hC_eq])
  have hβ' : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F) := by rwa [hcl, hB_eq, hG_eq]
  have hδ' : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F) := by rwa [hB_eq, hG_eq]
  obtain ⟨U0, hU0_diff, hU0_eq, hU0_zero⟩ :=
    exists_cuspSlashedU0_continuation P (by omega) χ₁ χ₂ hsgn hprim 𝒜'
  have hU0_cont : ContinuousAt U0 0 :=
    (hU0_diff.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).continuousAt
  obtain ⟨T0, hT0_diff, hT0_cont, hT0_eq, hT0_zero⟩ :=
    exists_cuspSlashedT0_continuation_gt_one P hk χ₁ χ₂ hsgn hprim hnotex 𝒜' hdet hβ' hδ'
  have hlim := normConstTerm_heckeEisAdelic_eq_limit P (by omega) χ₁ χ₂ hsgn hprim hnotex
    𝒜' hdet hβ' hδ' ⟨U0, hU0_diff.mono Set.sdiff_subset, hU0_cont, hU0_eq, rfl⟩
    ⟨T0, hT0_diff, hT0_cont, hT0_eq, hT0_zero⟩
  have hnf_ne : normFactor P k 𝒜'.cl ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t 𝒜'.cl))))) _).ne'
  have hB_pos : (0 : ℝ) <
      ((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (cuspB P 𝒜'))))
  have hpow_mul :
      ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (k : ℝ) : ℝ) : ℂ) *
        ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(k : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hB_pos, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  have hdelta_eq : deltaCInfty P 𝔫₂ 𝔫 𝒜' = deltaCInfty P 𝔫₂ 𝔫 𝒜 := by
    dsimp only [deltaCInfty, 𝔫]
    rw [cInftySet_iff_dvd_cuspC, cInftySet_iff_dvd_cuspC, hC_eq]
  have heis_eq : eisPVal P k χ₁ χ₂ 𝒜' ∅ (primesDivNotDiv 𝔫 𝔣) =
      eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) := by
    simp only [eisPVal, ha, hc, hcl, hB_eq]
  rw [← hconst (heckeEisAdelic P k χ₁ χ₂)
    (heckeEisAdelic_mem_ModularForms P (by omega) χ₁ χ₂ hsgn hprim hnotex), hlim, add_zero, hU0_zero]
  dsimp only [𝔫, 𝔣]
  rw [hdelta_eq, heis_eq]
  calc deltaCInfty P 𝔫₂ (𝔫₁ * 𝔫₂) 𝒜 *
          eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv (𝔫₁ * 𝔫₂)
            (finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹))) *
          (normFactor P k 𝒜'.cl)⁻¹ *
          ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (k : ℝ) : ℝ) : ℂ) *
          normFactor P k 𝒜'.cl *
          ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (-(k : ℝ)) : ℝ) : ℂ)
      = deltaCInfty P 𝔫₂ (𝔫₁ * 𝔫₂) 𝒜 *
          eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv (𝔫₁ * 𝔫₂)
            (finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹))) *
          ((normFactor P k 𝒜'.cl)⁻¹ * normFactor P k 𝒜'.cl) *
          (((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
              (k : ℝ) : ℝ) : ℂ) *
            ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
              (-(k : ℝ)) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hnf_ne, hpow_mul, mul_one, mul_one]

end Lib.HilbertModularForms
