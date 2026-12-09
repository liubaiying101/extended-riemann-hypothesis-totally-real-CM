module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisConstDecomp
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisConstEqOne

/-!
# Constant terms of primitive-right Hilbert Eisenstein series (`DK21 Thm 4.2`)

Discharges `constTerm_gt_one` (`DK21 Theorem 4.2(1)`) and `constTerm_eq_one`
(`DK21 Theorem 4.2(2)`) by combining `heckeEisAdelic_eq_eisensteinSeries` with
`heckeEis_constTerm_gt_one_aux` and `heckeEis_constTerm_eq_one_aux`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- DK21 Theorem 4.2(1) (`k ≥ 2`, `χ₂` finitely primitive of conductor `𝔫₂`). -/
theorem constTerm_gt_one (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    normConstTerm P k 𝔫 (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂) 𝒜 =
      deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) := by
  rw [← heckeEisAdelic_eq_eisensteinSeries P (by omega) χ₁ χ₂ hsgn hprim hnotex]
  exact heckeEis_constTerm_gt_one_aux P hk χ₁ χ₂ hsgn hprim hnotex 𝒜

/-- DK21 Theorem 4.2(2) (`k = 1`, `χ₂` finitely primitive, `gcd(𝔫₁, 𝔫₂) = 1`). -/
theorem constTerm_eq_one (P : PolarizationData F) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign 1 χ₁ χ₂) (hprim : IsFinitePrimitive χ₂)
    (hcop : IsCoprime 𝔫₁.1 𝔫₂.1) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    normConstTerm P 1 𝔫 (eisensteinSeries P 1 𝔫₁ 𝔫₂ χ₁ χ₂) 𝒜 =
      deltaC0 P 𝔫₁ 𝔫 𝒜 * deltaCInfty P 𝔫₂ 𝔫 𝒜 *
        eisPVal P 1 χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) +
      deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
        eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
        ∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (1 : ℤ) = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F) := fun ⟨_, h, _⟩ ↦ by norm_num at h
  rw [← heckeEisAdelic_eq_eisensteinSeries P le_rfl χ₁ χ₂ hsgn hprim hnotex]
  exact heckeEis_constTerm_eq_one_aux P χ₁ χ₂ hsgn hprim hcop 𝒜

end Lib.HilbertModularForms
