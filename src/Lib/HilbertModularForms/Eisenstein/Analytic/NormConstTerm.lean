module

public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
import Lib.HilbertModularForms.Eisenstein.ModifiedW
import Mathlib.Tactic.TypeStar

/-!
# Linearity, level-independence of `normConstTerm`, and `levelRaise` multiplicativity

Establishes `normConstTerm_level_independent`, `normConstTerm_add`, `normConstTerm_smul`,
`normConstTerm_sum`, `levelRaise_one`, and `levelRaise_mul`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem normConstTerm_level_independent (P : PolarizationData F) {k : ℤ}
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h : 𝔫₁.1 ∣ 𝔫₂.1) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫₁)) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫₂ f 𝒜 = normConstTerm P k 𝔫₁ f 𝒜 := by
  obtain ⟨M₁, hM₁, _⟩ := cuspPeriodIdeal_spec 𝔫₁ (cuspRepToGL P 𝒜)
  obtain ⟨M₂, hM₂, _⟩ := cuspPeriodIdeal_spec 𝔫₂ (cuspRepToGL P 𝒜)
  let I₃ := FractionalIdeal.mk0 F (M₁ * M₂)
  have hle₁ : (I₃ : FractionalIdeal (𝓞 F)⁰ F) ≤ cuspPeriodIdeal 𝔫₁ (cuspRepToGL P 𝒜) := by
    rw [hM₁, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr Ideal.mul_le_left
  have hle₂ : (I₃ : FractionalIdeal (𝓞 F)⁰ F) ≤ cuspPeriodIdeal 𝔫₂ (cuspRepToGL P 𝒜) := by
    rw [hM₂, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr Ideal.mul_le_right
  have hf₂ := ModularForms_antitone k (K1_antitone_of_dvd h) hf
  rw [normConstTerm, normConstTerm,
    ← fourierCoeff_zero_eq_of_le hle₂ (hf.1.2 _) (isPeriodic_at_cusp hf₂ _),
    fourierCoeff_zero_eq_of_le hle₁ (hf.1.2 _) (isPeriodic_at_cusp hf _)]

theorem normConstTerm_add (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f g : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (hg : g ∈ ModularForms k (K1 𝔫))
    (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 (f + g) 𝒜 = normConstTerm P k 𝔫 f 𝒜 + normConstTerm P k 𝔫 g 𝒜 := by
  simp only [normConstTerm]
  rw [show (fun z ↦ (f + g) z (cuspRepToGL P 𝒜)) = (fun z ↦ f z _) + (fun z ↦ g z _) from rfl,
    fourierCoeff_add _ (hf.1.2 _) (hg.1.2 _) 0]
  ring

theorem normConstTerm_smul (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (c : ℂ)
    {f : AdelicFn F} (_hf : f ∈ ModularForms k (K1 𝔫)) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 (c • f) 𝒜 = c * normConstTerm P k 𝔫 f 𝒜 := by
  simp only [normConstTerm]
  rw [show (fun z ↦ (c • f) z (cuspRepToGL P 𝒜)) = c • (fun z ↦ f z _) from rfl, fourierCoeff_smul]
  ring

theorem normConstTerm_sum {ι : Type*} (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (s : Finset ι) (f : ι → AdelicFn F) (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 𝔫))
    (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 (∑ i ∈ s, f i) 𝒜 = ∑ i ∈ s, normConstTerm P k 𝔫 (f i) 𝒜 := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, normConstTerm,
      show (fun z ↦ (0 : AdelicFn F) z (cuspRepToGL P 𝒜)) = 0 from rfl, fourierCoeff_zero]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      normConstTerm_add P (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem levelRaise_one {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (1 : (Ideal (𝓞 F))⁰) f = f := by
  let P := Classical.arbitrary (PolarizationData F)
  refine qExp_injOn P k 𝔫 (by simpa using levelRaise_mem (𝔮 := 1) hf) hf ?_
  rw [qExp_levelRaise P hf]
  ext 𝔞 <;> simp [levelRaiseQ, QExpansion.coeff, QExpansion.const]

theorem levelRaise_mul {k : ℤ} {𝔫 𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (𝔪₁ * 𝔪₂) f = levelRaise k 𝔪₂ (levelRaise k 𝔪₁ f) := by
  let P := Classical.arbitrary (PolarizationData F)
  refine qExp_injOn P k (𝔫 * (𝔪₁ * 𝔪₂)) (levelRaise_mem hf)
    (by rw [← mul_assoc]; exact levelRaise_mem (levelRaise_mem hf)) ?_
  rw [qExp_levelRaise P hf, qExp_levelRaise P (levelRaise_mem hf), qExp_levelRaise P hf]
  ext 𝔞
  · simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
    by_cases h2 : 𝔪₂.1 ∣ 𝔞.1
    · have ha2 := idealDiv_spec h2
      have h12 : (𝔪₁ * 𝔪₂).1 ∣ 𝔞.1 ↔ 𝔪₁.1 ∣ (idealDiv 𝔞 𝔪₂).1 := by
        conv_lhs => rw [congrArg Subtype.val ha2, Submonoid.coe_mul, Submonoid.coe_mul, mul_comm 𝔪₁.1]
        exact mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔪₂.2)
      simp only [h2, ↓reduceIte]
      by_cases h1 : (𝔪₁ * 𝔪₂).1 ∣ 𝔞.1
      · have h1' : 𝔪₁.1 ∣ (idealDiv 𝔞 𝔪₂).1 := h12.mp h1
        simp only [h1, h1', ↓reduceIte]
        refine congrArg (qExp P k f).1 (Subtype.ext (mul_left_cancel₀
          (nonZeroDivisors.ne_zero (𝔪₁ * 𝔪₂).2) ?_))
        calc (𝔪₁ * 𝔪₂).1 * (idealDiv 𝔞 (𝔪₁ * 𝔪₂)).1 = 𝔞.1 :=
              congrArg Subtype.val (idealDiv_spec h1).symm
          _ = 𝔪₂.1 * (idealDiv 𝔞 𝔪₂).1 := congrArg Subtype.val ha2
          _ = 𝔪₂.1 * (𝔪₁.1 * (idealDiv (idealDiv 𝔞 𝔪₂) 𝔪₁).1) := by
              rw [congrArg Subtype.val (idealDiv_spec h1'), Submonoid.coe_mul]
          _ = (𝔪₁ * 𝔪₂).1 * (idealDiv (idealDiv 𝔞 𝔪₂) 𝔪₁).1 := by
              rw [Submonoid.coe_mul]; ring
      · simp only [h1, mt h12.mpr h1, ↓reduceIte]
    · have h12 : ¬ (𝔪₁.1 * 𝔪₂.1) ∣ 𝔞.1 := fun h ↦ h2 ((dvd_mul_left 𝔪₂.1 𝔪₁.1).trans h)
      simp [h2, h12]
  · simp [levelRaiseQ, QExpansion.const, mul_assoc, mul_comm (NarrowClassGroup.mk0 𝔪₁)]

end Lib.HilbertModularForms
