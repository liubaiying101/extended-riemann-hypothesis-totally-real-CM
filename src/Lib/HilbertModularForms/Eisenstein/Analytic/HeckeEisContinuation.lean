module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisFourierEval
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisNonconstEval
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerContinuation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Assembly of the analytic continuation `exists_heckeEis_continuation`

Combines `exists_heckeEisRawS_const_continuation`, `heckeEisRawSNonconst_at_zero`, and
`differentiableOn_partialEisNonconstCont` to continue `heckeEisRawS` to `heckeEisComp` at `s = 0`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma differentiableOn_finsum {ι : Type*} [Finite ι] {f : ι → ℂ → ℂ} {s : Set ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun z ↦ ∑ᶠ i, f i z) s := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simp_rw [finsum_eq_sum_of_fintype]
  exact DifferentiableOn.fun_sum fun i _ ↦ hf i

private lemma differentiableOn_heckeEisRawSNonconst (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    DifferentiableOn ℂ (heckeEisRawSNonconst P k χ₁ χ₂ cl z) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  unfold heckeEisRawSNonconst
  have ht_ne : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
    exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))
  have hpre : DifferentiableOn ℂ (fun s : ℂ ↦ heckeEisConst P k 𝔫₁ 𝔫₂ cl *
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
      rayCharGaussSum χ₂) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    (((differentiable_id.neg.const_cpow (Or.inl ht_ne)).const_mul _).mul_const _).differentiableOn
  refine hpre.mul (differentiableOn_finsum fun c ↦ ?_)
  let 𝔯 := wideClassRep c
  have hr_ne : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
    exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero 𝔯)
  have hr_diff : DifferentiableOn ℂ (fun s : ℂ ↦
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
        ((k : ℂ) + 2 * s))) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    (((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).const_cpow (Or.inl hr_ne)).differentiableOn
  refine hr_diff.mul ?_
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
  let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  have hJ₁_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show J₁ = 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) from rfl, Units.val_mul,
      FractionalIdeal.coe_mk0]
    simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := (𝔫₁ * 𝔫₂).1))
      (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
  have hJ₂_le : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
      rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
    have h2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [← FractionalIdeal.coe_mk0, ← Units.val_mul] using mul_le_mul_of_nonneg_left
        (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1))
        (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    simpa [J₂, I₂, Units.val_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1.trans h2)
        (FractionalIdeal.zero_le (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)))
      (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
  have _ : Finite (fracQuot 𝔯 J₁) := finite_fracQuot hJ₁_le
  have _ : Finite (fracQuot I₂ J₂) := finite_fracQuot hJ₂_le
  have hI₂_prod : I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = J₂ := by
    dsimp [I₂, J₂]
    rw [show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) =
      FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from Units.ext (by simp [FractionalIdeal.coe_mk0])]
    calc periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 *
          (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂)
        = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
            FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by ac_rfl
      _ = periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by simp
  refine differentiableOn_finsum fun q₁ ↦ differentiableOn_finsum fun q₂ ↦
    DifferentiableOn.const_mul ?_ _
  refine differentiableOn_partialEisNonconstCont hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k)
    (fun _ h ↦ h.2) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_) z
  · have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
    rw [mul_comm (((ε : 𝓞 F) : F) - 1)]
    exact (Units.val_mul 𝔯 (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))).symm ▸
      FractionalIdeal.mul_mem_mul (Quotient.out q₁).2 hε1
  · have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
    rw [mul_comm (((ε : 𝓞 F) : F) - 1)]
    exact (congrArg (fun X : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
        fracQuotRep q₂ * (((ε : 𝓞 F) : F) - 1) ∈ (X : FractionalIdeal (𝓞 F)⁰ F))
      hI₂_prod).mp ((Units.val_mul I₂ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))).symm ▸
        FractionalIdeal.mul_mem_mul (Quotient.out q₂).2 hε1)

/-- Analytic continuation of `heckeEisRawS` to `s = 0` equals `heckeEisComp` when `χ₂` is finitely
primitive (`Shimura 1978 Prop 3.4`, `DK21 §4`). -/
theorem exists_heckeEis_continuation (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    ∃ G : NarrowClassGroup F → HilbertHalfSpace F → ℂ → ℂ,
      (∀ cl z, DifferentiableOn ℂ (G cl z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ cl z, ContinuousAt (G cl z) 0) ∧
      (∀ cl z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → G cl z s = heckeEisRawS P k χ₁ χ₂ cl z s) ∧
      (∀ cl z, G cl z 0 = heckeEisComp P k χ₁ χ₂ cl z) := by
  obtain ⟨G₀, hG₀_diff, hG₀_cont, hG₀_eq, hG₀_zero⟩ :=
    exists_heckeEisRawS_const_continuation P hk χ₁ χ₂ hsgn hprim hnotex
  refine ⟨fun cl z s ↦ G₀ cl z s + heckeEisRawSNonconst P k χ₁ χ₂ cl z s, ?_, ?_, hG₀_eq, ?_⟩
  · intro cl z
    exact (hG₀_diff cl z).add
      ((differentiableOn_heckeEisRawSNonconst P hk χ₁ χ₂ cl z).mono Set.sdiff_subset)
  · intro cl z
    have hopen : IsOpen {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h0mem : (0 : ℂ) ∈ {s : ℂ | -(1 / 4 : ℝ) < s.re} := by norm_num
    have hcont : ContinuousAt (heckeEisRawSNonconst P k χ₁ χ₂ cl z) 0 :=
      ((differentiableOn_heckeEisRawSNonconst P hk χ₁ χ₂ cl z).differentiableAt
        (hopen.mem_nhds h0mem)).continuousAt
    exact (hG₀_cont cl z).add hcont
  · intro cl z
    dsimp only
    rw [hG₀_zero cl z, heckeEisRawSNonconst_at_zero P hk χ₁ χ₂ hsgn hprim cl z, ← mul_add]
    rfl

end Lib.HilbertModularForms
