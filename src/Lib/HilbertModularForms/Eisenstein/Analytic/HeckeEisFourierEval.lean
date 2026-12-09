module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisConstContT0Rewrite
public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisConstContU0
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisConstContT0
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra

/-!
# Assembly of `exists_heckeEisRawS_const_continuation` and re-export of `heckeEisRawSNonconst_at_zero`

Combines `exists_heckeEisRawS_u0_continuation`, `exists_heckeEisRawS_t0_continuation`, and
`partialEis_eq_orbitZeta_add_nonconst` to produce `G₀` continuing the `t = 0` part of `heckeEisRawS`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Analytic continuation of the `t = 0` (`u = 0` plus `u ≠ 0, t = 0`) part of `heckeEisRawS`
to `s = 0`, evaluating to `(normFactor P k cl)⁻¹ * heckeEisAtInftyConst`. -/
theorem exists_heckeEisRawS_const_continuation (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    ∃ G₀ : NarrowClassGroup F → HilbertHalfSpace F → ℂ → ℂ,
      (∀ cl z, DifferentiableOn ℂ (G₀ cl z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ cl z, ContinuousAt (G₀ cl z) 0) ∧
      (∀ cl z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) →
        G₀ cl z s + heckeEisRawSNonconst P k χ₁ χ₂ cl z s = heckeEisRawS P k χ₁ χ₂ cl z s) ∧
      (∀ cl z, G₀ cl z 0 = (normFactor P k cl)⁻¹ * heckeEisAtInftyConst P k χ₁ χ₂ cl) := by
  classical
  choose U0 hU0_diff hU0_eq hU0_at0 using fun cl ↦
    exists_heckeEisRawS_u0_continuation P hk χ₁ χ₂ hsgn hprim cl
  choose T0 hT0_diff hT0_cont hT0_eq hT0_at0 using fun cl ↦
    exists_heckeEisRawS_t0_continuation P hk χ₁ χ₂ hsgn hprim hnotex cl
  refine ⟨fun cl z s ↦ U0 cl s + T0 cl z s, ?_, ?_, ?_, ?_⟩
  · intro cl z
    exact ((hU0_diff cl).mono Set.sdiff_subset).add (hT0_diff cl z)
  · intro cl z
    have hU0_cont : ContinuousAt (U0 cl) 0 := by
      have hopen : IsOpen {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hmem : (0 : ℂ) ∈ {s : ℂ | -(1 / 4 : ℝ) < s.re} := by norm_num
      exact ((hU0_diff cl).differentiableAt (hopen.mem_nhds hmem)).continuousAt
    exact hU0_cont.add (hT0_cont cl z)
  · intro cl z s hs hks
    dsimp only
    rw [hU0_eq cl s hs hks, hT0_eq cl z s hs hks]
    simp only [heckeEisRawSU0, heckeEisRawST0, heckeEisRawSNonconst, heckeEisRawS, heckeEisClassSum]
    set U := eisUnits (𝔫₁ * 𝔫₂) k
    have hU_fin : U.FiniteIndex := eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k
    have hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun _ hε ↦ hε.2
    have hmk_le : ∀ 𝔞 : (Ideal (𝓞 F))⁰, (FractionalIdeal.mk0 F 𝔞 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
      fun 𝔞 ↦ FractionalIdeal.coeIdeal_le_one
    have hmk_mul : FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) =
        FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ := Units.ext (by simp)
    rw [← mul_add, ← mul_add, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
      ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    congr 1; refine finsum_congr fun c ↦ ?_
    set 𝔯 := wideClassRep c
    set J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
    set I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
    set J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
    have hJ₁_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [J₁] using mul_le_mul_of_nonneg_left (hmk_le (𝔫₁ * 𝔫₂)) (FractionalIdeal.zero_le _)
    have hJ₂_le : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1_le : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
        have h := mul_le_mul_of_nonneg_right (hmk_le 𝔫₂)
          (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
        rwa [one_mul, mul_inv_cancel₀ (Units.ne_zero _), ← Units.val_inv_eq_inv_val] at h
      have h12 : (FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) ≤
          ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := (hmk_le 𝔫₁).trans h1_le
      simpa [J₂, I₂, Units.val_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h12 (FractionalIdeal.zero_le (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)))
        (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
    have _ : Finite (fracQuot 𝔯 J₁) := finite_fracQuot hJ₁_le
    have _ : Finite (fracQuot I₂ J₂) := finite_fracQuot hJ₂_le
    rw [← mul_add, ← mul_add, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
      ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    congr 1; refine finsum_congr fun q₁ ↦ ?_
    rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
      ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    refine finsum_congr fun q₂ ↦ ?_
    have hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      intro ε hε
      have hεm : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
        exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
      have hmem := FractionalIdeal.mul_mem_mul hεm (Quotient.out q₁).2
      rwa [← Units.val_mul, mul_comm (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) 𝔯] at hmem
    have hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₂ ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      intro ε hε
      have hεm : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
        exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
      have hprod : FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) * I₂ = J₂ := by
        calc FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) * I₂
            = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
                FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by
              rw [hmk_mul]; dsimp only [I₂]; ac_rfl
          _ = J₂ := by simp [J₂]
      have hmem := FractionalIdeal.mul_mem_mul hεm (Quotient.out q₂).2
      rwa [← Units.val_mul, hprod] at hmem
    have hpe := partialEis_eq_orbitZeta_add_nonconst hk hU_fin hUk hU1 hU2 z hs hks
    rw [hpe]; ring
  · intro cl z
    dsimp only
    rw [hU0_at0 cl, hT0_at0 cl z]
    dsimp only [heckeEisAtInftyConst]
    split_ifs with hk1
    · subst hk1
      rw [mul_add]
      congr 1
      · by_cases h1 : 𝔫₁ = 1
        · subst h1; rw [deltaC0_one]; ring
        · have heval : evalSignedChar χ₁ (-(stdInftyCuspRep cl).c)
              (periodIdeal P (stdInftyCuspRep cl).cl * (cuspB P (stdInftyCuspRep cl))⁻¹ *
                (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) = 0 := by
            have hc : (stdInftyCuspRep cl).c = 0 := by simp [stdInftyCuspRep, CuspRep.c]
            rw [hc, neg_zero, evalSignedChar]
            simp [h1]
          simp [eisPVal, heval]
      · ring
    · simp [mul_assoc]

end Lib.HilbertModularForms
