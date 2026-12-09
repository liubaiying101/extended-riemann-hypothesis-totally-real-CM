module

public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Pure-Analytic `normConstTerm` / `adelicNormConstTerm` Identities

Eliminates `flatBridge_of_complex` from `CPkWitnessHelper`:
1. `normConstTerm_mulFn`: multiplicativity of `normConstTerm` under `mulFn` at any `𝒜 : CuspRep F`.
2. `normConstTerm_eq_diff_mul_adelicNormConstTerm`: `normConstTerm` differs from
   `adelicNormConstTerm` only by the global factor `(absNorm (dual ℤ ℚ 1))^(-k/2)`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
  Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

section AnalyticConstTerm

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Multiplicativity of `normConstTerm` under `mulFn` at any `𝒜 : CuspRep F`. -/
theorem normConstTerm_mulFn (P : PolarizationData F) {k₁ k₂ : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f₁ f₂ : AdelicFn F} (hf₁ : f₁ ∈ ModularForms k₁ (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k₂ (K1 𝔫))
    (𝒜 : CuspRep F) :
    normConstTerm P (k₁ + k₂) 𝔫 (mulFn f₁ f₂) 𝒜 =
      normConstTerm P k₁ 𝔫 f₁ 𝒜 * normConstTerm P k₂ 𝔫 f₂ 𝒜 := by
  have hraw : rawConstTerm 𝔫 (mulFn f₁ f₂) (cuspRepToGL P 𝒜) =
      rawConstTerm 𝔫 f₁ (cuspRepToGL P 𝒜) * rawConstTerm 𝔫 f₂ (cuspRepToGL P 𝒜) :=
    rawConstTerm_eq_of_tendsto (mulFn_mem_ModularForms hf₁ hf₂)
      ((tendsto_rawConstTerm hf₁ (cuspRepToGL P 𝒜)).mul
        (tendsto_rawConstTerm hf₂ (cuspRepToGL P 𝒜)))
  have hpos_t : (0 : ℝ) < FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hpos_B : (0 : ℝ) < FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hpos_d : (0 : ℝ) < |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr 𝒜.mat.det.ne_zero))
  have hnf : normFactor P (k₁ + k₂) 𝒜.cl = normFactor P k₁ 𝒜.cl * normFactor P k₂ 𝒜.cl := by
    unfold normFactor
    rw [show -((k₁ + k₂ : ℤ) : ℝ) / 2 = -(k₁ : ℝ) / 2 + -(k₂ : ℝ) / 2 by push_cast; ring,
      Real.rpow_add hpos_t, Complex.ofReal_mul]
  have hbf : ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-((k₁ + k₂ : ℤ) : ℝ)) : ℝ) : ℂ) =
      ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(k₁ : ℝ)) : ℝ) : ℂ) *
        ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(k₂ : ℝ)) : ℝ) : ℂ) := by
    rw [show -((k₁ + k₂ : ℤ) : ℝ) = -(k₁ : ℝ) + -(k₂ : ℝ) by push_cast; ring,
      Real.rpow_add hpos_B, Complex.ofReal_mul]
  have hdf : detNormFactor (k₁ + k₂) 𝒜.mat =
      detNormFactor k₁ 𝒜.mat * detNormFactor k₂ 𝒜.mat := by
    unfold detNormFactor
    rw [show ((k₁ + k₂ : ℤ) : ℝ) / 2 = (k₁ : ℝ) / 2 + (k₂ : ℝ) / 2 by push_cast; ring,
      Real.rpow_add hpos_d, Complex.ofReal_mul]
  change rawConstTerm 𝔫 (mulFn f₁ f₂) (cuspRepToGL P 𝒜) * normFactor P (k₁ + k₂) 𝒜.cl *
      ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-((k₁ + k₂ : ℤ) : ℝ)) : ℝ) : ℂ) * detNormFactor (k₁ + k₂) 𝒜.mat =
    (rawConstTerm 𝔫 f₁ (cuspRepToGL P 𝒜) * normFactor P k₁ 𝒜.cl *
      ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-(k₁ : ℝ)) : ℝ) : ℂ) * detNormFactor k₁ 𝒜.mat) *
    (rawConstTerm 𝔫 f₂ (cuspRepToGL P 𝒜) * normFactor P k₂ 𝒜.cl *
      ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-(k₂ : ℝ)) : ℝ) : ℂ) * detNormFactor k₂ 𝒜.mat)
  rw [hraw, hnf, hbf, hdf]
  ring

private theorem absNorm_inv_eq {F : Type*} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FractionalIdeal.absNorm ((I : FractionalIdeal (𝓞 F)⁰ F)⁻¹) =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← map_mul, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one]

/-- Relate `normConstTerm P k 𝔫 f 𝒜` to `adelicNormConstTerm k 𝔫 f (cuspRepToGL P 𝒜)`:
they differ only by the global constant `(absNorm (dual ℤ ℚ 1))^(-k/2)`. -/
theorem normConstTerm_eq_diff_mul_adelicNormConstTerm (P : PolarizationData F) {k : ℤ}
    (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 f 𝒜 =
      ((((FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ^
        (-(k : ℝ) / 2) : ℝ) : ℂ) * adelicNormConstTerm k 𝔫 f (cuspRepToGL P 𝒜) := by
  let g := cuspRepToGL P 𝒜
  let x : 𝔸ᶠ[𝓞 F, F]ˣ := colIdele g * P.ϖ 𝒜.cl
  have hinv_col : ∀ v : HeightOneSpectrum (𝓞 F),
      invCol g 0 v =
          (((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * algebraMap F (v.adicCompletion F) 𝒜.a ∧
      invCol g 1 v = algebraMap F (v.adicCompletion F) 𝒜.c := fun v ↦ by
    have hcomp_inv : (componentRep P 𝒜.cl)⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 := by
      apply inv_eq_of_mul_eq_one_right
      simp only [componentRep, diagGL, ← map_mul]
      convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
      ext i; fin_cases i <;> simp
    have hinv : g⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 * diagEmb 𝒜.mat := by
      rw [show g = diagEmb 𝒜.mat⁻¹ * componentRep P 𝒜.cl from rfl, mul_inv_rev, hcomp_inv,
        ← map_inv, inv_inv]
    constructor
    · change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v = _
      rw [hinv]; simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.a]; left; rfl
    · change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = _
      rw [hinv]; simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.c]; rfl
  have hx_val : ∀ v : HeightOneSpectrum (𝓞 F),
      Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) =
        max (Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a))
          (Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c *
            ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v)) := fun v ↦ by
    have hinv0 := (hinv_col v).1
    have hinv1 := (hinv_col v).2
    have hp_mul : (((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v *
        ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
      rw [← FiniteAdeleRing.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        FiniteAdeleRing.one_apply]
    dsimp only [x]
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_colIdele]
    have hinv_simp : Valued.v (invCol g 0 v * ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
        Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a) := by
      rw [hinv0]; congr 1
      calc ((((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v *
              algebraMap F (v.adicCompletion F) 𝒜.a) *
            ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v
          = ((((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v *
              ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
            algebraMap F (v.adicCompletion F) 𝒜.a := by ring
        _ = algebraMap F (v.adicCompletion F) 𝒜.a := by rw [hp_mul, one_mul]
    rcases le_total (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) with h | h
    · have hle0 : Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a) ≤
          Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c *
            ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) := by
        have h1 := mul_le_mul_of_nonneg_right h
          (zero_le : 0 ≤ Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v))
        rwa [← map_mul, ← map_mul, hinv_simp, hinv1] at h1
      rw [max_eq_right h, max_eq_right hle0, ← map_mul, hinv1]
    · have hle1 : Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c *
            ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤
          Valued.v (algebraMap F (v.adicCompletion F) 𝒜.a) := by
        have h1 := mul_le_mul_of_nonneg_right h
          (zero_le : 0 ≤ Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v))
        rwa [← map_mul, ← map_mul, hinv_simp, hinv1] at h1
      rw [max_eq_left h, max_eq_left hle1, ← map_mul, hinv_simp]
  have hle_x : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) ≤ toFractionalIdeal x := by
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔
        FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ≤ _
    refine sup_le ?_ ?_
    · rw [FractionalIdeal.spanSingleton_le_iff_mem, mem_toFractionalIdeal_iff]
      intro v
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, valued_coe_units_inv_apply,
        inv_mul_le_one₀ (pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero x v)), hx_val v]
      exact le_max_left _ _
    · rw [FractionalIdeal.mul_le]
      intro c hc y hy
      rw [FractionalIdeal.mem_spanSingleton] at hc
      obtain ⟨r, rfl⟩ := hc
      have hy' : y ∈ (toFractionalIdeal (P.ϖ 𝒜.cl) : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [periodIdeal, P.toFractionalIdeal_ϖ 𝒜.cl] using hy
      have hy_val : ∀ v : HeightOneSpectrum (𝓞 F),
          Valued.v (algebraMap F (v.adicCompletion F) y) ≤
            Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) := fun v ↦ by
        have hv := (mem_toFractionalIdeal_iff (P.ϖ 𝒜.cl)).mp hy' v
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, valued_coe_units_inv_apply,
          inv_mul_le_one₀ (pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v))] at hv
        exact hv
      rw [mem_toFractionalIdeal_iff]
      intro v
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, valued_coe_units_inv_apply,
        inv_mul_le_one₀ (pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero x v)),
        hx_val v]
      refine le_trans ?_ (le_max_right _ _)
      have hr_le : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) ≤ 1 := by
        have hr1 : algebraMap (𝓞 F) F r ∈
            (toFractionalIdeal (1 : 𝔸ᶠ[𝓞 F, F]ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [map_one, Units.val_one, FractionalIdeal.mem_one_iff]; exact ⟨r, rfl⟩
        simpa [HeightOneSpectrum.mem_adicCompletionIntegers] using
          (mem_toFractionalIdeal_iff (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).mp hr1 v
      calc Valued.v (algebraMap F (v.adicCompletion F) (r • 𝒜.c * y))
          = Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) *
              (Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) *
                Valued.v (algebraMap F (v.adicCompletion F) y)) := by
            rw [Algebra.smul_def, mul_assoc, map_mul, map_mul, map_mul, map_mul]
        _ ≤ 1 * (Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c) *
              Valued.v (((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v)) :=
            mul_le_mul hr_le (mul_le_mul_of_nonneg_left (hy_val v) zero_le) zero_le zero_le
        _ = Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c *
              ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) := by
            rw [one_mul, map_mul]
  obtain ⟨y, hy⟩ := toFractionalIdeal_surjective (cuspB P 𝒜)
  have hle_val : ∀ v : HeightOneSpectrum (𝓞 F),
      Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v) ≤ Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) := fun v ↦ by
    have hyx : (toFractionalIdeal (y * x⁻¹) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
      rw [map_mul, map_inv, hy, Units.val_mul, Units.val_inv_eq_inv_val]
      simpa using mul_le_mul' hle_x (le_rfl : ((toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤ _)
    have hint := mem_integralAdeles.mp ((toFractionalIdeal_le_one_iff (y * x⁻¹)).mp hyx) v
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_mul, FiniteAdeleRing.mul_apply,
      map_mul, valued_coe_units_inv_apply] at hint
    have hmul : Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v) * (Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ *
          Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 * Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) :=
      mul_le_mul_of_nonneg_right hint zero_le
    rw [mul_assoc, inv_mul_cancel₀ (valued_coe_units_apply_ne_zero x v), mul_one, one_mul] at hmul
    exact hmul
  have hge_val : ∀ v : HeightOneSpectrum (𝓞 F),
      Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) ≤ Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v) := fun v ↦ by
    rw [hx_val v]; refine max_le ?_ ?_
    · have ha_mem : 𝒜.a ∈ (toFractionalIdeal y : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hy]
        exact (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ≤
          (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F))
          (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ 𝒜.a)
      have hv := (mem_toFractionalIdeal_iff y).mp ha_mem v
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, valued_coe_units_inv_apply] at hv
      exact (inv_mul_le_one₀ (pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero y v))).mp hv
    · by_cases hc0 : 𝒜.c = 0
      · simp [hc0]
      · let uc : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 𝒜.c hc0) * P.ϖ 𝒜.cl
        have huc_id : (toFractionalIdeal uc : FractionalIdeal (𝓞 F)⁰ F) =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
          dsimp only [uc]
          rw [map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ, Units.val_mul,
            coe_toPrincipalIdeal, Units.val_mk0]; rfl
        have huc_le : (toFractionalIdeal (uc * y⁻¹) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
          rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, huc_id, hy]
          exact (mul_le_mul' (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
            (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F))
            (le_rfl : ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤ _)).trans_eq
            (by
              change (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
                (((cuspB P 𝒜)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
        have hint := mem_integralAdeles.mp ((toFractionalIdeal_le_one_iff (uc * y⁻¹)).mp huc_le) v
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_mul, FiniteAdeleRing.mul_apply,
          map_mul, valued_coe_units_inv_apply] at hint
        have hval_uc : Valued.v ((uc : 𝔸ᶠ[𝓞 F, F]) v) =
            Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c *
              ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) := by
          dsimp only [uc]; rw [Units.val_mul, FiniteAdeleRing.mul_apply, unitEmbedding_apply]; rfl
        rw [← hval_uc]
        have hmul : Valued.v ((uc : 𝔸ᶠ[𝓞 F, F]) v) * (Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ *
              Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 * Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v) :=
          mul_le_mul_of_nonneg_right hint zero_le
        rw [mul_assoc, inv_mul_cancel₀ (valued_coe_units_apply_ne_zero y v), mul_one, one_mul] at hmul
        exact hmul
  have hcol_eq : toFractionalIdeal (colIdele g) * periodIdeal P 𝒜.cl = cuspB P 𝒜 := by
    unfold periodIdeal
    rw [← P.toFractionalIdeal_ϖ 𝒜.cl, ← map_mul]
    exact (toFractionalIdeal_eq_of_valued_eq fun v ↦ le_antisymm (hge_val v) (hle_val v)).trans hy
  have hcol_inv : (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
      ((cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [map_inv, show toFractionalIdeal (colIdele g) = cuspB P 𝒜 * (periodIdeal P 𝒜.cl)⁻¹ from
      eq_mul_inv_of_mul_eq hcol_eq]
    simp [mul_comm]
  have hg_det : toFractionalIdeal g.det =
      toPrincipalIdeal (𝓞 F) F 𝒜.mat⁻¹.det * periodIdeal P 𝒜.cl := by
    have hdet : g.det = unitEmbedding (𝓞 F) F 𝒜.mat⁻¹.det * P.ϖ 𝒜.cl := by
      simp only [g, cuspRepToGL, map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det]
      congr 1; apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp [componentRep, diagGL]
    rw [hdet, map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ]; rfl
  let D : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hD_pos : (0 : ℝ) < FractionalIdeal.absNorm D := by
    have hper := TauCeti.HilbertModular.coe_polarizationCoordinateIdeal (P.t 𝒜.cl)
    have hne : D ≠ 0 := fun h0 ↦ Units.ne_zero (periodIdeal P 𝒜.cl) (by
      change (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t 𝒜.cl) :
        FractionalIdeal (𝓞 F)⁰ F) = 0
      dsimp only [D] at h0; rw [hper, h0, mul_zero])
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hne))
  have hper_eq : (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) =
      ((P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * D := by simp [periodIdeal, D]
  have ht_pos : (0 : ℝ) < FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hB_pos : (0 : ℝ) < FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hdet_pos : (0 : ℝ) < |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr 𝒜.mat.det.ne_zero))
  have hcol_norm : (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
      (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
      (FractionalIdeal.absNorm D : ℝ) := by
    rw [hcol_inv, hper_eq, mul_assoc, map_mul, map_mul, absNorm_inv_eq, absNorm_inv_eq]
    push_cast; ring
  have hdet_norm : (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)|⁻¹ *
      (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
      (FractionalIdeal.absNorm D : ℝ) := by
    rw [hg_det, Units.val_mul, hper_eq, map_mul, map_mul, coe_toPrincipalIdeal,
      FractionalIdeal.absNorm_span_singleton, absNorm_inv_eq]
    have hna : |(Algebra.norm ℚ ((𝒜.mat⁻¹.det : Fˣ) : F) : ℝ)| =
        |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)|⁻¹ := by
      have hnv : Algebra.norm ℚ ((𝒜.mat⁻¹.det : Fˣ) : F) = (Algebra.norm ℚ (𝒜.mat.det : F))⁻¹ := by
        have hm1 : (𝒜.mat⁻¹.det : F) * (𝒜.mat.det : F) = 1 := by
          rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hm1, map_one])
      rw [hnv, Rat.cast_inv, abs_inv]
    push_cast; rw [hna, mul_assoc]
  unfold normConstTerm adelicNormConstTerm adelicConstWeight normFactor detNormFactor
  rw [hcol_norm, hdet_norm]
  have hR : ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ) / 2) *
      ((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) *
      |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| ^ ((k : ℝ) / 2) =
      ((FractionalIdeal.absNorm D : ℚ) : ℝ) ^ (-(k : ℝ) / 2) *
      (((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
        (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
        (FractionalIdeal.absNorm D : ℝ)) ^ k *
      (|(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)|⁻¹ *
        (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
        (FractionalIdeal.absNorm D : ℝ)) ^ (-(k : ℝ) / 2)) := by
    rw [mul_zpow, mul_zpow, inv_zpow, inv_zpow,
      Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hdet_pos.le) (inv_nonneg.mpr ht_pos.le)) hD_pos.le,
      Real.mul_rpow (inv_nonneg.mpr hdet_pos.le) (inv_nonneg.mpr ht_pos.le),
      Real.inv_rpow hdet_pos.le, Real.inv_rpow ht_pos.le,
      ← Real.rpow_intCast (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) k,
      ← Real.rpow_intCast (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) k,
      ← Real.rpow_intCast (FractionalIdeal.absNorm D : ℝ) k]
    have hD1 : (FractionalIdeal.absNorm D : ℝ) ^ (-(k : ℝ) / 2) *
        ((FractionalIdeal.absNorm D : ℝ) ^ (k : ℝ) *
          (FractionalIdeal.absNorm D : ℝ) ^ (-(k : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
      convert Real.rpow_zero _ using 2; ring
    have hB1 : ((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ))⁻¹ =
        ((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hB_pos.le]
    have ht2 : ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ))⁻¹ *
        ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2))⁻¹ =
        ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ) / 2) := by
      have h1 : ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ))⁻¹ =
          (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ)) :=
        (Real.rpow_neg ht_pos.le _).symm
      have h2 : ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2))⁻¹ =
          (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ ((k : ℝ) / 2) := by
        rw [neg_div, ← Real.rpow_neg ht_pos.le, neg_neg]
      rw [h1, h2, ← Real.rpow_add ht_pos]
      congr 1; ring
    have hd2 : (|(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| ^ (-(k : ℝ) / 2))⁻¹ =
        |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| ^ ((k : ℝ) / 2) := by
      rw [neg_div, ← Real.rpow_neg hdet_pos.le, neg_neg]
    calc _ = ((FractionalIdeal.absNorm D : ℝ) ^ (-(k : ℝ) / 2) *
          ((FractionalIdeal.absNorm D : ℝ) ^ (k : ℝ) *
            (FractionalIdeal.absNorm D : ℝ) ^ (-(k : ℝ) / 2))) *
          (((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ))⁻¹) *
          (((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ))⁻¹ *
            ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2))⁻¹) *
          (|(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| ^ (-(k : ℝ) / 2))⁻¹ := by
            rw [hD1, one_mul, hB1, ht2, hd2]; ring
      _ = _ := by ring
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hR
  simp only [Complex.ofReal_mul] at hC
  have hraw : Lib.HilbertModularForms.fourierCoeff (cuspPeriodIdeal 𝔫 (cuspRepToGL P 𝒜))
      (fun z ↦ f z (cuspRepToGL P 𝒜)) 0 = rawConstTerm 𝔫 f g := rfl
  dsimp only [D] at hC
  rw [hraw, Complex.ofReal_mul,
    mul_assoc (rawConstTerm 𝔫 f g *
      ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-(k : ℝ) / 2) : ℝ) : ℂ)),
    mul_assoc (rawConstTerm 𝔫 f g),
    ← mul_assoc ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
      (-(k : ℝ) / 2) : ℝ) : ℂ),
    hC]
  dsimp only [D]
  change rawConstTerm 𝔫 f g * _ = _ * (_ * rawConstTerm 𝔫 f g)
  ring

end AnalyticConstTerm

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
