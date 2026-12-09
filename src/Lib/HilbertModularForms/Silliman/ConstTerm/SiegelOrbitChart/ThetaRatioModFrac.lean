module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRepAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGenAux
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicRel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# `Γ_core`-Modular Quotient Subfield (`ThetaRatioModFrac`)

Defines `modFracSubfield` (equal-weight `4 * w` `GammaPrincipal P M_core c_star`-modular quotients
in `FractionRing (FormalQSeries F M ℂ)`) and closure under `constHom` and `formalQSeriesFracOfLe`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField Submodule TauCeti TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ModFrac

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma cmf_mul {P : PolarizationData F} {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {w₁ w₂ : ℕ} {f₁ f₂ : HilbertHalfSpace F → ℂ}
    (hf₁ : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w₁ : ℕ) : ℤ) f₁)
    (hf₂ : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w₂ : ℕ) : ℤ) f₂) :
    ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * (w₁ + w₂) : ℕ) : ℤ)
      (fun τ ↦ f₁ τ * f₂ τ) := by
  have hslash (γ : GL (Fin 2) F) (hγ : γ ∈ GL2Plus F) :
      slash ((4 * (w₁ + w₂) : ℕ) : ℤ) γ (fun τ ↦ f₁ τ * f₂ τ) =
        fun τ ↦ slash ((4 * w₁ : ℕ) : ℤ) γ f₁ τ * slash ((4 * w₂ : ℕ) : ℤ) γ f₂ τ := by
    ext τ; simp only [slash]
    rw [Nat.mul_add, Nat.cast_add, automorphyFactor_add]; ring
  refine ⟨hf₁.1.mul hf₂.1, fun δ hδ ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
  · rw [hslash δ hδ.1, hf₁.2.1 δ hδ, hf₂.2.1 δ hδ]
  · rw [hslash γ₀ hγ₀]
    simpa only [mul_one] using (hf₁.2.2 γ₀ hγ₀).mul (hf₂.2.2 γ₀ hγ₀)

lemma cmf_add {P : PolarizationData F} {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {k : ℤ} {f₁ f₂ : HilbertHalfSpace F → ℂ}
    (hf₁ : ClassicalModularForm (GammaPrincipal P M_core c_star) k f₁)
    (hf₂ : ClassicalModularForm (GammaPrincipal P M_core c_star) k f₂) :
    ClassicalModularForm (GammaPrincipal P M_core c_star) k (fun τ ↦ f₁ τ + f₂ τ) :=
  (ClassicalModularFormSpace (GammaPrincipal P M_core c_star) k).add_mem hf₁ hf₂

lemma cmf_const {P : PolarizationData F} (M_core : (Ideal (𝓞 F))⁰)
    (c_star : NarrowClassGroup F) (c : ℂ) :
    ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * 0 : ℕ) : ℤ) (fun _ ↦ c) := by
  have hslash (γ : GL (Fin 2) F) :
      slash ((4 * 0 : ℕ) : ℤ) γ (fun _ ↦ c) = fun _ ↦ c := by
    ext τ; simp [slash, automorphyFactor_zero_eq_one]
  refine ⟨isHolomorphic_const c, fun δ _ ↦ hslash δ, fun γ₀ _ ↦ ?_⟩
  rw [hslash γ₀]
  simpa only [mul_one] using (Asymptotics.isBigO_refl (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) atImInfty).const_mul_left c

lemma cmf_finset_prod {P : PolarizationData F} (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F)
    {ι : Type*} (s : Finset ι) (w : ι → ℕ) (f : ι → HilbertHalfSpace F → ℂ)
    (hf : ∀ i ∈ s, ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w i : ℕ) : ℤ) (f i)) :
    ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * (∑ i ∈ s, w i) : ℕ) : ℤ)
      (fun τ ↦ ∏ i ∈ s, f i τ) := by
  induction s using Finset.induction with
  | empty => simpa using cmf_const M_core c_star 1
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w i : ℕ) : ℤ) (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := cmf_mul (hf a (Finset.mem_insert_self a s)) (ih hf')
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using hmul

/-- Quotients of equal-weight `4 * w` `GammaPrincipal P M_core c_star`-modular forms in `Frac(FormalQSeries)`. -/
def IsModFrac (P : PolarizationData F) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F) :
    letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    FractionRing (FormalQSeries F M ℂ) → Prop :=
  fun x ↦
  letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  ∃ (w : ℕ) (N D : FormalQSeries F M ℂ) (fN fD : HilbertHalfSpace F → ℂ),
    D ≠ 0 ∧ fD ≠ 0 ∧ IsConvergentQSeries N fN ∧ IsConvergentQSeries D fD ∧
    ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w : ℕ) : ℤ) fN ∧
    ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * w : ℕ) : ℤ) fD ∧
    x = algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) N /
      algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D

/-- `IsModFrac` forms a `Subfield` of `FractionRing (FormalQSeries F M ℂ)`. -/
def modFracSubfield (P : PolarizationData F) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F) :
    letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    Subfield (FractionRing (FormalQSeries F M ℂ)) :=
  letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  { carrier := {x | IsModFrac P M M_core c_star x}
    zero_mem' := ⟨0, 0, 1, fun _ ↦ 0, fun _ ↦ 1, one_ne_zero, fun h ↦ one_ne_zero (congrFun h default),
      by simpa using isConvergentQSeries_constHom (M := M) 0,
      by simpa using isConvergentQSeries_constHom (M := M) 1,
      cmf_const M_core c_star 0, cmf_const M_core c_star 1, by simp⟩
    one_mem' := ⟨0, 1, 1, fun _ ↦ 1, fun _ ↦ 1, one_ne_zero, fun h ↦ one_ne_zero (congrFun h default),
      by simpa using isConvergentQSeries_constHom (M := M) 1,
      by simpa using isConvergentQSeries_constHom (M := M) 1,
      cmf_const M_core c_star 1, cmf_const M_core c_star 1, by simp⟩
    add_mem' := by
      rintro _ _ ⟨w₁, N₁, D₁, fN₁, fD₁, hD1, hfD1, hcN1, hcD1, mN1, mD1, rfl⟩
        ⟨w₂, N₂, D₂, fN₂, fD₂, hD2, hfD2, hcN2, hcD2, mN2, mD2, rfl⟩
      have hD1_fq : algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D₁ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD1
      have hD2_fq : algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD2
      refine ⟨w₁ + w₂, N₁ * D₂ + N₂ * D₁, D₁ * D₂, fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ,
        fun τ ↦ fD₁ τ * fD₂ τ, mul_ne_zero hD1 hD2,
        fun h0 ↦ (mul_eq_zero_of_isHolomorphic mD1.1 mD2.1 (congrFun h0)).elim hfD1 hfD2,
        isConvergentQSeries_add (hasSum_formalQSeries_mul hcN1 hcD2) (hasSum_formalQSeries_mul hcN2 hcD1),
        hasSum_formalQSeries_mul hcD1 hcD2, cmf_add (cmf_mul mN1 mD2) (Nat.add_comm w₂ w₁ ▸ cmf_mul mN2 mD1),
        cmf_mul mD1 mD2, ?_⟩
      rw [div_add_div _ _ hD1_fq hD2_fq, map_add, map_mul, map_mul, map_mul]; ring
    neg_mem' := by
      rintro _ ⟨w, N, D, fN, fD, hD, hfD, hcN, hcD, mN, mD, rfl⟩
      refine ⟨w, FormalQSeries.constHom (-1 : ℂ) * N, D, fun τ ↦ (-1 : ℂ) * fN τ, fD, hD, hfD,
        hasSum_formalQSeries_mul (isConvergentQSeries_constHom (-1 : ℂ)) hcN, hcD,
        (ClassicalModularFormSpace (GammaPrincipal P M_core c_star) _).smul_mem (-1 : ℂ) mN, mD, ?_⟩
      rw [show FormalQSeries.constHom (-1 : ℂ) = (-1 : FormalQSeries F M ℂ) from map_neg _ 1,
        neg_one_mul, map_neg, neg_div]
    mul_mem' := by
      rintro _ _ ⟨w₁, N₁, D₁, fN₁, fD₁, hD1, hfD1, hcN1, hcD1, mN1, mD1, rfl⟩
        ⟨w₂, N₂, D₂, fN₂, fD₂, hD2, hfD2, hcN2, hcD2, mN2, mD2, rfl⟩
      refine ⟨w₁ + w₂, N₁ * N₂, D₁ * D₂, fun τ ↦ fN₁ τ * fN₂ τ, fun τ ↦ fD₁ τ * fD₂ τ,
        mul_ne_zero hD1 hD2,
        fun h0 ↦ (mul_eq_zero_of_isHolomorphic mD1.1 mD2.1 (congrFun h0)).elim hfD1 hfD2,
        hasSum_formalQSeries_mul hcN1 hcN2, hasSum_formalQSeries_mul hcD1 hcD2,
        cmf_mul mN1 mN2, cmf_mul mD1 mD2, by rw [div_mul_div_comm, map_mul, map_mul]⟩
    inv_mem' := by
      rintro _ ⟨w, N, D, fN, fD, hD, hfD, hcN, hcD, mN, mD, rfl⟩
      by_cases hN0 : N = 0
      · rw [hN0, map_zero, zero_div, inv_zero]
        exact ⟨0, 0, 1, fun _ ↦ 0, fun _ ↦ 1, one_ne_zero, fun h ↦ one_ne_zero (congrFun h default),
          by simpa using isConvergentQSeries_constHom (M := M) 0,
          by simpa using isConvergentQSeries_constHom (M := M) 1,
          cmf_const M_core c_star 0, cmf_const M_core c_star 1, by simp⟩
      · have hfN0 : fN ≠ 0 := fun hf0 ↦ hN0 <|
          formalQSeries_eq_zero_of_isConvergentQSeries_nhd (τ₀ := default) (φ := RingHom.id ℂ) Function.injective_id
            (show IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) N) fN by
              rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) N = N from
                FormalQSeries.ext (funext fun _ ↦ rfl)]; exact hcN)
            (Filter.Eventually.of_forall fun _ ↦ by simp [hf0])
        exact ⟨w, D, N, fD, fN, hN0, hfN0, hcD, hcN, mD, mN, inv_div _ _⟩ }

lemma constHom_mem_modFracSubfield (P : PolarizationData F) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F) (c : ℂ) :
    letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) (FormalQSeries.constHom c) ∈
      modFracSubfield P M M_core c_star :=
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  ⟨0, FormalQSeries.constHom c, 1, fun _ ↦ c, fun _ ↦ 1, one_ne_zero,
    fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h default),
    isConvergentQSeries_constHom c, by simpa using isConvergentQSeries_constHom (M := M) 1,
    cmf_const M_core c_star c, cmf_const M_core c_star 1, by simp⟩

lemma formalQSeriesFracOfLe_mem_modFracSubfield (P : PolarizationData F)
    {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    (M_core : (Ideal (𝓞 F))⁰) (c_star : NarrowClassGroup F)
    {x : letI : IsDomain (FormalQSeries F M₁ ℂ) := isDomain_formalQSeries
      FractionRing (FormalQSeries F M₁ ℂ)}
    (hx : x ∈ modFracSubfield P M₁ M_core c_star) :
    letI : IsDomain (FormalQSeries F M₁ ℂ) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ ℂ) := isDomain_formalQSeries
    formalQSeriesFracOfLe hM ℂ x ∈ modFracSubfield P M₂ M_core c_star := by
  let _ : IsDomain (FormalQSeries F M₁ ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ ℂ) := isDomain_formalQSeries
  rcases hx with ⟨w, N, D, fN, fD, hD, hfD, hcN, hcD, mN, mD, rfl⟩
  refine ⟨w, formalQSeriesOfLe hM ℂ N, formalQSeriesOfLe hM ℂ D, fN, fD,
    fun h0 ↦ hD (formalQSeriesOfLe_inj hM ℂ (h0.trans (map_zero _).symm)),
    hfD, OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM hcN,
    OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM hcD, mN, mD, ?_⟩
  rw [map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]

end ModFrac

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
