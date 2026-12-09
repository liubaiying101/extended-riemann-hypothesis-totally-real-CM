module

public import Lib.HilbertGalois.Quaternion.QuadPairHyp1D
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `g`-place hyperbolic twisted pair truncated orbital integral vanishing (`g ≥ 2`, `k ≥ 3`)

* `quadHypTruncatedOrbitalIntegral`: the `g`-dimensional truncated hyperbolic pair integral over
  `InfinitePlace F → ℝ × ℝ × ℝ`.
* `integrable_quadHypTruncatedIntegrand`: `L¹`-integrability for `k ≥ 3`, `r₁, r₂ > 0`,
  `r₁ * r₂ ≠ 1` at every real place.
* `quadHypTruncatedOrbitalIntegral_eq_zero`: vanishing for `[F : ℚ] ≥ 2`, `k ≥ 3`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField
open scoped NumberField

namespace Lib.HilbertGalois

/-- Truncated `g`-dimensional hyperbolic twisted pair orbital integral over `InfinitePlace F → ℝ × ℝ × ℝ`
at cutoff `T`. -/
def quadHypTruncatedOrbitalIntegral {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (k : ℕ) (r₁ r₂ : InfinitePlace F → ℝ) (T : ℝ) : ℂ :=
  ∫ p : InfinitePlace F → ℝ × ℝ × ℝ,
    ((2 * Real.log T + ∑ τ : InfinitePlace F,
        (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) *
      ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2

private def hypPairTerm_hyptrunc {F : Type*} [Field F] [NumberField F]
    [DecidableEq (InfinitePlace F)] (isFirst : Bool) (k : ℕ) (r₁ r₂ : InfinitePlace F → ℝ)
    (σ τ : InfinitePlace F) : ℝ × ℝ × ℝ → ℂ :=
  fun p ↦ if τ = σ then
    (Real.log (1 + (if isFirst then p.1 else p.2.1) ^ 2) : ℂ) *
      hypPairKernel1D k (r₁ τ) (r₂ τ) p.1 p.2.1 p.2.2
  else hypPairKernel1D k (r₁ τ) (r₂ τ) p.1 p.2.1 p.2.2

private lemma integrable_hypPairTerm_hyptrunc {F : Type*} [Field F] [NumberField F]
    [DecidableEq (InfinitePlace F)] (isFirst : Bool) {k : ℕ} (hk : 3 ≤ k)
    (r₁ r₂ : InfinitePlace F → ℝ) (hr₁ : ∀ τ, 0 < r₁ τ) (hr₂ : ∀ τ, 0 < r₂ τ)
    (hr : ∀ τ, r₁ τ * r₂ τ ≠ 1) (σ : InfinitePlace F) :
    Integrable (fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
      ∏ τ : InfinitePlace F, hypPairTerm_hyptrunc isFirst k r₁ r₂ σ τ (p τ)) volume := by
  refine Integrable.fintype_prod fun τ ↦ ?_
  unfold hypPairTerm_hyptrunc
  by_cases h : τ = σ
  · subst h
    cases isFirst
    · simpa only [↓reduceIte, Bool.false_eq_true] using
        integrable_log2_mul_hypPairKernel1D hk (hr₁ τ) (hr₂ τ) (hr τ)
    · simpa only [↓reduceIte] using
        integrable_log1_mul_hypPairKernel1D hk (hr₁ τ) (hr₂ τ) (hr τ)
  · simpa only [h, ↓reduceIte] using integrable_hypPairKernel1D hk (hr₁ τ) (hr₂ τ) (hr τ)

private lemma quadHypTruncatedIntegrand_eq_hyptrunc {F : Type*} [Field F] [NumberField F]
    [DecidableEq (InfinitePlace F)] (k : ℕ) (r₁ r₂ : InfinitePlace F → ℝ) (T : ℝ)
    (p : InfinitePlace F → ℝ × ℝ × ℝ) :
    ((2 * Real.log T + ∑ τ : InfinitePlace F,
        (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) *
        ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 =
      ((2 * Real.log T : ℝ) : ℂ) *
        (∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2) +
        ∑ σ : InfinitePlace F,
          ((∏ τ : InfinitePlace F, hypPairTerm_hyptrunc true k r₁ r₂ σ τ (p τ)) +
            (∏ τ : InfinitePlace F, hypPairTerm_hyptrunc false k r₁ r₂ σ τ (p τ))) := by
  have hterm : ∀ (isFirst : Bool) (σ : InfinitePlace F),
      ∏ τ : InfinitePlace F, hypPairTerm_hyptrunc isFirst k r₁ r₂ σ τ (p τ) =
        (Real.log (1 + (if isFirst then (p σ).1 else (p σ).2.1) ^ 2) : ℂ) *
          ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 :=
    fun isFirst σ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ),
        ← Finset.mul_prod_erase Finset.univ
          (fun τ ↦ hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2) (Finset.mem_univ σ)]
      have hσ : hypPairTerm_hyptrunc isFirst k r₁ r₂ σ σ (p σ) =
          (Real.log (1 + (if isFirst then (p σ).1 else (p σ).2.1) ^ 2) : ℂ) *
            hypPairKernel1D k (r₁ σ) (r₂ σ) (p σ).1 (p σ).2.1 (p σ).2.2 := by
        simp [hypPairTerm_hyptrunc]
      have hrest : ∏ τ ∈ Finset.univ.erase σ, hypPairTerm_hyptrunc isFirst k r₁ r₂ σ τ (p τ) =
          ∏ τ ∈ Finset.univ.erase σ,
            hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 :=
        Finset.prod_congr rfl fun τ hτ ↦ by simp [hypPairTerm_hyptrunc, Finset.ne_of_mem_erase hτ]
      rw [hσ, hrest, mul_assoc]
  simp_rw [hterm true, hterm false]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [← add_mul, ← Finset.sum_mul, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_add, add_mul]

/-- Joint `L¹`-integrability of the truncated `g`-place hyperbolic pair integrand (`k ≥ 3`). -/
theorem integrable_quadHypTruncatedIntegrand {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : ℕ} (hk : 3 ≤ k) (r₁ r₂ : InfinitePlace F → ℝ)
    (hr₁ : ∀ τ, 0 < r₁ τ) (hr₂ : ∀ τ, 0 < r₂ τ) (hr : ∀ τ, r₁ τ * r₂ τ ≠ 1) (T : ℝ) :
    Integrable (fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
      ((2 * Real.log T + ∑ τ : InfinitePlace F,
          (Real.log (1 + (p τ).1 ^ 2) + Real.log (1 + (p τ).2.1 ^ 2)) : ℝ) : ℂ) *
        ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2)
      volume := by
  classical
  simp_rw [quadHypTruncatedIntegrand_eq_hyptrunc]
  refine ((Integrable.fintype_prod fun τ ↦
    integrable_hypPairKernel1D hk (hr₁ τ) (hr₂ τ) (hr τ)).const_mul _).add ?_
  exact integrable_finsetSum Finset.univ fun σ _ ↦
    (integrable_hypPairTerm_hyptrunc true hk r₁ r₂ hr₁ hr₂ hr σ).add
      (integrable_hypPairTerm_hyptrunc false hk r₁ r₂ hr₁ hr₂ hr σ)

/-- **Vanishing of the `g`-place truncated hyperbolic twisted pair orbital integral**
for `[F : ℚ] ≥ 2` and `k ≥ 3`. -/
theorem quadHypTruncatedOrbitalIntegral_eq_zero {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k)
    (r₁ r₂ : InfinitePlace F → ℝ)
    (hr₁ : ∀ τ, 0 < r₁ τ) (hr₂ : ∀ τ, 0 < r₂ τ) (hr : ∀ τ, r₁ τ * r₂ τ ≠ 1) (T : ℝ) :
    quadHypTruncatedOrbitalIntegral k r₁ r₂ T = 0 := by
  classical
  have hcard : 2 ≤ Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank]
    exact hg
  have hfirst : ∫ p : InfinitePlace F → ℝ × ℝ × ℝ,
      ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2 = 0 := by
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun τ (x : ℝ × ℝ × ℝ) ↦ hypPairKernel1D k (r₁ τ) (r₂ τ) x.1 x.2.1 x.2.2)]
    obtain ⟨τ₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (InfinitePlace F))
    exact Finset.prod_eq_zero (Finset.mem_univ τ₀)
      (integral_hypPairKernel1D_eq_zero hk (hr₁ τ₀) (hr₂ τ₀) (hr τ₀))
  have hrest : ∀ (isFirst : Bool) (σ : InfinitePlace F),
      ∫ p : InfinitePlace F → ℝ × ℝ × ℝ,
        ∏ τ : InfinitePlace F, hypPairTerm_hyptrunc isFirst k r₁ r₂ σ τ (p τ) = 0 :=
    fun isFirst σ ↦ by
      rw [integral_fintype_prod_volume_eq_prod
        (f := fun τ (x : ℝ × ℝ × ℝ) ↦ hypPairTerm_hyptrunc isFirst k r₁ r₂ σ τ x)]
      obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ]; omega)
      refine Finset.prod_eq_zero (Finset.mem_univ τ₀) ?_
      simp only [hypPairTerm_hyptrunc, ite_eq_right (Finset.ne_of_mem_erase hτ₀)]
      exact integral_hypPairKernel1D_eq_zero hk (hr₁ τ₀) (hr₂ τ₀) (hr τ₀)
  have hint1 : Integrable (fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
      ((2 * Real.log T : ℝ) : ℂ) *
        ∏ τ : InfinitePlace F, hypPairKernel1D k (r₁ τ) (r₂ τ) (p τ).1 (p τ).2.1 (p τ).2.2)
      volume :=
    (Integrable.fintype_prod fun τ ↦
      integrable_hypPairKernel1D hk (hr₁ τ) (hr₂ τ) (hr τ)).const_mul _
  have hint_sum : ∀ σ ∈ (Finset.univ : Finset (InfinitePlace F)),
      Integrable (fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
        (∏ τ : InfinitePlace F, hypPairTerm_hyptrunc true k r₁ r₂ σ τ (p τ)) +
          (∏ τ : InfinitePlace F, hypPairTerm_hyptrunc false k r₁ r₂ σ τ (p τ))) volume :=
    fun σ _ ↦ (integrable_hypPairTerm_hyptrunc true hk r₁ r₂ hr₁ hr₂ hr σ).add
      (integrable_hypPairTerm_hyptrunc false hk r₁ r₂ hr₁ hr₂ hr σ)
  have hint2 : Integrable (fun p : InfinitePlace F → ℝ × ℝ × ℝ ↦
      ∑ σ : InfinitePlace F,
        ((∏ τ : InfinitePlace F, hypPairTerm_hyptrunc true k r₁ r₂ σ τ (p τ)) +
          (∏ τ : InfinitePlace F, hypPairTerm_hyptrunc false k r₁ r₂ σ τ (p τ)))) volume :=
    integrable_finsetSum Finset.univ hint_sum
  unfold quadHypTruncatedOrbitalIntegral
  simp_rw [quadHypTruncatedIntegrand_eq_hyptrunc]
  rw [integral_add hint1 hint2, integral_const_mul, hfirst, mul_zero, zero_add,
    integral_finsetSum Finset.univ
      (f := fun σ (p : InfinitePlace F → ℝ × ℝ × ℝ) ↦
        (∏ τ : InfinitePlace F, hypPairTerm_hyptrunc true k r₁ r₂ σ τ (p τ)) +
          (∏ τ : InfinitePlace F, hypPairTerm_hyptrunc false k r₁ r₂ σ τ (p τ))) hint_sum]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [integral_add (integrable_hypPairTerm_hyptrunc true hk r₁ r₂ hr₁ hr₂ hr σ)
        (integrable_hypPairTerm_hyptrunc false hk r₁ r₂ hr₁ hr₂ hr σ),
      hrest true σ, hrest false σ, add_zero]

end Lib.HilbertGalois