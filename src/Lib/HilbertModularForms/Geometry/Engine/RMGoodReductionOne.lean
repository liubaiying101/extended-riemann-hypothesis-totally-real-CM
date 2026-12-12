module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaTori
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.Shimura.ThetaNormality.NormalGeneration

/-!
# Good Reduction of the RM Theta Data at the Trivial Valuation

At the trivial valuation on `ℂ` every nonzero entire function has theta norm `1`, so the sup norm
is multiplicative on any full-rank lattice and the level-`r² n` RM theta datum has
`HasGoodReduction` of level `r` (the complex-point case of the reduction theory).
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem thetaNorm_one_eq_one_of_ne_zero {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    [IsFullRankLattice L] (B : LatticeForm L) {f : V → ℂ} (hf : Differentiable ℂ f)
    (hf_ne : f ≠ 0) :
    B.thetaNorm (1 : Valuation ℂ ℝ≥0) f = 1 := by
  by_contra h_nm
  have h_not_greatest : ¬IsGreatest (Set.range (B.sizeAt 1 f)) 1 := mt IsGreatest.csSup_eq h_nm
  have h_torsion_zero : ∀ w : torsionPoints L, f w = 0 := fun w ↦ by
    by_contra hw
    exact h_not_greatest
      ⟨⟨w, by
          simp only [LatticeForm.sizeAt, thetaShift_apply, zero_add]
          exact Valuation.one_apply_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hw)⟩,
        by
          rintro _ ⟨x, rfl⟩
          simp only [LatticeForm.sizeAt, thetaShift_apply]
          exact Valuation.one_apply_le_one _⟩
  exact hf_ne (eq_zero_of_torsionPoints hf.continuous h_torsion_zero)

theorem hasMultiplicativeNorm_one {V : Type} [FinComplexSpace V] (L : Submodule ℤ V)
    [IsFullRankLattice L] :
    HasMultiplicativeNorm (1 : Valuation ℂ ℝ≥0) L := by
  rintro B C _ _ @⟨_, f, -, hf, -⟩ @⟨_, f', -, hf', -⟩
  rw [← sizeAt_mul]
  change (B + C).thetaNorm 1 (f * f') = B.thetaNorm 1 f * C.thetaNorm 1 f'
  by_cases hf_zero : f = 0
  · simp [hf_zero, thetaNorm_zero]
  by_cases hf'_zero : f' = 0
  · simp [hf'_zero, thetaNorm_zero]
  have h_prod_ne : f * f' ≠ 0 := fun h_prod ↦
    hf'_zero (eq_zero_of_differentiable_of_mul_eq_zero hf hf' h_prod hf_zero)
  rw [thetaNorm_one_eq_one_of_ne_zero (B + C) (hf.mul hf') h_prod_ne,
    thetaNorm_one_eq_one_of_ne_zero B hf hf_zero,
    thetaNorm_one_eq_one_of_ne_zero C hf' hf'_zero, mul_one]

theorem rmHasGoodReduction_one (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (hr1 : 1 < r) :
    HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) (1 : Valuation ℂ ℝ≥0) r := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have h_ample : IsAmpleType (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) := rmIsAmpleType_level P he hn hr τ
  have := h_ample.isPosRiemann
  obtain ⟨N, hN, hNL⟩ := h_ample.isAppellHumbert.exists_nsmul_mem_of_mem_dualLattice
  exact {
    toIsAmpleType := h_ample
    dual_torsion := ⟨N, by simp [hN], hNL⟩
    val_eq_one := by simp [show r ≠ 0 by omega]
    one_lt := hr1
    hasMultiplicativeNorm := hasMultiplicativeNorm_one (rmLattice P τ) }

end Lib.HilbertModularForms.Geometry.Engine
