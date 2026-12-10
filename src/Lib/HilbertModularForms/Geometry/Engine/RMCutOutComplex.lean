module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMCutOutReduction
import Lib.HilbertModularForms.Geometry.Engine.RMGoodReductionOne
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero

/-!
# The Complex RM Theta Embedding Is Cut Out by Level Points

At a complex point whose level-point coordinates are the theta vectors at the level-`r ^ i · r² n`
torsion points, the image of `z ↦ (θ_s z)_s` is cut out with ranks `rmThetaRank P e n r` (the
trivial-valuation case of `rmIsCutOutAt_reduction`; CM-free analogue of
`New.ThetaTori.ThetaTorus.isCutOutAt_range_thetaCoord`). This is the fibrewise input `h_fib` of
`New.Variety.ThetaNull.exists_isFlatClosure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex NNReal NumberField Submodule MvPolynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
  New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmIsCutOutAt_range_levelTheta (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (hr1 : 1 < r) (i : ℕ) {S : AlgebraicGeometry.Scheme.{0}}
    {η : AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S}
    {N : RMLevelIndex P e (r ^ i * (r * r * n)) → LineBundle S (RMLevelIndex P e (r * r * n))}
    (hN : ∀ l : RMLevelIndex P e (r ^ i * (r * r * n)), (N l).IsHomogeneousCoords η
      fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ l)) :
    IsCutOutAt r i (rmThetaRank P e n r) N η
      (Set.range fun (z : RMComplexSpace F) (s : RMLevelIndex P e (r * r * n)) ↦ rmLevelThetaCoord P e n r τ s z) := by
  have h_le (z : ℂ) : (1 : Valuation ℂ ℝ≥0) z ≤ 1 := Valuation.one_apply_le_one z
  have h_aff (z : RMComplexSpace F) :
      IsIntegralCoords (v := (1 : Valuation ℂ ℝ≥0))
        (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s z)
        fun s : RMLevelIndex P e (r * r * n) ↦ ⟨rmLevelThetaCoord P e n r τ s z, h_le _⟩ :=
    ⟨1, by simpa [funext_iff] using rmLevelTheta_vector_ne_zero P he hn hr τ hr1 z⟩
  exact rmIsCutOutAt_reduction P he hn hr τ i (φ := algebraMap ..) (fun z ↦ ⟨⟨z, h_le z⟩, rfl⟩)
    (rmHasGoodReduction_one P he hn hr τ hr1) h_aff
    (fun l : RMLevelIndex P e (r ^ i * (r * r * n)) ↦ h_aff (rmLevelLift P e (r ^ i * (r * r * n)) τ l))
    hN

theorem exists_isCutDegree_rmThetaRank (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    ∃ d : ℕ, IsCutDegree (RMLevelIndex P e (r * r * n)) d r (rmThetaRank P e n r) := by
  have _ := τ
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  exact (eventually_isCutDegree (RMLevelIndex P e (r * r * n)) r (rmThetaRank P e n r)).exists

end Lib.HilbertModularForms.Geometry.Engine
