module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMGoodReductionOne
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMNormalGeneration
import Lib.Shimura.ComplexTheta.DimensionFormula

/-!
# The Level-`r² n` RM Theta Coordinates Have No Common Zero

For every `z` the vector `(θ_s z)_s` is nonzero, so the coordinates define a morphism from the
complex torus `ℂ^g / rmLattice P τ` to projective space (CM-free analogue of
`New.ThetaTori.PeriodMap.thetaCoord_vector_ne_zero`).
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelTheta_vector_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (hr1 : 1 < r) (z : RMComplexSpace F) :
    (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s z) ≠ 0 := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hG := rmHasGoodReduction_one P he hn hr τ hr1
  have : IsPosRiemann (rmAutomorphyForm e (r * r * n) τ) := hG.isPosRiemann
  intro h_zero
  obtain ⟨f, hf, hfz⟩ :=
    hG.isAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero z r hr1
  obtain ⟨c, f₀, h_ball, rfl, -⟩ := (hG.pow 1).exists_eq_smul_normBall
    (thetaSpace.pow (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ 0) (r ^ 1))
    (pow_ne_zero _ (rmLevelThetaCoord_ne_zero P he hn hr τ 0))
    (g := f) (by simpa using hf)
  rw [← rmLevelTheta_formSpan_eq_normBall P he hn hr τ 1 hG 0 1] at h_ball
  set ev := Submodule.mapHom
    (Pi.evalAlgHom (1 : Valuation ℂ ℝ≥0).valuationSubring (fun _ : RMComplexSpace F ↦ ℂ) z)
  have h_eval : f₀ z ∈ ev (Submodule.span _ (Set.range (rmLevelThetaCoord P e n r τ))) ^ r ^ 1 := by
    rw [← map_pow]
    exact ⟨f₀, h_ball, rfl⟩
  simp [ev, Submodule.map_span, ← Set.range_comp', h_zero,
    bot_pow hG.one_lt.ne_bot] at h_eval
  exact hfz (by simp [h_eval])

theorem exists_rmLevelThetaCoord_apply_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (hr1 : 1 < r) (z : RMComplexSpace F) :
    ∃ s : RMLevelIndex P e (r * r * n), rmLevelThetaCoord P e n r τ s z ≠ 0 :=
  Function.ne_iff.mp (rmLevelTheta_vector_ne_zero P he hn hr τ hr1 z)

end Lib.HilbertModularForms.Geometry.Engine
