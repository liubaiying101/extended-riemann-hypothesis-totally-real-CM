module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
public import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordNorm
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordShift

/-!
# Integral Normal Generation for the Level-`r² n` RM Theta Coordinates

Under `HasGoodReduction` at `v` (level `r`), the forms of degree `r ^ j` in the coordinates `θ_s`
with coefficients in the valuation ring are exactly the theta functions of type
`(r ^ j • B, χ ^ r ^ j)` in the norm ball of `θ_c ^ r ^ j` (CM-free analogue of
`New.ThetaTori.PeriodMap.formSpan_eq_normBall`).
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelTheta_span_eq_normBall (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r) (c : RMLevelIndex P e (r * r * n)) :
    haveI := rmLattice_discrete P τ
    haveI := rmLattice_isZLattice P τ
    Submodule.span v.valuationSubring (Set.range (rmLevelThetaCoord P e n r τ)) =
      HasGoodReduction.normBall (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ c) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have h_range : Set.range (rmLevelThetaCoord P e n r τ) ⊆
      HasGoodReduction.normBall (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
        (rmMultiplier e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ c) := by
    rintro _ ⟨t, rfl⟩
    refine G.mem_normBall.mpr ⟨rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ t, ?_⟩
    rw [rmLevelThetaCoord_thetaNorm_eq P he hn hr τ v t,
      rmLevelThetaCoord_thetaNorm_eq P he hn hr τ v c]
  exact Submodule.span_eq_of_le _ h_range fun f hf ↦
    G.mem_of_mem_normBall (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c) le_rfl
      G.isAppellHumbert (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c)
      (G.mem_normBall.mp hf).1
      (fun _ hu ↦ rmLevelThetaCoord_thetaShift_mem_span P he hn hr τ v hu c) hf

theorem rmLevelTheta_formSpan_eq_normBall (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r) (c : RMLevelIndex P e (r * r * n)) (j : ℕ) :
    haveI := rmLattice_discrete P τ
    haveI := rmLattice_isZLattice P τ
    formSpan v.valuationSubring (rmLevelThetaCoord P e n r τ) (r ^ j) =
      HasGoodReduction.normBall (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ ^ r ^ j) v
        (rmLevelThetaCoord P e n r τ c ^ r ^ j) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have := isFullRankLattice_rmRTorsionLattice P he hn hr τ
  let B := rmAutomorphyForm e (r * r * n) τ
  let u := rmLevelLift P e (r * r * n) τ c
  have hAH0 := isAppellHumbert_rmRTorsionLattice P he hn hr τ
  have hc_L0 : rmLevelThetaCoord P e n r τ c ∈
      (B : LatticeForm (rmRTorsionLattice P e n r τ)).thetaSpace
        (L := rmRTorsionLattice P e n r τ)
        fun l ↦ rmMultiplier e (r * r * n) τ l * B.riemannPhase l u :=
    Submodule.smul_mem _ _
      (hAH0.thetaShift_mem (rmLagTheta0_mem_thetaSpace_rmRTorsionLattice P he hn hr τ) u)
  rw [formSpan, rmLevelTheta_span_eq_normBall P he hn hr τ v G c]
  exact G.normBall_pow_pow (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c)
    (hAH0.mul_riemannPhase u) hc_L0
    (fun _ hu ↦ mem_rmRTorsionLattice_of_nsmul_mem P he hn hr τ hu) j

end Lib.HilbertModularForms.Geometry.Engine
