module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
public import Lib.HilbertModularForms.Silliman.Rationality.UniformisationOrbit
import Mathlib.Tactic.Ext

/-!
# Proportional Level Theta Coordinates Give Equal Moduli Points (`SchemeModel.LevelSepPoint`)

If for every level point `ω` the level theta coordinate vectors
`(θ_s(τ)(lift_τ ω))_s` at `τ₁` and `τ₂` are proportional, then:

1. `rmLevelClosure_point_eq_of_levelCoord_proportional`: `C.point τ₁ = C.point τ₂`
   (proportional homogeneous coordinates define the same point of each projective factor).
2. `ηU_eq_of_levelCoord_proportional`: `X.ηU τ₁ = X.ηU τ₂` for every concrete RM family `X`
   (`X.U_ab.ι` is a monomorphism).
3. `exists_gammaPrincipal_one_smul_eq_of_levelCoord_proportional`: `τ₁ = γ • τ₂` for some `γ` in
   the full lattice stabiliser `GammaPrincipal P 1 cl` (uniformisation orbit theorem).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Finset Limits NumberField NumberField.InfinitePlace
  Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Proportional level theta coordinate vectors at all level points `ω` give the same point of
the level closure: `C.point τ₁ = C.point τ₂`. -/
theorem rmLevelClosure_point_eq_of_levelCoord_proportional
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (C : RMLevelClosure P he hn hr hr1 i ιO)
    {τ₁ τ₂ : HilbertHalfSpace F}
    (h : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)), ∃ c : ℂ, c ≠ 0 ∧
      ∀ s : RMLevelIndex P e (r * r * n),
        rmLevelThetaCoord P e n r τ₂ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₂ ω) =
          c * rmLevelThetaCoord P e n r τ₁ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω)) :
    C.point τ₁ = C.point τ₂ := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  refine C.hom_ext fun ω ↦ ?_
  rw [C.point_comp_proj, C.point_comp_proj]
  apply Over.OverMorphism.ext
  obtain ⟨c, hc, hcs⟩ := h ω
  have hcoord_eq : c •
      (fun s ↦ rmLevelThetaCoord P e n r τ₁ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω)) =
      fun s ↦ rmLevelThetaCoord P e n r τ₂ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₂ ω) := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (hcs s).symm
  have hc1 := (rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ιO ω τ₁).smul hc.isUnit
  rw [hcoord_eq] at hc1
  have hc2 := rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ιO ω τ₂
  exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords
    (by
      have hw1 := Over.w (rmLevelCoordPoint P he hn hr hr1 i ιO ω τ₁)
      have hw2 := Over.w (rmLevelCoordPoint P he hn hr hr1 i ιO ω τ₂)
      dsimp at hw1 hw2; rw [hw1, hw2])
    hc1 hc2 (LineBundle.exists_landsIn _ _)

/-- **Proportional level theta coordinates give equal moduli points:** if for every level point
`ω` the vectors `(θ_s(τ₂)(lift_{τ₂} ω))_s` and `(θ_s(τ₁)(lift_{τ₁} ω))_s` are proportional, then
`X.ηU τ₁ = X.ηU τ₂`. -/
theorem ηU_eq_of_levelCoord_proportional {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {τ₁ τ₂ : HilbertHalfSpace F}
    (h : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)), ∃ c : ℂ, c ≠ 0 ∧
      ∀ s : RMLevelIndex P e (r * r * n),
        rmLevelThetaCoord P e n r τ₂ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₂ ω) =
          c * rmLevelThetaCoord P e n r τ₁ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω)) :
    X.ηU τ₁ = X.ηU τ₂ := by
  refine (cancel_mono X.U_ab.ι).1 ?_
  rw [X.ηU_eq, X.ηU_eq, rmLevelClosure_point_eq_of_levelCoord_proportional C h]

/-- **Proportional level theta coordinates give one `GammaPrincipal P 1 cl`-orbit.** -/
theorem exists_gammaPrincipal_one_smul_eq_of_levelCoord_proportional (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ}
    {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {τ₁ τ₂ : HilbertHalfSpace F}
    (h : ∀ ω : RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)), ∃ c : ℂ, c ≠ 0 ∧
      ∀ s : RMLevelIndex (P.t cl) e (r * r * n),
        rmLevelThetaCoord (P.t cl) e n r τ₂ s
            (rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ₂ ω) =
          c * rmLevelThetaCoord (P.t cl) e n r τ₁ s
            (rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ₁ ω)) :
    ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₂ = τ₁ :=
  exists_gammaPrincipal_one_smul_eq_of_ηU_eq P cl X (ηU_eq_of_levelCoord_proportional X h)

end Lib.HilbertModularForms.Silliman.Rationality
