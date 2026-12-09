module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMCutOutReduction
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordShift
import Lib.HilbertModularForms.Geometry.Engine.RMPeakValuation
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Algebra.Order.Star.Real

/-!
# Good Reduction along an Arc: Cut-Out Fibre and Peak Charts at the Closed Point

Let `α : Spec 𝒪_v ⟶ S` be an arc whose generic point has the level-`r ^ i · r² n` RM theta vectors
of `τ` as homogeneous coordinates for linear systems `c ω`. If the RM theta datum of `τ` has
`HasGoodReduction` at `v` and `v |T| = 1`, then at the closed point of `α` the `c ω` cut out a set
with ranks `rmThetaRank P e n r`, and their charts cover the closed point in the peak pattern of
the largest theta constants (CM-free analogue of
`New.Variety.ThetaNull.exists_isCutOutAt_and_hasPeakCharts`; good reduction is a hypothesis here
since RM tori may degenerate).
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex NNReal NumberField Submodule MvPolynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
  New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_rmIsCutOutAt_and_peak_of_hasGoodReduction (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (hr3 : 3 ≤ r) (i : ℕ) {v : Valuation ℂ ℝ≥0}
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r)
    (hvT : v (Nat.card (RMLevelIndex P e (r * r * n))) = 1) {S : AlgebraicGeometry.Scheme.{0}}
    {α : AlgebraicGeometry.Spec (CommRingCat.of v.valuationSubring) ⟶ S}
    {c : RMLevelIndex P e (r ^ i * (r * r * n)) → LineBundle S (RMLevelIndex P e (r * r * n))}
    (hc : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)), (c ω).IsLinearSystem)
    (hx : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      (c ω).IsHomogeneousCoords (specMap v.valuationSubring.subtype ≫ α)
        fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) :
    (∃ Z : Set (RMLevelIndex P e (r * r * n) → IsLocalRing.ResidueField v.valuationSubring),
      IsCutOutAt r i (rmThetaRank P e n r) c
        (specMap (IsLocalRing.residue v.valuationSubring) ≫ α) Z) ∧
    ∀ s : RMLevelIndex P e (r * r * n), ∃ o : RMLevelIndex P e (r * r * n), ∀ l k : RMLevelIndex P e (r * r * n),
      (l + k = o ∨ l + k = -o ∨ l + k = s - o) →
        LandsIn (specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
          ((c (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l)).opens k) := by
  have hr1 : 1 < r := by omega
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero _ hr.pos.ne') hN0
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  choose j hj using fun ω : RMLevelIndex P e (r ^ i * (r * r * n)) ↦ (c ω).exists_landsIn α
  let p (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
      v.valuationSubring :=
    (c ω).transition (j ω) s (.of _) α
  have h_ne (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      rmLevelThetaCoord P e n r τ (j ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) ≠ 0 :=
    ((hx ω (j ω)).left.mp ((hj ω).comp _)).ne_zero
  have hp (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
      (p ω s : ℂ) =
        rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) /
          rmLevelThetaCoord P e n r τ (j ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) := by
    have h_value :
        (c ω).transition (j ω) s (.of ℂ) (specMap v.valuationSubring.subtype ≫ α) = (p ω s : ℂ) :=
      (hc ω).isRegularOn_transition (j ω) s (CommRingCat.ofHom v.valuationSubring.subtype) α (hj ω)
    simp [← h_value, (hx ω (j ω)).right s (h_ne ω).isUnit, div_eq_mul_inv]
  have h_red (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      (c ω).IsHomogeneousCoords (specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
        fun s ↦ IsLocalRing.residue v.valuationSubring (p ω s) := by
    have h_value (s : RMLevelIndex P e (r * r * n)) :
        IsLocalRing.residue v.valuationSubring (p ω s) =
          (c ω).transition (j ω) s (.of _)
            (specMap (IsLocalRing.residue v.valuationSubring) ≫ α) :=
      ((hc ω).isRegularOn_transition (j ω) s
        (CommRingCat.ofHom (IsLocalRing.residue _)) α (hj ω)).symm
    rw [funext h_value]
    exact (hc ω).isHomogeneousCoords_transition ((hj ω).comp _)
  have h_max (z : RMComplexSpace F) :
      ∃ m : RMLevelIndex P e (r * r * n), ∀ t : RMLevelIndex P e (r * r * n),
        v (rmLevelThetaCoord P e n r τ t z) ≤ v (rmLevelThetaCoord P e n r τ m z) :=
    Finite.exists_max _
  choose m hm using h_max
  have hm_ne (z : RMComplexSpace F) : rmLevelThetaCoord P e n r τ (m z) z ≠ 0 := fun h_zero ↦
    rmLevelTheta_vector_ne_zero P he hn hr τ hr1 z
      (funext fun t ↦ by simpa [h_zero] using hm z t)
  let q (z : RMComplexSpace F) (s : RMLevelIndex P e (r * r * n)) : v.valuationSubring :=
    ⟨rmLevelThetaCoord P e n r τ s z / rmLevelThetaCoord P e n r τ (m z) z,
      by simp [div_le_one_of_le₀, hm]⟩
  have hq (z : RMComplexSpace F) :
      IsIntegralCoords (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s z)
        (q z) :=
    ⟨rmLevelThetaCoord P e n r τ (m z) z, fun _ ↦ rfl, m z, by simp [q, hm_ne]⟩
  have hp_integral (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      IsIntegralCoords (fun s : RMLevelIndex P e (r * r * n) ↦
        rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) (p ω) :=
    ⟨rmLevelThetaCoord P e n r τ (j ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω),
      hp ω, j ω, by simp [hp, h_ne]⟩
  refine ⟨⟨_, rmIsCutOutAt_reduction P he hn hr τ i IsLocalRing.residue_surjective
    G hq hp_integral h_red⟩, fun s ↦ ?_⟩
  obtain ⟨o, ho⟩ := exists_forall_valuation_rmLevelThetaCoord_zero_le P he hn hr τ hr3 G hvT s
  refine ⟨o, fun l k hk ↦ ?_⟩
  set ω := rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l
  let e' : ℂ := Complex.exp (-(rmAutomorphyForm e (r * r * n) τ
    (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)
    (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) / 2))
  have h_law (t : RMLevelIndex P e (r * r * n)) :
      v e' * v (rmLevelThetaCoord P e n r τ t (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) =
        v (rmLevelThetaCoord P e n r τ (l + t) 0) :=
    valuation_rmLevelThetaCoord_levelLift P he hn hr τ v (dvd_mul_left _ _) hM0 l t
  have h_le :
      v (rmLevelThetaCoord P e n r τ (j ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) ≤
        v (rmLevelThetaCoord P e n r τ k (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
    rw [← mul_le_mul_iff_right₀ (a := v e') (by simp [e', pos_iff_ne_zero]), h_law k, h_law (j ω)]
    exact ho (l + k) (by simpa [List.mem_cons, List.mem_singleton] using hk) (l + j ω)
  refine (h_red ω k).left.mpr ?_
  simpa [v.mem_maximalIdeal_iff, hp, one_le_div₀, h_ne, pos_iff_ne_zero] using h_le

end Lib.HilbertModularForms.Geometry.Engine
