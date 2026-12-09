module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
public import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMNormalGeneration
import Mathlib.Algebra.Order.Star.Real
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Small Forms in the RM Theta Coordinates and Their Reduction

A form `f` of degree `r ^ j` in the coordinates `θ_s` with coefficients in the valuation ring of
`v` is *small at `c`* if the theta function `f(θ)` has norm below `‖θ_c‖ ^ r ^ j`. Under good
reduction, smallness is detected by the vanishing of the reduction of `f` at the reduced theta
vectors of any set of points representing the dual lattice of `r ^ j • B` (CM-free analogue of
the private lemmas `isSmallForm_iff_forall_eval_map_eq_zero*` of
`Lib.Shimura.ThetaNormality.RiemannRelation`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex NNReal NumberField Submodule MvPolynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
  New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `f` is small at the chart `c`: `‖f(θ)‖ < ‖θ_c‖ ^ r ^ j` for the theta norm at `v`. -/
def RMIsSmallForm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) (c : RMLevelIndex P e (r * r * n)) (j : ℕ)
    (f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j)) : Prop :=
  LatticeForm.thetaNorm (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) v
      (aeval (rmLevelThetaCoord P e n r τ) (f : MvPolynomial (RMLevelIndex P e (r * r * n)) v.valuationSubring)) <
    LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v (rmLevelThetaCoord P e n r τ c) ^ r ^ j

theorem rm_range_aeval_eq_normBall (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {v : Valuation ℂ ℝ≥0}
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r) (c : RMLevelIndex P e (r * r * n)) (j : ℕ) :
    haveI := rmLattice_discrete P τ
    haveI := rmLattice_isZLattice P τ
    ((aeval (rmLevelThetaCoord P e n r τ)).toLinearMap.domRestrict (homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j))).range =
      HasGoodReduction.normBall (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ ^ r ^ j) v
        (rmLevelThetaCoord P e n r τ c ^ r ^ j) := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  rw [LinearMap.range_domRestrict, map_homogeneousSubmodule_eq_formSpan,
    rmLevelTheta_formSpan_eq_normBall P he hn hr τ v G c j]

theorem rmIsSmallForm_iff_forall_eval_map_eq_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {v : Valuation ℂ ℝ≥0} {k : Type} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r) (c : RMLevelIndex P e (r * r * n)) (j : ℕ)
    {I : Type} {a : I → RMComplexSpace F} {p : I → RMLevelIndex P e (r * r * n) → v.valuationSubring}
    (ha : ∀ u ∈ rmDualLattice P e (r ^ j * (r * r * n)) τ, ∃ b : I, a b - u ∈ rmLattice P τ)
    (hp : ∀ b : I, IsIntegralCoords (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s (a b)) (p b))
    (f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j)) :
    RMIsSmallForm P e n r τ v c j f ↔ ∀ b : I, (f.val.map φ).eval (φ ∘ p b) = 0 := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  let ev : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j) →ₗ[v.valuationSubring]
      RMComplexSpace F → ℂ :=
    (aeval (rmLevelThetaCoord P e n r τ)).toLinearMap.domRestrict
      (homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j))
  have h_max (y : v.valuationSubring) : φ y = 0 ↔ v y < 1 := by
    simp [← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
  have h_aff (b : I) : IsIntegralCoords (fun g ↦ ev g (a b)) fun g ↦ g.val.eval (p b) := by
    obtain ⟨s, hs_eq, i, hi_unit⟩ := hp b
    refine ⟨s ^ r ^ j, fun g ↦ ?_, ⟨_, isHomogeneous_X_pow i _⟩, by simp [hi_unit]⟩
    simpa [ev, eval_eq, aeval_def, eval₂_eq, hs_eq, div_eq_inv_mul] using
      g.property.eval₂_const_mul (algebraMap ..) _ s⁻¹
  have h_ball : ev.range =
      HasGoodReduction.normBall (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ)
        (rmMultiplier e (r * r * n) τ ^ r ^ j) v (rmLevelThetaCoord P e n r τ c ^ r ^ j) :=
    rm_range_aeval_eq_normBall P he hn hr τ G c j
  have ha' : ∀ u : (r ^ j • rmAutomorphyForm e (r * r * n) τ).dualLattice (L := rmLattice P τ),
      ∃ b : I, a b - u ∈ rmLattice P τ :=
    fun u ↦ ha u.1 (by simpa [rmDualLattice, nsmul_rmAutomorphyForm] using u.2)
  change LatticeForm.thetaNorm (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) v (ev f) <
    LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
      (rmLevelThetaCoord P e n r τ c) ^ r ^ j ↔ _
  simpa [thetaNorm_pow, ← h_max, map_eval] using
    (G.pow j).thetaNorm_lt_iff_coords (thetaSpace.pow (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c) _)
      (pow_ne_zero _ (rmLevelThetaCoord_ne_zero P he hn hr τ c)) h_ball ha' h_aff f

theorem rmIsSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {v : Valuation ℂ ℝ≥0} {k : Type} [Field k] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ)
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ) v r)
    {q : RMComplexSpace F → RMLevelIndex P e (r * r * n) → v.valuationSubring}
    (hq : ∀ z : RMComplexSpace F, IsIntegralCoords (fun s : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r τ s z) (q z))
    (c : RMLevelIndex P e (r * r * n)) (j : ℕ) (f : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ j)) :
    RMIsSmallForm P e n r τ v c j f ↔
      ∀ z : RMComplexSpace F, φ (q z c) ≠ 0 → (f.val.map φ).eval (φ ∘ q z) = 0 := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  obtain ⟨d, hd_pos, h_deg⟩ := lt_iff_exists_add.mp (Nat.pow_lt_pow_succ (n := j) G.one_lt)
  have hρ : 0 < LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
      (rmLevelThetaCoord P e n r τ c) :=
    G.thetaNorm_pos (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c)
      (rmLevelThetaCoord_ne_zero P he hn hr τ c)
  let f' : homogeneousSubmodule (RMLevelIndex P e (r * r * n)) v.valuationSubring (r ^ (j + 1)) :=
    ⟨f.val * X c ^ d, by simpa [h_deg] using f.property.mul (isHomogeneous_X_pow c d)⟩
  have h_mul : LatticeForm.thetaNorm (L := rmLattice P τ) (r ^ (j + 1) • rmAutomorphyForm e (r * r * n) τ) v
        (aeval (rmLevelThetaCoord P e n r τ) (f.val * X c ^ d)) =
      LatticeForm.thetaNorm (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ) v
        (aeval (rmLevelThetaCoord P e n r τ) f.val) *
      LatticeForm.thetaNorm (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ) v
        (rmLevelThetaCoord P e n r τ c) ^ d := by
    have h_mem_ball : aeval (rmLevelThetaCoord P e n r τ) f.val ∈
        HasGoodReduction.normBall (L := rmLattice P τ) (r ^ j • rmAutomorphyForm e (r * r * n) τ)
          (rmMultiplier e (r * r * n) τ ^ r ^ j) v (rmLevelThetaCoord P e n r τ c ^ r ^ j) :=
      (rm_range_aeval_eq_normBall P he hn hr τ G c j).le ⟨f, rfl⟩
    rw [map_mul, map_pow, aeval_X, h_deg, add_smul, ← thetaNorm_pow, LatticeForm.thetaNorm,
      sizeAt_mul]
    exact G.hasMultiplicativeNorm
      (.of_mem_thetaSpace (G.pow j).toIsAmpleType (Submodule.mem_inf.mp h_mem_ball).left)
      (.of_mem_thetaSpace (G.nsmul hd_pos.ne')
        (thetaSpace.pow (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ c) d))
  have h_small : RMIsSmallForm P e n r τ v c (j + 1) f' ↔ RMIsSmallForm P e n r τ v c j f := by
    simp_rw [RMIsSmallForm, f', h_mul, h_deg, pow_add, mul_lt_mul_iff_left₀ (pow_pos hρ d)]
  rw [← h_small, rmIsSmallForm_iff_forall_eval_map_eq_zero P he hn hr τ hφ G c (j + 1)
    (fun u _ ↦ ⟨u, by simp⟩) hq f']
  simp [f', hd_pos.ne', or_iff_not_imp_right]

end Lib.HilbertModularForms.Geometry.Engine
