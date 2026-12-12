module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics

/-!
# Heisenberg Translation Law for `rmLevelThetaCoord` with Root-of-Unity Constants

For `u` in the dual lattice of level `r² n` congruent to `rmLevelLift s` modulo `rmLattice P τ`, the
twisted translate `thetaShift u θ_t` is a root of unity times `θ_{s + t}`. Consequently the
valuation-ring span of the `θ_t` is stable under dual-lattice translations, and the coordinates of
a level point are, up to one common factor, the theta constants `θ_{l + j}(0)`.
-/

@[expose] public section

noncomputable section

open Complex NNReal NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma val_eq_one_of_pow_eq_one {v : Valuation ℂ ℝ≥0} {c : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hc : c ^ n = 1) : v c = 1 := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (pow_lt_one₀ zero_le hlt hn).ne (by rw [← map_pow, hc, map_one])
  · exact (one_lt_pow₀ hgt hn).ne' (by rw [← map_pow, hc, map_one])

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelThetaCoord_thetaShift_eq_smul (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} {s : RMLevelIndex P e (r * r * n)}
    (hu : u ∈ rmDualLattice P e (r * r * n) τ)
    (hsub : u - rmLevelLift P e (r * r * n) τ s ∈ rmLattice P τ) (t : RMLevelIndex P e (r * r * n)) :
    ∃ c : ℂ, (∃ k : ℕ, k ≠ 0 ∧ c ^ k = 1) ∧
      (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaCoord P e n r τ t) = c • rmLevelThetaCoord P e n r τ (s + t) := by
  let N := r * r * n
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  let B := rmAutomorphyForm e N τ
  let lift := rmLevelLift P e N τ
  let l := u - lift s
  have hl : l ∈ rmLattice P τ := hsub
  have hAH := rmIsAppellHumbert P he.1 N τ
  have ht_mem : rmLevelThetaCoord P e n r τ t ∈ rmThetaSpace P e N τ :=
    rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ t
  have hs_dual : lift s ∈ rmDualLattice P e N τ := rmLevelLift_mem_rmDualLattice P he hN0 τ s
  have ht_dual : lift t ∈ rmDualLattice P e N τ := rmLevelLift_mem_rmDualLattice P he hN0 τ t
  have hu_eq : u = lift s + l := by dsimp [l]; abel
  let M := Nat.card (RMLevelIndex P e N)
  let c₁ : ℂ := Complex.exp (-(Real.pi * Complex.I * (B.riemannForm (lift s) l : ℂ)))
  let c₂ : ℂ := rmMultiplier e N τ l
  let c₃ : ℂ := rmRescaledMult P e n r τ (lift s)
  let c₄ : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (lift s) (lift t) : ℂ))
  obtain ⟨k₁, hk₁⟩ := hu l hl
  have hE_eq : B.riemannForm (lift s) l = B.riemannForm u l := by
    rw [hu_eq, map_add, LinearMap.add_apply, riemannForm_self, add_zero]
  have hc₁ : c₁ ^ 2 = 1 := by
    dsimp [c₁]
    rw [← Complex.exp_natCast_mul, hE_eq, hk₁]
    have hexp : ((2 : ℕ) : ℂ) * -(Real.pi * Complex.I * ((k₁ : ℝ) : ℂ)) =
        ((-k₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Nat.cast_ofNat, Complex.ofReal_intCast, Int.cast_neg]
      ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hc₂ : c₂ ^ 2 = 1 := rmMultiplier_sq_eq_one P he.1 N τ l hl
  have hc₃ : c₃ ^ 2 = 1 := rmRescaledMult_sq_eq_one P he hn hr τ hs_dual
  obtain ⟨k₂, hk₂⟩ := hs_dual (M • lift t) (card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ ht_dual)
  have hc₄ : c₄ ^ M = 1 := by
    dsimp [c₄]
    rw [← Complex.exp_natCast_mul]
    rw [map_nsmul, nsmul_eq_mul] at hk₂
    have hM_mul : (M : ℂ) * (B.riemannForm (lift s) (lift t) : ℂ) = (k₂ : ℤ) := by
      exact_mod_cast hk₂
    have hexp : (M : ℂ) * (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) *
          (B.riemannForm (lift s) (lift t) : ℂ)) =
        ((-((M / 2 : ℕ) : ℤ) * k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      linear_combination -(2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ)) * hM_mul
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have : Finite (RMLevelIndex P e N) := finite_rmLevelIndex P he hN0
  have hM0 : M ≠ 0 := Nat.card_pos.ne'
  refine ⟨c₁ * c₂ * (c₃ * c₄), ⟨2 * M, mul_ne_zero two_ne_zero hM0, ?_⟩, ?_⟩
  · simp only [mul_pow, pow_mul, hc₁, hc₂, hc₃, one_mul]
    rw [pow_right_comm c₄ 2 M, hc₄, one_pow]
  · change B.thetaShift u (rmLevelThetaCoord P e n r τ t) =
      (c₁ * c₂ * (c₃ * c₄)) • rmLevelThetaCoord P e n r τ (s + t)
    rw [hu_eq, hAH.thetaShift_add_eq_smul_of_mem ht_mem (lift s) hl,
      rmLevelThetaCoord_thetaShift P he hn hr τ s t, smul_smul]

theorem rmLevelThetaCoord_thetaShift_mem_span (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e (r * r * n) τ)
    (t : RMLevelIndex P e (r * r * n)) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaCoord P e n r τ t) ∈
      Submodule.span v.valuationSubring (Set.range (rmLevelThetaCoord P e n r τ)) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  obtain ⟨s, hs⟩ := exists_rmLevelLift_sub_mem P he hN0 τ hu
  obtain ⟨c, ⟨k, hk, hc⟩, hshift⟩ := rmLevelThetaCoord_thetaShift_eq_smul P he hn hr τ hu
    (by simpa using neg_mem hs) t
  have hvc : c ∈ v.valuationSubring :=
    (v.mem_valuationSubring_iff c).mpr (val_eq_one_of_pow_eq_one hk hc).le
  rw [hshift]
  exact Submodule.smul_mem _ (⟨c, hvc⟩ : v.valuationSubring) (Submodule.subset_span ⟨s + t, rfl⟩)

theorem valuation_rmLevelThetaCoord_shift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) {u : RMComplexSpace F} {l : RMLevelIndex P e (r * r * n)}
    (hu : u ∈ rmDualLattice P e (r * r * n) τ)
    (hsub : u - rmLevelLift P e (r * r * n) τ l ∈ rmLattice P τ) (j : RMLevelIndex P e (r * r * n)) :
    v (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ u u / 2))) * v (rmLevelThetaCoord P e n r τ j u) =
      v (rmLevelThetaCoord P e n r τ (l + j) 0) := by
  obtain ⟨c, ⟨k, hk, hc⟩, hshift⟩ := rmLevelThetaCoord_thetaShift_eq_smul P he hn hr τ hu hsub j
  have h0 := congrArg (fun f : RMComplexSpace F → ℂ ↦ v (f 0)) hshift
  simp only [thetaShift_apply_apply, map_zero, zero_add, Pi.smul_apply, smul_eq_mul, map_mul,
    val_eq_one_of_pow_eq_one hk hc, one_mul] at h0
  exact h0

theorem valuation_rmLevelThetaCoord_levelLift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (v : Valuation ℂ ℝ≥0) {M : ℕ} (hM : r * r * n ∣ M) (hM0 : M ≠ 0)
    (l j : RMLevelIndex P e (r * r * n)) :
    v (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ
        (rmLevelLift P e M τ (rmLevelIndexMap P e (r * r * n) M l))
        (rmLevelLift P e M τ (rmLevelIndexMap P e (r * r * n) M l)) / 2))) *
      v (rmLevelThetaCoord P e n r τ j (rmLevelLift P e M τ (rmLevelIndexMap P e (r * r * n) M l))) =
      v (rmLevelThetaCoord P e n r τ (l + j) 0) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hsub := rmLevelLift_rmLevelIndexMap_sub_mem P e hM hM0 τ l
  have hu : rmLevelLift P e M τ (rmLevelIndexMap P e (r * r * n) M l) ∈
      rmDualLattice P e (r * r * n) τ := by
    rw [← sub_add_cancel (rmLevelLift P e M τ (rmLevelIndexMap P e (r * r * n) M l))
      (rmLevelLift P e (r * r * n) τ l)]
    exact add_mem ((rmIsAppellHumbert P he.1 (r * r * n) τ).le_dualLattice hsub)
      (rmLevelLift_mem_rmDualLattice P he hN0 τ l)
  exact valuation_rmLevelThetaCoord_shift P he hn hr τ v hu hsub j

end Lib.HilbertModularForms.Geometry.Engine
