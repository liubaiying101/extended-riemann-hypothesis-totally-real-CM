module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelTorsion
import Lib.HilbertModularForms.Geometry.Engine.RMThetaBasis
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.Speed

/-!
# CM-Free `𝓞_F`-Riemann Theta Relation on Level-`r²n` RM Theta Coordinates

Proves the totally real (CM-free) Riemann theta relation in one variable for `rmLevelThetaCoord`:
1. Diagonal `𝓞_F`-action `rmIntAction c` on `RMComplexSpace F` is self-adjoint for
   `rmAutomorphyForm` and preserves `rmLattice`.
2. Rescaled multiplier `rmRescaledMult = (rmMultiplier)^M` (`M = |RMLevelIndex|` odd) satisfies
   `rmRescaledMult² = 1` on `rmDualLattice` and gives a lift-independent `rmLevelThetaCoord`
   with exact Heisenberg translation law (zero `CMBase`, zero `rescaledBeta`).
3. Automorphy of `rmLevelThetaProduct` on `rmRTorsionLattice` + Schur orthogonality
   (`IsAppellHumbert.sum_shift_mul_shift`) yields the exact CM-free `𝓞_F`-Riemann theta relation.
-/

@[expose] public section

noncomputable section

open Complex Finset NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Diagonal complex-linear action of `c ∈ 𝓞 F` on `RMComplexSpace F = InfinitePlace F → ℂ`. -/
def rmIntAction (c : 𝓞 F) : RMComplexSpace F →L[ℂ] RMComplexSpace F :=
  ContinuousLinearMap.pi fun w ↦
    ((realEmb w (c : F) : ℝ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) w

/-- `𝓞_F`-scalar action on `RMLevelIndex P e n = RMThetaIndex × RMDualIndex1`. -/
def rmLevelIndexSmul (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (c : 𝓞 F) (s : RMLevelIndex P e n) : RMLevelIndex P e n :=
  (Submodule.Quotient.mk ⟨(c : F) * rmThetaLift P e n s.1, by
      simpa [rmDualIdeal0, Algebra.smul_def] using
        Submodule.smul_mem (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
          c (rmThetaLift_mem P e n s.1)⟩,
   Submodule.Quotient.mk ⟨(c : F) * rmDualLift1 P e n s.2, by
      simpa [rmDualIdeal1, rmDualLift1, Algebra.smul_def] using
        Submodule.smul_mem (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
          Submodule (𝓞 F) F) c (Quotient.out s.2 : rmDualIdeal1 e n).2⟩)

/-- Base Lagrangian theta function `θ₀(z) = rmThetaCoord P e n τ 0 (r • z)` of level `r² n`. -/
def rmLagTheta0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) : ℂ :=
  rmThetaCoord P e n τ 0 ((r : ℂ) • z)

/-- Rescaled odd-order multiplier `(rmMultiplier e (r² n) τ z) ^ |RMLevelIndex|` (CM-free
replacement for `canonicalMultiplier` of `rescaledBeta`). -/
def rmRescaledMult (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) : ℂ :=
  rmMultiplier e (r * r * n) τ z ^ Nat.card (RMLevelIndex P e (r * r * n))

/-- Normalized level-`r² n` theta coordinate `θ_s` indexed by `s : RMLevelIndex P e (r² n)`. -/
def rmLevelThetaCoord (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) : RMComplexSpace F → ℂ :=
  (rmRescaledMult P e n r τ (rmLevelLift P e (r * r * n) τ s))⁻¹ •
    (rmAutomorphyForm e (r * r * n) τ).thetaShift (rmLevelLift P e (r * r * n) τ s)
      (rmLagTheta0 P e n r τ)

/-- Product `z ↦ ∏_k θ_{μ_k}(a_k z + b_k w)` of normalized level-`r² n` RM theta coordinates. -/
def rmLevelThetaProduct (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) {K : Type} [Fintype K] (p : K → 𝓞 F × 𝓞 F)
    (μ : K → RMLevelIndex P e (r * r * n)) (w z : RMComplexSpace F) : ℂ :=
  ∏ k : K, rmLevelThetaCoord P e n r τ (μ k) (rmIntAction (p k).1 z + rmIntAction (p k).2 w)

/-- The `r`-torsion lattice `{u ∈ rmDualLattice (r² n) | r • u ∈ rmLattice}` (`= (1/r) • L`). -/
def rmRTorsionLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) : Submodule ℤ (RMComplexSpace F) where
  carrier := {u | u ∈ rmDualLattice P e (r * r * n) τ ∧ r • u ∈ rmLattice P τ}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by rw [smul_add]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [smul_zero]; exact zero_mem _⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, by
    rw [smul_comm]; exact Submodule.smul_mem _ c hx.2⟩

private lemma rmIntAction_mul (c₁ c₂ : 𝓞 F) (z : RMComplexSpace F) : rmIntAction (c₁ * c₂) z = rmIntAction c₁ (rmIntAction c₂ z) := by ext w; simp [rmIntAction, map_mul, mul_assoc]
private lemma rmIntAction_natCast (k : ℕ) (z : RMComplexSpace F) : rmIntAction (k : 𝓞 F) z = (k : ℂ) • z := by ext w; simp [rmIntAction]
private lemma rmCoord_rmIntAction (τ : HilbertHalfSpace F) (c : 𝓞 F) (w : InfinitePlace F) (u : RMComplexSpace F) :
    rmCoordX τ w (rmIntAction c u) = realEmb w (c : F) * rmCoordX τ w u ∧ rmCoordY τ w (rmIntAction c u) = realEmb w (c : F) * rmCoordY τ w u := by
  simp only [rmCoordX, rmCoordY, rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]; exact ⟨by ring, by ring⟩
theorem rmIntAction_rmPeriodMap (c : 𝓞 F) (τ : HilbertHalfSpace F) (x : Fin 2 → F) :
    rmIntAction c (rmPeriodMap τ x) = rmPeriodMap τ (fun i ↦ (c : F) * x i) := by
  ext w; simp only [rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Complex.ofReal_mul]; ring
theorem rmIntAction_mem_rmLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (τ : HilbertHalfSpace F) (c : 𝓞 F) {l : RMComplexSpace F} (hl : l ∈ rmLattice P τ) :
    rmIntAction c l ∈ rmLattice P τ := by
  rcases hl with ⟨x, hx, rfl⟩; rw [rmIntAction_rmPeriodMap]; exact ⟨_, (TauCeti.HilbertModular.polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)).smul_mem c hx, rfl⟩
theorem rmAutomorphyForm_rmIntAction_adj (e : F) (n : ℕ) (τ : HilbertHalfSpace F)
    (c : 𝓞 F) (u v : RMComplexSpace F) :
    rmAutomorphyForm e n τ (rmIntAction c u) v = rmAutomorphyForm e n τ u (rmIntAction c v) := by
  simp only [rmAutomorphyForm_apply, rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem rmMultiplier_rmIntAction_prod (e : F) (n : ℕ) (τ : HilbertHalfSpace F)
    {K : Type} [Fintype K] {r : ℕ} {a : K → 𝓞 F} (ha : ∑ l : K, a l * a l = (r : 𝓞 F))
    (u : RMComplexSpace F) :
    ∏ l : K, rmMultiplier e n τ (rmIntAction (a l) u) = rmMultiplier e n τ u ^ r := by
  simp only [rmMultiplier, ← Complex.exp_sum, ← Complex.exp_natCast_mul]; congr 1; simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hha : ∑ l : K, realEmb w ((a l : F) * (a l : F)) = (r : ℝ) := by
    have h1 : (∑ l : K, (a l : F) * (a l : F)) = (r : F) := by exact_mod_cast ha
    rw [← map_natCast (realEmb w) r, ← h1, map_sum]
  have hterm (l : K) : Real.pi * Complex.I * (((n : ℝ) * realEmb w e * rmCoordX τ w (rmIntAction (a l) u) * rmCoordY τ w (rmIntAction (a l) u) : ℝ) : ℂ) =
      (realEmb w ((a l : F) * (a l : F)) : ℂ) * (Real.pi * Complex.I * (((n : ℝ) * realEmb w e * rmCoordX τ w u * rmCoordY τ w u : ℝ) : ℂ)) := by
    rw [(rmCoord_rmIntAction τ (a l) w u).1, (rmCoord_rmIntAction τ (a l) w u).2, map_mul]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hha, Complex.ofReal_natCast]
private lemma odd_card_rmLevelIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) : Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 (fun _ ↦ ⟨Complex.I, by simp⟩)
  rw [← Nat.card_congr eqv.toEquiv, card_rmDualTorsion P he hN0 _]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
private lemma card_rmLevelIndex_nsmul_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e (r * r * n) τ) : Nat.card (RMLevelIndex P e (r * r * n)) • u ∈ rmLattice P τ := by
  obtain ⟨eqv⟩ := nonempty_rmDualTorsion_addEquiv_prod P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') τ
  have hq : Nat.card (rmDualTorsion P e (r * r * n) τ) • (QuotientAddGroup.mk ⟨u, hu⟩ : rmDualTorsion P e (r * r * n) τ) = 0 := card_nsmul_eq_zero'
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq; rwa [(Nat.card_congr eqv.toEquiv).symm]
private lemma exists_periodMap_of_mem_rmDualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e (r * r * n) τ) :
    ∃ x : Fin 2 → F, x 0 ∈ rmDualIdeal0 P e (r * r * n) ∧ x 1 ∈ rmDualIdeal1 e (r * r * n) ∧ rmPeriodMap τ x = u := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have hM0 : (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (odd_card_rmLevelIndex P he hn hr).pos.ne'
  obtain ⟨y, -, hy⟩ := card_rmLevelIndex_nsmul_mem P he hn hr τ hu
  have heq : rmPeriodMap τ ((Nat.card (RMLevelIndex P e (r * r * n)) : F)⁻¹ • y) = u := (smul_right_inj (M := RMComplexSpace F) hM0).mp <| by
    rw [Nat.cast_smul_eq_nsmul ℝ _ u, ← hy, Nat.cast_smul_eq_nsmul ℝ, ← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (odd_card_rmLevelIndex P he hn hr).pos.ne'), one_smul]
  have hx := (mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ _).mp (heq ▸ hu); exact ⟨_, hx.1, hx.2, heq⟩
private lemma trace_nsmul_mul_dual1_mem_int (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {x : Fin 2 → F} (hx : rmPeriodMap τ x ∈ rmDualLattice P e (r * r * n) τ) {y1 : F} (hy1 : y1 ∈ rmDualIdeal1 e (r * r * n)) :
    ∃ k : ℤ, (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * ((r * r * n : ℕ) : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * x 0 * y1) : ℂ) = k := by
  have hNe := mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) (ne_zero_of_isTotallyPositive he.2.1)
  obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem P he hn hr τ hx; have hMx : Nat.card (RMLevelIndex P e (r * r * n)) • x = y := rmPeriodMap_injective τ (by rw [map_nsmul, hy_eq])
  have hx0 : (Nat.card (RMLevelIndex P e (r * r * n)) : F) * x 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by have h1 := (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1; rw [← hMx, Pi.smul_apply, nsmul_eq_mul] at h1; exact h1
  have hy1' : (((r * r * n : ℕ) : F) * e) * y1 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy1; obtain ⟨z, hz, hyz⟩ := hy1; rwa [hyz, mul_inv_cancel_left₀ hNe]
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp (by simpa only [one_mul] using FractionalIdeal.mul_mem_mul hx0 hy1') 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one, show ((Nat.card (RMLevelIndex P e (r * r * n)) : F) * x 0) * ((((r * r * n : ℕ) : F) * e) * y1) = ((Nat.card (RMLevelIndex P e (r * r * n)) : ℚ) * ((r * r * n : ℕ) : ℚ)) • (e * x 0 * y1)
    by rw [Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; ring, map_smul, smul_eq_mul] at hk
  exact ⟨k, by simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_intCast]
    using congrArg (fun a : ℝ ↦ (a : ℂ)) (show (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) * ((r * r * n : ℕ) : ℝ) * ∑ w, realEmb w (e * x 0 * y1) = k by rw [sum_realEmb_eq_trace]; exact_mod_cast hk.symm)⟩
private lemma rmMult_arg_periodMap (e : F) (N : ℕ) (τ : HilbertHalfSpace F) (x : Fin 2 → F) :
    ∑ w : InfinitePlace F, (((N : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ x) * rmCoordY τ w (rmPeriodMap τ x) : ℝ) : ℂ) = (N : ℂ) * ∑ w : InfinitePlace F, (realEmb w (e * x 0 * x 1) : ℂ) := by
  simp_rw [(rmCoord_rmPeriodMap τ x _).1, (rmCoord_rmPeriodMap τ x _).2, map_mul]; simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma rmRescaledMult_add (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {u v : RMComplexSpace F} (hu : u ∈ rmDualLattice P e (r * r * n) τ) (hv : v ∈ rmDualLattice P e (r * r * n) τ) :
    rmRescaledMult P e n r τ (u + v) = rmRescaledMult P e n r τ u * rmRescaledMult P e n r τ v *
      Complex.exp (Real.pi * Complex.I * (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm u v : ℂ)) := by
  obtain ⟨x, _, _, rfl⟩ := exists_periodMap_of_mem_rmDualLattice P he hn hr τ hu; obtain ⟨y, _, hy1, rfl⟩ := exists_periodMap_of_mem_rmDualLattice P he hn hr τ hv
  obtain ⟨k, hk⟩ := trace_nsmul_mul_dual1_mem_int P he hn hr τ hu hy1
  simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_add]; rw [← map_add, rmMult_arg_periodMap, rmMult_arg_periodMap, rmMult_arg_periodMap]
  have hE : ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmPeriodMap τ x) (rmPeriodMap τ y) : ℂ) = ((r * r * n : ℕ) : ℂ) * (∑ w : InfinitePlace F, (realEmb w (e * x 1 * y 0) : ℂ) - ∑ w : InfinitePlace F, (realEmb w (e * x 0 * y 1) : ℂ)) := by
    rw [rmAutomorphyForm_riemannForm_periodMap]
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ratCast, mul_sub, map_sub, map_mul, Complex.ofReal_sub, Finset.sum_sub_distrib, mul_assoc]
      using congrArg (fun a : ℝ ↦ (a : ℂ)) (congrArg (((r * r * n : ℕ) : ℝ) * ·) (sum_realEmb_eq_trace (e * (x 1 * y 0 - x 0 * y 1))).symm)
  have hsplit : ∑ w : InfinitePlace F, (realEmb w (e * (x + y) 0 * (x + y) 1) : ℂ) = ∑ w, (realEmb w (e * x 0 * x 1) : ℂ) + ∑ w, (realEmb w (e * y 0 * y 1) : ℂ) + ∑ w, (realEmb w (e * x 1 * y 0) : ℂ) + ∑ w, (realEmb w (e * x 0 * y 1) : ℂ) := by
    simp only [Pi.add_apply, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, hsplit, hE]; let M : ℂ := Nat.card (RMLevelIndex P e (r * r * n)); let N : ℂ := (r * r * n : ℕ)
  have hexp : M * (Real.pi * Complex.I * (N * (∑ w, (realEmb w (e * x 0 * x 1) : ℂ) + ∑ w, (realEmb w (e * y 0 * y 1) : ℂ) + ∑ w, (realEmb w (e * x 1 * y 0) : ℂ) + ∑ w, (realEmb w (e * x 0 * y 1) : ℂ)))) -
      (M * (Real.pi * Complex.I * (N * ∑ w, (realEmb w (e * x 0 * x 1) : ℂ))) + M * (Real.pi * Complex.I * (N * ∑ w, (realEmb w (e * y 0 * y 1) : ℂ))) + Real.pi * Complex.I * M * (N * (∑ w, (realEmb w (e * x 1 * y 0) : ℂ) - ∑ w, (realEmb w (e * x 0 * y 1) : ℂ)))) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [M, N]; linear_combination (2 * Real.pi * Complex.I) * hk
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
theorem rmRescaledMult_sq_eq_one (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {u : RMComplexSpace F}
    (hu : u ∈ rmDualLattice P e (r * r * n) τ) :
    rmRescaledMult P e n r τ u ^ 2 = 1 := by
  obtain ⟨x, _, hx1, rfl⟩ := exists_periodMap_of_mem_rmDualLattice P he hn hr τ hu; obtain ⟨k, hk⟩ := trace_nsmul_mul_dual1_mem_int P he hn hr τ hu hx1
  rw [rmRescaledMult, ← pow_mul, rmMultiplier, ← Complex.exp_natCast_mul, rmMult_arg_periodMap]
  have hexp : ((Nat.card (RMLevelIndex P e (r * r * n)) * 2 : ℕ) : ℂ) * (Real.pi * Complex.I * (((r * r * n : ℕ) : ℂ) * ∑ w, (realEmb w (e * x 0 * x 1) : ℂ))) = (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [Nat.cast_mul, Nat.cast_ofNat]; linear_combination (2 * Real.pi * Complex.I) * hk
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
private lemma rmAutomorphyForm_smul_r (e : F) (n r : ℕ) (τ : HilbertHalfSpace F) (u v : RMComplexSpace F) : rmAutomorphyForm e n τ ((r : ℂ) • u) ((r : ℂ) • v) = rmAutomorphyForm e (r * r * n) τ u v := by
  simp only [rmAutomorphyForm_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_natCast]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
private lemma rmMultiplier_smul_r (e : F) (n r : ℕ) (τ : HilbertHalfSpace F) (u : RMComplexSpace F) : rmMultiplier e n τ ((r : ℂ) • u) = rmMultiplier e (r * r * n) τ u := by
  rw [← rmIntAction_natCast r u]; simp only [rmMultiplier]; congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [(rmCoord_rmIntAction τ (r : 𝓞 F) w u).1, (rmCoord_rmIntAction τ (r : 𝓞 F) w u).2]; simp only [map_natCast]; push_cast; ring
private lemma rmLagTheta0_thetaShift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (τ : HilbertHalfSpace F) {u : RMComplexSpace F} (hu : r • u ∈ rmLattice P τ) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLagTheta0 P e n r τ) = rmMultiplier e (r * r * n) τ u • rmLagTheta0 P e n r τ := by
  ext z; simp only [thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul, rmLagTheta0]
  rw [smul_add, Nat.cast_smul_eq_nsmul ℂ r u, rmThetaCoord_quasiperiodic P he.1 he.2.1 hn.pos.ne' τ 0 hu ((r : ℂ) • z), ← Nat.cast_smul_eq_nsmul ℂ r u, rmAutomorphyForm_smul_r, rmAutomorphyForm_smul_r, rmMultiplier_smul_r,
    show ∀ a b c : ℂ, Complex.exp (-a) * (b * Complex.exp a * c) = (Complex.exp (-a) * Complex.exp a) * (b * c) from fun _ _ _ ↦ by ring, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
private lemma rmLevelLift_sub_periodMap_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ s - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈ rmLattice P τ := by
  classical
  have h0 : (if s.1 = 0 then 0 else rmThetaLift P e n s.1) - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) := by
    split_ifs with h; · rw [zero_sub, neg_mem_iff]; exact h ▸ rmThetaLift_zero_mem_lat P e n
    · simp
  have h1 : (if s.2 = 0 then 0 else rmDualLift1 P e n s.2) - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P := by
    split_ifs with h; · rw [zero_sub, neg_mem_iff]; exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp (show Submodule.Quotient.mk (Quotient.out s.2) = 0 from (Quotient.out_eq s.2).trans h)
    · simp
  rw [rmLevelLift, ← map_sub]; exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
private lemma rmPeriodMap_sub_rmLevelLift_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) (τ : HilbertHalfSpace F) {x : Fin 2 → F} (hx0 : x 0 ∈ rmDualIdeal0 P e n) (hx1 : x 1 ∈ rmDualIdeal1 e n) :
    rmPeriodMap τ x - rmLevelLift P e n τ (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩) ∈ rmLattice P τ := by
  let s : RMLevelIndex P e n := (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩)
  have h0 : x 0 - rmThetaLift P e n s.1 ∈ rmLatIdeal0 (F := F) := (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n))).mp (Quotient.out_eq s.1).symm
  have h1 : x 1 - rmDualLift1 P e n s.2 ∈ rmLatIdeal1 P := (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n))).mp (Quotient.out_eq s.2).symm
  have hpm : rmPeriodMap τ x - rmPeriodMap τ ![rmThetaLift P e n s.1, rmDualLift1 P e n s.2] ∈ rmLattice P τ := by rw [← map_sub]; exact ⟨_, TauCeti.HilbertModular.mem_polarizationLattice.mpr ⟨h0, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P ▸ h1⟩, rfl⟩
  simpa using sub_mem hpm (rmLevelLift_sub_periodMap_mem P e n τ s)
private lemma rmLevelLift_linComb_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) (τ : HilbertHalfSpace F) {K : Type} [Fintype K] (a : K → 𝓞 F) (ν : K → RMLevelIndex P e n) :
    ∑ k : K, rmIntAction (a k) (rmLevelLift P e n τ (ν k)) - rmLevelLift P e n τ (∑ k : K, rmLevelIndexSmul P e n (a k) (ν k)) ∈ rmLattice P τ := by
  let xk (k : K) : Fin 2 → F := fun i ↦ (a k : F) * ![rmThetaLift P e n (ν k).1, rmDualLift1 P e n (ν k).2] i
  have hsum1 : ∑ k : K, rmIntAction (a k) (rmLevelLift P e n τ (ν k)) - rmPeriodMap τ (∑ k : K, xk k) ∈ rmLattice P τ := by
    rw [map_sum, ← Finset.sum_sub_distrib]; refine (rmLattice P τ).sum_mem fun k _ ↦ ?_
    rw [show xk k = fun i ↦ (a k : F) * ![rmThetaLift P e n (ν k).1, rmDualLift1 P e n (ν k).2] i from rfl, ← rmIntAction_rmPeriodMap, ← map_sub]; exact rmIntAction_mem_rmLattice P τ (a k) (rmLevelLift_sub_periodMap_mem P e n τ (ν k))
  have hx0k (k : K) : xk k 0 ∈ rmDualIdeal0 P e n := by simpa [xk, rmDualIdeal0, Algebra.smul_def] using Submodule.smul_mem (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (a k) (rmThetaLift_mem P e n (ν k).1)
  have hx1k (k : K) : xk k 1 ∈ rmDualIdeal1 e n := by simpa [xk, rmDualIdeal1, rmDualLift1, Algebra.smul_def] using Submodule.smul_mem (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (a k) (Quotient.out (ν k).2).2
  have hx0 : (∑ k : K, xk k) 0 ∈ rmDualIdeal0 P e n := by rw [Finset.sum_apply]; exact (rmDualIdeal0 P e n).sum_mem fun k _ ↦ hx0k k
  have hx1 : (∑ k : K, xk k) 1 ∈ rmDualIdeal1 e n := by rw [Finset.sum_apply]; exact (rmDualIdeal1 e n).sum_mem fun k _ ↦ hx1k k
  have hmk : (Submodule.Quotient.mk ⟨(∑ k : K, xk k) 0, hx0⟩, Submodule.Quotient.mk ⟨(∑ k : K, xk k) 1, hx1⟩) = ∑ k : K, rmLevelIndexSmul P e n (a k) (ν k) := by
    have h0 : (⟨(∑ k, xk k) 0, hx0⟩ : rmDualIdeal0 P e n) = ∑ k, ⟨xk k 0, hx0k k⟩ := by ext; simp [Finset.sum_apply]
    have h1 : (⟨(∑ k, xk k) 1, hx1⟩ : rmDualIdeal1 e n) = ∑ k, ⟨xk k 1, hx1k k⟩ := by ext; simp [Finset.sum_apply]
    ext; · rw [Prod.fst_sum, h0, ← Submodule.mkQ_apply]; exact map_sum (rmLatIdeal0.submoduleOf (rmDualIdeal0 P e n)).mkQ _ _
    · rw [Prod.snd_sum, h1, ← Submodule.mkQ_apply]; exact map_sum ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e n)).mkQ _ _
  have htot := add_mem hsum1 (hmk ▸ rmPeriodMap_sub_rmLevelLift_mem P e n τ hx0 hx1); rwa [sub_add_sub_cancel] at htot
private lemma rmLevelLift_add_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) (τ : HilbertHalfSpace F) (s t : RMLevelIndex P e n) :
    rmLevelLift P e n τ s + rmLevelLift P e n τ t - rmLevelLift P e n τ (s + t) ∈ rmLattice P τ := by
  have h1 (u : RMLevelIndex P e n) : rmLevelIndexSmul P e n 1 u = u := by ext <;> simp [rmLevelIndexSmul, rmThetaLift, rmDualLift1]
  have h2 (v : RMComplexSpace F) : rmIntAction (1 : 𝓞 F) v = v := by ext _; simp [rmIntAction]
  simpa [Fin.sum_univ_two, h1, h2] using rmLevelLift_linComb_sub_mem P e n τ (K := Fin 2) (fun _ ↦ 1) ![s, t]
private lemma rmLevelThetaCoord_thetaShift_of_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {u : RMComplexSpace F} {s t : RMLevelIndex P e (r * r * n)} (hu : u ∈ rmDualLattice P e (r * r * n) τ) (hsub : u - rmLevelLift P e (r * r * n) τ s ∈ rmLattice P τ) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaCoord P e n r τ t) = (rmRescaledMult P e n r τ u * Complex.exp (-2 * Real.pi * Complex.I *
      ((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm u (rmLevelLift P e (r * r * n) τ t) : ℂ))) • rmLevelThetaCoord P e n r τ (s + t) := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have hAH := rmIsAppellHumbert P he.1 (r * r * n) τ
  have hθ₀ : rmLagTheta0 P e n r τ ∈ rmThetaSpace P e (r * r * n) τ := ⟨(rmThetaCoord_differentiable P he.2.1 hn.pos.ne' τ 0).comp (differentiable_id.const_smul (r : ℂ)), fun l hl z ↦ by
    have hz := congrFun (rmLagTheta0_thetaShift P he hn τ (by simpa [natCast_zsmul] using (rmLattice P τ).smul_mem (r : ℤ) hl)) z
    rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at hz; simpa [mul_left_comm, mul_assoc] using hz⟩
  let M := Nat.card (RMLevelIndex P e (r * r * n)); let lift := rmLevelLift P e (r * r * n) τ; let E := (rmAutomorphyForm e (r * r * n) τ).riemannForm
  have hat := rmLevelLift_mem_rmDualLattice P he hN0 τ t; have hast := rmLevelLift_mem_rmDualLattice P he hN0 τ (s + t); let l := u + lift t - lift (s + t)
  have hl : l ∈ rmLattice P τ := by rw [show l = (u - lift s) + (lift s + lift t - lift (s + t)) by dsimp [l]; abel]; exact add_mem hsub (rmLevelLift_add_sub_mem P e (r * r * n) τ s t)
  have hsum : u + lift t = lift (s + t) + l := by dsimp [l]; abel
  have hM_eq : Nat.card (RMLevelIndex P e (r * r * n)) = 2 * (M / 2) + 1 := by have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp (odd_card_rmLevelIndex P he hn hr); omega
  have hχl : rmRescaledMult P e n r τ l = rmMultiplier e (r * r * n) τ l := by rw [rmRescaledMult, hM_eq, pow_add, pow_mul, pow_one, rmMultiplier_sq_eq_one P he.1 (r * r * n) τ l hl, one_pow, one_mul]
  obtain ⟨k₁, hk₁⟩ := hast l hl
  have hexp_l : Complex.exp (-(Real.pi * Complex.I * (E (lift (s + t)) l : ℂ))) = Complex.exp (Real.pi * Complex.I * (M : ℂ) * (E (lift (s + t)) l : ℂ)) := by
    rw [eq_comm, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]; have hM1 : (M : ℂ) + 1 = 2 * ((M / 2 : ℕ) : ℂ) + 2 := by exact_mod_cast (by omega : M + 1 = 2 * (M / 2) + 2)
    have h1 : Real.pi * Complex.I * (M : ℂ) * (E (lift (s + t)) l : ℂ) - -(Real.pi * Complex.I * (E (lift (s + t)) l : ℂ)) = (((M / 2 : ℕ) : ℤ) * k₁ + k₁ : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [E, lift] at hk₁ ⊢; rw [hk₁]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; linear_combination (Real.pi * Complex.I * (k₁ : ℂ)) * hM1
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨k₂, hk₂⟩ := hat (M • u) (card_rmLevelIndex_nsmul_mem P he hn hr τ hu)
  have hk₂' : (M : ℂ) * (E u (lift t) : ℂ) = (-k₂ : ℤ) := by
    have hswap : E u (lift t) = -E (lift t) u := by simp [E, riemannForm_def, ← neg_div]
    exact_mod_cast (by rw [hswap, mul_neg, ← nsmul_eq_mul, ← map_nsmul, hk₂] : (M : ℝ) * E u (lift t) = -k₂)
  have hexp_st : Complex.exp (Real.pi * Complex.I * (E u (lift t) : ℂ)) * Complex.exp (Real.pi * Complex.I * (M : ℂ) * (E u (lift t) : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (E u (lift t) : ℂ)) := by
    rw [← Complex.exp_add, ← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]; have hM2 : (1 : ℂ) + M + 2 * ((M / 2 : ℕ) : ℂ) = 2 * (M : ℂ) := by exact_mod_cast (by omega : 1 + M + 2 * (M / 2) = 2 * M)
    have h1 : Real.pi * Complex.I * (E u (lift t) : ℂ) + Real.pi * Complex.I * (M : ℂ) * (E u (lift t) : ℂ) - -2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (E u (lift t) : ℂ) = (-k₂ : ℤ) * (2 * Real.pi * Complex.I) := by rw [← hk₂']; linear_combination (Real.pi * Complex.I * (E u (lift t) : ℂ)) * hM2
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hne : rmRescaledMult P e n r τ (rmLevelLift P e (r * r * n) τ t) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _); have hne_st : rmRescaledMult P e n r τ (lift (s + t)) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h_add_l : Complex.exp (-(Real.pi * Complex.I * (E (lift (s + t)) l : ℂ))) * rmMultiplier e (r * r * n) τ l * rmRescaledMult P e n r τ (lift (s + t)) = rmRescaledMult P e n r τ (lift (s + t) + l) := by rw [rmRescaledMult_add P he hn hr τ hast (hAH.le_dualLattice hl), hχl, hexp_l]; ring
  have hmul_eq : (rmRescaledMult P e n r τ (lift t))⁻¹ * Complex.exp (Real.pi * Complex.I * (E u (lift t) : ℂ)) * (Complex.exp (-(Real.pi * Complex.I * (E (lift (s + t)) l : ℂ))) * rmMultiplier e (r * r * n) τ l) * rmRescaledMult P e n r τ (lift (s + t)) =
      rmRescaledMult P e n r τ u * Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (E u (lift t) : ℂ)) := by rw [mul_assoc (_ * _), h_add_l, ← hsum, rmRescaledMult_add P he hn hr τ hu hat, ← hexp_st]; dsimp only [M, lift, E]; field_simp [hne]
  have hshift_st : (rmAutomorphyForm e (r * r * n) τ).thetaShift (lift (s + t)) (rmLagTheta0 P e n r τ) = rmRescaledMult P e n r τ (lift (s + t)) • rmLevelThetaCoord P e n r τ (s + t) := by rw [rmLevelThetaCoord, smul_smul, mul_inv_cancel₀ hne_st, one_smul]
  rw [rmLevelThetaCoord, map_smul, hAH.thetaShift_thetaShift, hsum, hAH.thetaShift_add_eq_smul_of_mem hθ₀ _ hl, hshift_st, smul_smul, smul_smul, smul_smul, hmul_eq]
theorem rmLevelThetaCoord_thetaShift (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) (s t : RMLevelIndex P e (r * r * n)) :
    (rmAutomorphyForm e (r * r * n) τ).thetaShift (rmLevelLift P e (r * r * n) τ s)
        (rmLevelThetaCoord P e n r τ t) =
      (rmRescaledMult P e n r τ (rmLevelLift P e (r * r * n) τ s) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℂ) *
          ((rmAutomorphyForm e (r * r * n) τ).riemannForm
            (rmLevelLift P e (r * r * n) τ s) (rmLevelLift P e (r * r * n) τ t) : ℂ))) •
        rmLevelThetaCoord P e n r τ (s + t) :=
  rmLevelThetaCoord_thetaShift_of_sub_mem P he hn hr τ (rmLevelLift_mem_rmDualLattice P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') τ s) (by rw [sub_self]; exact zero_mem _)
private lemma rmRTorsionLattice_dualLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hr : Odd r) (τ : HilbertHalfSpace F) :
    (r • rmAutomorphyForm e (r * r * n) τ).dualLattice (L := rmRTorsionLattice P e n r τ) = rmDualLattice P e (r * r * n) τ := by
  refine le_antisymm (dualLattice_nsmul_le hr.pos.ne' fun u hu ↦ ⟨fun l hl ↦ ?_, hu⟩) fun u hu l hl ↦ ?_
  · obtain ⟨k, hk⟩ := (rmIsAppellHumbert P he.1 1 τ).le_dualLattice hu l hl
    have hscale (m : ℕ) (a b : RMComplexSpace F) : (rmAutomorphyForm e m τ).riemannForm a b = (m : ℝ) * (rmAutomorphyForm e 1 τ).riemannForm a b := by
      simp only [riemannForm_def, rmAutomorphyForm_apply, Nat.cast_one, mul_one, ← Finset.sum_sub_distrib, Complex.im_sum]; rw [mul_div_assoc']; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show ((Real.pi * (m : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (a w) * b w - ((Real.pi * (m : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (b w) * a w =
        (m : ℝ) • (((Real.pi * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (a w) * b w - ((Real.pi * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (b w) * a w) by rw [Complex.real_smul]; push_cast; ring, Complex.smul_im, smul_eq_mul]
    refine ⟨(r * n : ℤ) * k, ?_⟩; rw [hscale (r * r * n), show ((r * r * n : ℕ) : ℝ) * (rmAutomorphyForm e 1 τ).riemannForm u l = ((r * n : ℤ) : ℝ) * (rmAutomorphyForm e 1 τ).riemannForm (r • u) l by rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]; push_cast; ring, hk]; push_cast; ring
  · obtain ⟨k, hk⟩ := hu (r • l) hl.2; rw [map_nsmul, nsmul_eq_mul] at hk; exact ⟨k, by simpa using hk⟩
private lemma thetaShift_rmLevelThetaProduct_eq_prod (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (τ : HilbertHalfSpace F) {K : Type} [Fintype K] {p : K → 𝓞 F × 𝓞 F}
    (hp1 : ∑ l : K, (p l).1 * (p l).1 = (r : 𝓞 F)) (hp2 : ∑ l : K, (p l).1 * (p l).2 = 0) (μ : K → RMLevelIndex P e (r * r * n)) (u w z : RMComplexSpace F) :
    (r • rmAutomorphyForm e (r * r * n) τ).thetaShift u (rmLevelThetaProduct P e n r τ p μ w) z =
      ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).thetaShift (rmIntAction (p k).1 u) (rmLevelThetaCoord P e n r τ (μ k)) (rmIntAction (p k).1 z + rmIntAction (p k).2 w) := by
  have hsum_act (a : K → 𝓞 F) (v : RMComplexSpace F) : ∑ k : K, rmIntAction (a k) v = rmIntAction (∑ k : K, a k) v := by ext x; simp [rmIntAction, map_sum, Finset.sum_mul]
  have hnorm (z' : RMComplexSpace F) : ∑ k : K, rmAutomorphyForm e (r * r * n) τ (rmIntAction (p k).1 u) (rmIntAction (p k).1 z') = (r : ℂ) * rmAutomorphyForm e (r * r * n) τ u z' := by simp_rw [rmAutomorphyForm_rmIntAction_adj, ← rmIntAction_mul]; rw [← map_sum, hsum_act, hp1, rmIntAction_natCast, map_smul, smul_eq_mul]
  have horth : ∑ k : K, rmAutomorphyForm e (r * r * n) τ (rmIntAction (p k).1 u) (rmIntAction (p k).2 w) = 0 := by simp_rw [rmAutomorphyForm_rmIntAction_adj, ← rmIntAction_mul]; rw [← map_sum, hsum_act, hp2, show rmIntAction (0 : 𝓞 F) w = 0 by ext _; simp [rmIntAction], map_zero]
  simp only [rmLevelThetaProduct, thetaShift_apply_apply, FunLike.coe_smul, Pi.smul_apply, Finset.prod_mul_distrib, ← Complex.exp_sum, map_add]
  congr 1; congr 1; · simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, hnorm, horth]; ring
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [add_right_comm]
omit [NumberField.IsTotallyReal F] in
private lemma rmLevelIndexSmul_neg (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (c : 𝓞 F) (s : RMLevelIndex P e N) : rmLevelIndexSmul P e N c (-s) = -rmLevelIndexSmul P e N c s := by
  have hq {S : Submodule ℤ F} {L : Submodule ℤ S} (a : S ⧸ L) : Quotient.out (-a) + Quotient.out a ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero]; have h1 : Submodule.Quotient.mk (Quotient.out (-a)) = -a := Quotient.out_eq _; have h2 : Submodule.Quotient.mk (Quotient.out a) = a := Quotient.out_eq _
    change Submodule.mkQ L (Quotient.out (-a) + Quotient.out a) = 0; rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, h1, h2, neg_add_cancel]
  ext <;> refine eq_neg_iff_add_eq_zero.mpr ?_
  · change Submodule.mkQ _ _ + Submodule.mkQ _ _ = 0; rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) c (show (↑(Quotient.out (-s.1)) + ↑(Quotient.out s.1) : F) ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hq s.1)
    rw [Algebra.smul_def] at hsm; change (↑c * rmThetaLift P e N (-s).1 + ↑c * rmThetaLift P e N s.1 : F) ∈ rmLatIdeal0; rw [← mul_add]; simpa only [rmThetaLift, NumberField.RingOfIntegers.coe_eq_algebraMap, Prod.fst_neg, rmLatIdeal0, Submodule.restrictScalars_mem] using hsm
  · change Submodule.mkQ _ _ + Submodule.mkQ _ _ = 0; rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hsm := Submodule.smul_mem ((TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) c (show (↑(Quotient.out (-s.2)) + ↑(Quotient.out s.2) : F) ∈ ((TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from hq s.2)
    rw [Algebra.smul_def] at hsm; change (↑c * rmDualLift1 P e N (-s).2 + ↑c * rmDualLift1 P e N s.2 : F) ∈ rmLatIdeal1 P; rw [← mul_add]; simpa only [rmDualLift1, NumberField.RingOfIntegers.coe_eq_algebraMap, Prod.snd_neg, rmLatIdeal1, Submodule.restrictScalars_mem] using hsm
theorem rmLevelRiemann_relation (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (τ : HilbertHalfSpace F) {K : Type} [Fintype K] [Fintype (RMLevelIndex P e (r * r * n))]
    {p q : K → 𝓞 F × 𝓞 F}
    (hp1 : ∑ l : K, (p l).1 * (p l).1 = (r : 𝓞 F)) (hp2 : ∑ l : K, (p l).1 * (p l).2 = 0)
    (hq1 : ∑ l : K, (q l).1 * (q l).1 = (r : 𝓞 F)) (hq2 : ∑ l : K, (q l).1 * (q l).2 = 0)
    {μ μ' : K → RMLevelIndex P e (r * r * n)}
    (hsum : ∑ k : K, rmLevelIndexSmul P e (r * r * n) (p k).1 (μ k) =
      ∑ k : K, rmLevelIndexSmul P e (r * r * n) (q k).1 (μ' k))
    (w z : RMComplexSpace F) :
    ∃ (c : ℕ), 0 < c ∧
      (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
          rmLevelThetaProduct P e n r τ q μ' w 0 * rmLevelThetaProduct P e n r τ p μ w z =
        (c : ℂ) * ∑ s : RMLevelIndex P e (r * r * n),
          rmLevelThetaProduct P e n r τ p
            (fun k ↦ μ k - rmLevelIndexSmul P e (r * r * n) (p k).1 s) w 0 *
            rmLevelThetaProduct P e n r τ q
              (fun k ↦ μ' k + rmLevelIndexSmul P e (r * r * n) (q k).1 s) w z := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; let N := r * r * n; let B := rmAutomorphyForm e N τ; let χ := rmMultiplier e N τ; let Lr := rmRTorsionLattice P e n r τ; let M := Nat.card (RMLevelIndex P e N)
  have hL_le : rmLattice P τ ≤ Lr := fun l hl ↦ ⟨(rmIsAppellHumbert P he.1 N τ).le_dualLattice hl, by simpa [natCast_zsmul] using (rmLattice P τ).smul_mem (r : ℤ) hl⟩
  have h_disc : DiscreteTopology Lr := by
    have := rmLattice_discrete P τ; refine discreteTopology_iff_isOpen_singleton_zero.mpr ?_
    let f : Lr → rmLattice P τ := fun u ↦ ⟨(r : ℝ) • u.1, by rw [Nat.cast_smul_eq_nsmul ℝ]; exact u.2.2⟩
    exact (by ext ⟨u, hu⟩; simp [f, hr.pos.ne'] : f ⁻¹' {0} = {0}) ▸ (isOpen_discrete {0}).preimage (((continuous_const_smul (r : ℝ)).comp continuous_subtypeVal).subtype_mk _)
  have h_lat : IsZLattice ℝ Lr := ⟨top_le_iff.mp ((rmLattice_isZLattice P τ).span_top.symm.trans_le (Submodule.span_mono hL_le))⟩
  have hAH_Lr : IsAppellHumbert (L := Lr) B χ := ⟨rmAutomorphyForm_re_symm e N τ, fun l _ ↦ by simp only [χ, rmMultiplier, ← Complex.ofReal_sum, ← Complex.ofReal_mul, mul_right_comm _ Complex.I, Complex.norm_exp_ofReal_mul_I], fun l hl m hm ↦ by
    have hsc := rmMultiplier_semicharacter P he.1 n τ (r • l) hl.2 (r • m) hm.2
    rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℂ r, ← Nat.cast_smul_eq_nsmul ℂ r, ← Nat.cast_smul_eq_nsmul ℂ r, rmMultiplier_smul_r, rmMultiplier_smul_r, rmMultiplier_smul_r] at hsc; simpa only [riemannForm_def, ← Nat.cast_smul_eq_nsmul ℂ r, rmAutomorphyForm_smul_r] using hsc⟩
  have hdual : (r • B).dualLattice (L := Lr) = rmDualLattice P e N τ := rmRTorsionLattice_dualLattice P he hr τ; let t := ∑ k : K, rmLevelIndexSmul P e N (p k).1 (μ k)
  have hdatum : IsAppellHumbert (L := Lr) (r • B) (fun l ↦ (χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t)) := (hAH_Lr.nsmul r).mul_riemannPhase (rmLevelLift P e N τ t) B
  have hpos : IsPosRiemann (r • B) := (rmAutomorphyForm_isPosRiemann he.2.1 hN0 τ).nsmul hr.pos.ne'
  have hphase_sum {a : K → 𝓞 F} {ν : K → RMLevelIndex P e N} (htν : ∑ k : K, rmLevelIndexSmul P e N (a k) (ν k) = t) {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e N τ) :
      (∑ k : K, B.riemannForm (rmIntAction (a k) u) (rmLevelLift P e N τ (ν k))) - B.riemannForm u (rmLevelLift P e N τ t) ∈ Set.range (Int.cast : ℤ → ℝ) := by
    have h1 (k : K) : B.riemannForm (rmIntAction (a k) u) (rmLevelLift P e N τ (ν k)) = B.riemannForm u (rmIntAction (a k) (rmLevelLift P e N τ (ν k))) := by
      simp only [riemannForm_def]; congr 3; exact rmAutomorphyForm_rmIntAction_adj e N τ (a k) u _; exact (rmAutomorphyForm_rmIntAction_adj e N τ (a k) _ u).symm
    simp_rw [h1, ← map_sum, ← map_sub]; obtain ⟨m, hm⟩ := hu _ (htν ▸ rmLevelLift_linComb_sub_mem P e N τ a ν); exact ⟨m, hm.symm⟩
  have hmem {a : K → 𝓞 F × 𝓞 F} (ha1 : ∑ k : K, (a k).1 * (a k).1 = (r : 𝓞 F)) (ha2 : ∑ k : K, (a k).1 * (a k).2 = 0) {ν : K → RMLevelIndex P e N} (htν : ∑ k : K, rmLevelIndexSmul P e N (a k).1 (ν k) = t) :
      rmLevelThetaProduct P e n r τ a ν w ∈ (r • B).thetaSpace (L := Lr) (fun l ↦ (χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t)) := by
    refine ⟨?_, fun l hl z' ↦ ?_⟩
    · have hdiff_k (k : K) : Differentiable ℂ fun z' ↦ rmLevelThetaCoord P e n r τ (ν k) (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) :=
        (((differentiable_thetaShift B (rmLevelLift P e N τ (ν k)) ((rmThetaCoord_differentiable P he.2.1 hn.pos.ne' τ 0).comp (differentiable_id.const_smul (r : ℂ)))).const_smul _).comp ((rmIntAction (a k).1).differentiable.add_const _))
      classical
      have hdiff : ∀ s : Finset K, Differentiable ℂ fun z' ↦ ∏ k ∈ s, rmLevelThetaCoord P e n r τ (ν k) (rmIntAction (a k).1 z' + rmIntAction (a k).2 w) :=
        fun s ↦ Finset.induction_on s (by simp [differentiable_const]) fun k s hk ih ↦ by simp_rw [Finset.prod_insert hk]; exact (hdiff_k k).mul ih
      exact hdiff Finset.univ
    · have hshift : (r • B).thetaShift l (rmLevelThetaProduct P e n r τ a ν w) = ((χ ^ r) l * B.riemannPhase l (rmLevelLift P e N τ t)) • rmLevelThetaProduct P e n r τ a ν w := by
        ext z'; rw [thetaShift_rmLevelThetaProduct_eq_prod P e n r τ ha1 ha2 ν l w z']
        have hfk (k : K) : B.thetaShift (rmIntAction (a k).1 l) (rmLevelThetaCoord P e n r τ (ν k)) = (χ (rmIntAction (a k).1 l) * B.riemannPhase (rmIntAction (a k).1 l) (rmLevelLift P e N τ (ν k))) • rmLevelThetaCoord P e n r τ (ν k) := by
          have hrl : r • rmIntAction (a k).1 l ∈ rmLattice P τ := by rw [← Nat.cast_smul_eq_nsmul ℂ r, ← map_smul, Nat.cast_smul_eq_nsmul ℂ r]; exact rmIntAction_mem_rmLattice P τ (a k).1 hl.2
          rw [rmLevelThetaCoord, map_smul, hAH_Lr.thetaShift_comm, rmLagTheta0_thetaShift P he hn τ hrl, map_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
        dsimp only [B, N, χ] at hfk ⊢; simp_rw [hfk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, rmMultiplier_rmIntAction_prod e (r * r * n) τ ha1 l]; obtain ⟨m, hm⟩ := hphase_sum htν hl.1
        have hph : ∏ k : K, (rmAutomorphyForm e (r * r * n) τ).riemannPhase (rmIntAction (a k).1 l) (rmLevelLift P e (r * r * n) τ (ν k)) = (rmAutomorphyForm e (r * r * n) τ).riemannPhase l (rmLevelLift P e (r * r * n) τ t) := by
          simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_sum]; rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← Finset.mul_sum, ← mul_sub, ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← hm, Complex.ofReal_intCast, mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I]
        rw [hph]; simp [rmLevelThetaProduct]
      have hz := congrFun hshift z'; rw [thetaShift_apply_apply, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at hz; simpa [mul_left_comm, mul_assoc] using hz
  have hshift_prod {a : K → 𝓞 F × 𝓞 F} (ha1 : ∑ k : K, (a k).1 * (a k).1 = (r : 𝓞 F)) (ha2 : ∑ k : K, (a k).1 * (a k).2 = 0) {ν : K → RMLevelIndex P e N} (htν : ∑ k : K, rmLevelIndexSmul P e N (a k).1 (ν k) = t)
      {u : RMComplexSpace F} (hu : u ∈ rmDualLattice P e N τ) {s' : RMLevelIndex P e N} (hsub : u - rmLevelLift P e N τ s' ∈ rmLattice P τ) (z' : RMComplexSpace F) :
      (r • B).thetaShift u (rmLevelThetaProduct P e n r τ a ν w) z' = (rmRescaledMult P e n r τ u ^ r * Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm u (rmLevelLift P e N τ t) : ℂ))) *
        rmLevelThetaProduct P e n r τ a (fun k ↦ ν k + rmLevelIndexSmul P e N (a k).1 s') w z' := by
    rw [thetaShift_rmLevelThetaProduct_eq_prod P e n r τ ha1 ha2 ν u w z']
    have hk (k : K) : B.thetaShift (rmIntAction (a k).1 u) (rmLevelThetaCoord P e n r τ (ν k)) = (rmRescaledMult P e n r τ (rmIntAction (a k).1 u) *
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (rmIntAction (a k).1 u) (rmLevelLift P e N τ (ν k)) : ℂ))) • rmLevelThetaCoord P e n r τ (ν k + rmLevelIndexSmul P e N (a k).1 s') := by
      have huk_sub : rmIntAction (a k).1 u - rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s') ∈ rmLattice P τ := by
        rw [show rmIntAction (a k).1 u - rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s') = rmIntAction (a k).1 (u - rmLevelLift P e N τ s') + (rmIntAction (a k).1 (rmLevelLift P e N τ s') - rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s')) by rw [map_sub]; abel]
        exact add_mem (rmIntAction_mem_rmLattice P τ (a k).1 hsub) (by simpa using rmLevelLift_linComb_sub_mem P e N τ (K := Unit) (fun _ ↦ (a k).1) (fun _ ↦ s'))
      have huk : rmIntAction (a k).1 u ∈ rmDualLattice P e N τ := by rw [← sub_add_cancel (rmIntAction (a k).1 u) (rmLevelLift P e N τ (rmLevelIndexSmul P e N (a k).1 s'))]; exact add_mem ((rmIsAppellHumbert P he.1 N τ).le_dualLattice huk_sub) (rmLevelLift_mem_rmDualLattice P he hN0 τ _)
      simpa only [add_comm] using rmLevelThetaCoord_thetaShift_of_sub_mem P he hn hr τ huk huk_sub
    dsimp only [B, N] at hk ⊢; simp_rw [hk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    have hrm : ∏ k : K, rmRescaledMult P e n r τ (rmIntAction (a k).1 u) = rmRescaledMult P e n r τ u ^ r := by simp only [rmRescaledMult, Finset.prod_pow, rmMultiplier_rmIntAction_prod e (r * r * n) τ ha1 u]; ring
    obtain ⟨m, hm⟩ := hphase_sum htν hu
    have hexp : ∏ k : K, Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm (rmIntAction (a k).1 u) (rmLevelLift P e (r * r * n) τ (ν k)) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * ((rmAutomorphyForm e (r * r * n) τ).riemannForm u (rmLevelLift P e (r * r * n) τ t) : ℂ)) := by
      simp only [← Complex.exp_sum, ← Finset.mul_sum]; rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, ← mul_sub, ← Complex.ofReal_sum, ← Complex.ofReal_sub, ← hm,
        Complex.ofReal_intCast, show (-2 : ℂ) * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (m : ℂ) = (-(((M / 2 : ℕ) : ℤ) * m) : ℤ) * (2 * Real.pi * Complex.I) by simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hrm, hexp]; simp [rmLevelThetaProduct]
  let pt (s : RMLevelIndex P e N) : (r • B).dualLattice (L := Lr) := ⟨rmLevelLift P e N τ s, hdual.ge (rmLevelLift_mem_rmDualLattice P he hN0 τ s)⟩
  have h_perm (u : (r • B).dualLattice (L := Lr)) : ∃ e' : RMLevelIndex P e N ≃ RMLevelIndex P e N, ∀ s, ↑(u + pt s - pt (e' s)) ∈ Lr := by
    obtain ⟨x, hx0, hx1, hxu⟩ := exists_periodMap_of_mem_rmDualLattice P he hn hr τ (hdual.le u.2); let su : RMLevelIndex P e N := (Submodule.Quotient.mk ⟨x 0, hx0⟩, Submodule.Quotient.mk ⟨x 1, hx1⟩); refine ⟨Equiv.addLeft su, fun s ↦ hL_le ?_⟩
    rw [show ((u + pt s - pt (Equiv.addLeft su s) : (r • B).dualLattice (L := Lr)) : RMComplexSpace F) = (u.1 - rmLevelLift P e N τ su) + (rmLevelLift P e N τ su + rmLevelLift P e N τ s - rmLevelLift P e N τ (su + s)) by dsimp [pt]; abel]
    exact add_mem (hxu ▸ rmPeriodMap_sub_rmLevelLift_mem P e N τ hx0 hx1) (rmLevelLift_add_sub_mem P e N τ su s)
  have h_appell := hdatum.sum_shift_mul_shift (hp := hpos) (RMLevelIndex P e N) pt h_perm ⟨_, hmem hq1 hq2 hsum.symm⟩ ⟨_, hmem hp1 hp2 rfl⟩ 0 z
  have hfin : Finite (↥(r • B).dualLattice ⧸ Lr.toAddSubgroup.addSubgroupOf (r • B).dualLattice.toAddSubgroup) := hdatum.finite_dualLattice_quotient
  refine ⟨(Lr.toAddSubgroup.relIndex ((r • B).dualLattice (L := Lr)).toAddSubgroup).sqrt, Nat.sqrt_pos.mpr Nat.card_pos, ?_⟩; rw [← h_appell]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg_sub : -(pt s : RMComplexSpace F) - rmLevelLift P e N τ (-s) ∈ rmLattice P τ := by simpa [pt, rmLevelLift_zero, sub_eq_add_neg, add_comm] using neg_mem (rmLevelLift_add_sub_mem P e N τ (-s) s)
  have hp_sh := hshift_prod hp1 hp2 rfl (neg_mem (hdual.le (pt s).2)) hneg_sub 0; have hq_sh := hshift_prod hq1 hq2 hsum.symm (hdual.le (pt s).2) (by rw [sub_self]; exact zero_mem _) z
  have hneg_mult : rmRescaledMult P e n r τ (-pt s) = rmRescaledMult P e n r τ (pt s) := by simp only [rmRescaledMult, rmMultiplier, rmCoordX, rmCoordY, Pi.neg_apply, Complex.neg_im, Complex.neg_re]; congr 3; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hmult_sq : rmRescaledMult P e n r τ (pt s) ^ r * rmRescaledMult P e n r τ (pt s) ^ r = 1 := by rw [← mul_pow, ← sq, rmRescaledMult_sq_eq_one P he hn hr τ (hdual.le (pt s).2), one_pow]
  have hexp_cancel : Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (-pt s) (rmLevelLift P e N τ t) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (B.riemannForm (pt s) (rmLevelLift P e N τ t) : ℂ)) = 1 := by rw [← Complex.exp_add]; simp [map_neg]
  have hrearr (a b c d e : ℂ) : a * b * c * (a * d * e) = (a * a) * (b * d) * (c * e) := by ring
  change (r • B).thetaShift (-(pt s : RMComplexSpace F)) (rmLevelThetaProduct P e n r τ p μ w) 0 * (r • B).thetaShift (pt s : RMComplexSpace F) (rmLevelThetaProduct P e n r τ q μ' w) z = _
  rw [hp_sh, hq_sh, hneg_mult]; simp_rw [rmLevelIndexSmul_neg, ← sub_eq_add_neg]; rw [hrearr, hmult_sq, hexp_cancel, one_mul, one_mul]
end Lib.HilbertModularForms.Geometry.Engine
