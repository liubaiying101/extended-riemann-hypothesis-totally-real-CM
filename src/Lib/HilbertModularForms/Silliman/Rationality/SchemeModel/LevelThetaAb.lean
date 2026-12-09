module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic

/-!
# Level Theta Coordinates as Classical Theta Constants (`SchemeModel.LevelThetaAb`)

Public, explicit form of the rescaling identity behind `rmLevelClosure_point_smul`: the level
theta coordinate `θ_s` at the level point `ω` is, up to the `s`-independent factor `u_ω(τ)` and a
nonzero constant `C_s`, the classical theta constant `rmThetaAb e n a b` with characteristics
`a = r (x₀ + y₀)`, `b = r (x₁ + y₁)`, where `(x₀, x₁)` and `(y₀, y₁)` are the rational lifts of
`ω` and `s`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Finset Limits NumberField NumberField.InfinitePlace
  Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Level theta coordinates are rescaled theta constants (explicit form).** With
`(x₀, x₁)`, `(y₀, y₁)` the rational lifts of `ω`, `s` and `u_ω(τ)` the `s`-independent factor,
`u_ω(τ) · θ_s(τ)(lift_τ ω) = C_s · rmThetaAb e n (r (x₀ + y₀)) (r (x₁ + y₁)) τ` with `C_s ≠ 0`
independent of `τ`, and the characteristics lie in `(2 r^i r n e)⁻¹ P × (2 r^i r n e)⁻¹ 𝔡⁻¹`. -/
theorem rmLevelThetaCoord_levelLift_eq_rmThetaAb
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
    let x₀ : F := if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1
    let x₁ : F := if ω.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) ω.2
    let y₀ : F := if s.1 = 0 then 0 else rmThetaLift P e (r * r * n) s.1
    let y₁ : F := if s.2 = 0 then 0 else rmDualLift1 P e (r * r * n) s.2
    let u (τ : HilbertHalfSpace F) : ℂ :=
      (rmGaussFactor e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹ *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
            ((realEmb w x₀ : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w x₀ : ℂ) * (realEmb w x₁ : ℂ)))
    (r : F) * (x₀ + y₀) ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      (r : F) * (x₁ + y₁) ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 ∧
      ∃ C_s : ℂ, C_s ≠ 0 ∧ ∀ τ : HilbertHalfSpace F,
        u τ * rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) =
          C_s * rmThetaAb e n ((r : F) * (x₀ + y₀)) ((r : F) * (x₁ + y₁)) τ := by
  intro x₀ x₁ y₀ y₁ u
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hri0 : (r : F) ^ i ≠ 0 := pow_ne_zero i hr0
  have hx0_mem : x₀ ∈ rmDualIdeal0 P e (r ^ i * (r * r * n)) := by
    dsimp [x₀]; split_ifs <;> [exact zero_mem _; exact rmThetaLift_mem P e _ ω.1]
  have hx1_mem : x₁ ∈ rmDualIdeal1 e (r ^ i * (r * r * n)) := by
    dsimp [x₁]; split_ifs <;> [exact zero_mem _; exact (Quotient.out ω.2 : rmDualIdeal1 e _).2]
  have hy0_mem : y₀ ∈ rmDualIdeal0 P e (r * r * n) := by
    dsimp [y₀]; split_ifs <;> [exact zero_mem _; exact rmThetaLift_mem P e _ s.1]
  have hy1_mem : y₁ ∈ rmDualIdeal1 e (r * r * n) := by
    dsimp [y₁]; split_ifs <;> [exact zero_mem _; exact (Quotient.out s.2 : rmDualIdeal1 e _).2]
  have ha_mem : (r : F) * (x₀ + y₀) ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx0_mem hy0_mem
    obtain ⟨px, hpx, hpx_eq⟩ := hx0_mem; obtain ⟨py, hpy, hpy_eq⟩ := hy0_mem
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨(2 : 𝓞 F) • px + ((2 * r ^ i : ℕ) : 𝓞 F) • py,
      (P : Submodule (𝓞 F) F).add_mem ((P : Submodule (𝓞 F) F).smul_mem _ hpx)
        ((P : Submodule (𝓞 F) F).smul_mem _ hpy), ?_⟩
    rw [hpx_eq, hpy_eq, Algebra.smul_def, Algebra.smul_def, map_ofNat, map_natCast]
    push_cast; field_simp [he0, hn0, hr0, hri0]
  have hb_mem : (r : F) * (x₁ + y₁) ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 := by
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx1_mem hy1_mem
    obtain ⟨dx, hdx, hdx_eq⟩ := hx1_mem; obtain ⟨dy, hdy, hdy_eq⟩ := hy1_mem
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨(2 : 𝓞 F) • dx + ((2 * r ^ i : ℕ) : 𝓞 F) • dy,
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
        ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hdx)
        ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hdy), ?_⟩
    rw [hdx_eq, hdy_eq, Algebra.smul_def, Algebra.smul_def, map_ofNat, map_natCast]
    push_cast; field_simp [he0, hn0, hr0, hri0]
  let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let Φ_xy : ℂ := Real.pi * Complex.I * ∑ w : InfinitePlace F,
    (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
      (2 * (realEmb w x₀ : ℂ) * (realEmb w y₁ : ℂ) + (realEmb w y₀ : ℂ) * (realEmb w y₁ : ℂ))
  refine ⟨ha_mem, hb_mem,
    (rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]))⁻¹ * Complex.exp (-Φ_xy),
    mul_ne_zero (inv_ne_zero (by
      unfold rmRescaledMult rmMultiplier; exact pow_ne_zero _ (Complex.exp_ne_zero _)))
      (Complex.exp_ne_zero _), fun τ ↦ ?_⟩
  have hmult : rmRescaledMult P e n r τ (rmPeriodMap τ ![y₀, y₁]) =
      rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]) := by
    simp only [rmRescaledMult, rmMultiplier_rmPeriodMap_const e (r * r * n) τ τ₀ ![y₀, y₁]]
  have hgauss_smul (v : RMComplexSpace F) :
      rmGaussFactor e n τ ((r : ℂ) • v) = rmGaussFactor e (r * r * n) τ v := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hlift_x : rmLevelLift P e (r ^ i * (r * r * n)) τ ω = rmPeriodMap τ ![x₀, x₁] := rfl
  have hlift_y : rmLevelLift P e (r * r * n) τ s = rmPeriodMap τ ![y₀, y₁] := rfl
  have hcancel :
      (rmGaussFactor e (r * r * n) τ (rmPeriodMap τ ![x₀, x₁]))⁻¹ *
        (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ (rmPeriodMap τ ![y₀, y₁]) (rmPeriodMap τ ![x₀, x₁]) +
          rmAutomorphyForm e (r * r * n) τ (rmPeriodMap τ ![y₀, y₁]) (rmPeriodMap τ ![y₀, y₁]) / 2)) *
          rmGaussFactor e (r * r * n) τ (rmPeriodMap τ ![x₀, x₁] + rmPeriodMap τ ![y₀, y₁])) =
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w y₀ : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap τ ![x₀, x₁] w + rmPeriodMap τ ![y₀, y₁] w / 2)) := by
    rw [rmGaussFactor_add]
    have hnz : rmGaussFactor e (r * r * n) τ (rmPeriodMap τ ![x₀, x₁]) ≠ 0 := Complex.exp_ne_zero _
    rw [show ∀ a b : ℂ, (rmGaussFactor e (r * r * n) τ (rmPeriodMap τ ![x₀, x₁]))⁻¹ *
        (a * (b * rmGaussFactor e (r * r * n) τ (rmPeriodMap τ ![x₀, x₁]))) = a * b from
      fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by
      rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
    have hconj : rmPeriodMap τ ![y₀, y₁] w - starRingEnd ℂ (rmPeriodMap τ ![y₀, y₁] w) =
        (realEmb w y₀ : ℂ) * (2 * Complex.I * ((τ w).im : ℂ)) := by
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, htau, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [show -(↑(Real.pi * ↑(r * r * n) * realEmb w e / (τ w).im) * starRingEnd ℂ (rmPeriodMap τ ![y₀, y₁] w) *
            rmPeriodMap τ ![x₀, x₁] w + ↑(Real.pi * ↑(r * r * n) * realEmb w e / (τ w).im) *
            starRingEnd ℂ (rmPeriodMap τ ![y₀, y₁] w) * rmPeriodMap τ ![y₀, y₁] w / 2) +
          ↑(Real.pi * ↑(r * r * n) * realEmb w e / (τ w).im) *
            (rmPeriodMap τ ![y₀, y₁] w * rmPeriodMap τ ![x₀, x₁] w + rmPeriodMap τ ![y₀, y₁] w ^ 2 / 2) =
        ↑(Real.pi * ↑(r * r * n) * realEmb w e / (τ w).im) *
          ((rmPeriodMap τ ![y₀, y₁] w - starRingEnd ℂ (rmPeriodMap τ ![y₀, y₁] w)) *
            (rmPeriodMap τ ![x₀, x₁] w + rmPeriodMap τ ![y₀, y₁] w / 2)) by ring, hconj]
    push_cast; field_simp [him]
  obtain ⟨m₀, hm₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
  have hθ0 : rmClassicalTheta e n τ (rmThetaLift P e n 0)
        ((r : ℂ) • (rmPeriodMap τ ![x₀, x₁] + rmPeriodMap τ ![y₀, y₁])) =
      rmClassicalTheta e n τ 0 ((r : ℂ) • (rmPeriodMap τ ![x₀, x₁] + rmPeriodMap τ ![y₀, y₁])) := by
    change (m₀ : F) = rmThetaLift P e n 0 at hm₀; rw [← hm₀, ← zero_add (m₀ : F), rmClassicalTheta_add_int]
  dsimp only [u]
  simp only [rmLevelThetaCoord, hlift_x, hlift_y, hmult, Pi.smul_apply, smul_eq_mul,
    New.thetaShift_apply_apply, rmLagTheta0, rmThetaCoord, hgauss_smul, hθ0]
  have hrearr :
      ∀ (G_x E_x R_y E_a G_xy T : ℂ),
        G_x * E_x * (R_y * (E_a * (G_xy * T))) = R_y * (E_x * (G_x * (E_a * G_xy))) * T := by
    intros; ring
  rw [hrearr, hcancel]
  simp only [mul_assoc]
  congr 1; unfold rmThetaAb rmClassicalTheta
  rw [← mul_assoc, ← Complex.exp_add,
    ← (summable_rmThetaTerm he.2.1 hn τ 0 ((r : ℂ) • (rmPeriodMap τ ![x₀, x₁] + rmPeriodMap τ ![y₀, y₁]))).tsum_mul_left,
    ← (summable_rmThetaTerm he.2.1 hn τ ((r : F) * (x₀ + y₀))
      (fun w ↦ (realEmb w ((r : F) * (x₁ + y₁)) : ℂ))).tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [rmThetaTerm, rmThetaTerm, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [Φ_xy, Pi.smul_apply, Pi.add_apply, smul_eq_mul, rmPeriodMap, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_add, map_mul, map_natCast, map_zero]; push_cast; ring

end Lib.HilbertModularForms.Silliman.Rationality
