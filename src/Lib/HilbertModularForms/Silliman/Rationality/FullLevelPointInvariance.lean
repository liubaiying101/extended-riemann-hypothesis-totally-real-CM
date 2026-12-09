module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugClosures
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Full-Level Theta Projective Invariance

Proves for all totally real `F`:
1. `rmLevelClosure_point_smul`: full-level projective invariance `C.point (γ • τ) = C.point τ`
   at all `ω : RMLevelIndex P e (r ^ i * (r * r * n))` for every
   `γ ∈ rmThetaCongSubgroup P e n (r ^ i * r)`.
2. `rmThetaCongSubgroup_pow_le`: subgroup inclusion
   `rmThetaCongSubgroup P e n (r ^ i * r) ≤ rmThetaCongSubgroup P e n r`.
3. `rmAugLevelClosure_point_smul`: augmented full-level projective invariance
   `C_aug.point (γ • τ) = C_aug.point τ` for every `γ ∈ rmThetaCongSubgroup P e n (r ^ i * r)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Finset Limits NumberField NumberField.InfinitePlace
  Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section FullLevelPointInvariance

private lemma rmLevelThetaCoord_levelLift_eq_rescaled_rmThetaAb
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
    let x₀ : F := if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1
    let x₁ : F := if ω.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) ω.2
    let u (τ : HilbertHalfSpace F) : ℂ :=
      (rmGaussFactor e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹ *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
            ((realEmb w x₀ : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w x₀ : ℂ) * (realEmb w x₁ : ℂ)))
    ∃ (C_s : ℂ) (a b : F),
      a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 ∧
      ∀ τ : HilbertHalfSpace F,
        u τ * rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) =
          C_s * rmThetaAb e n a b τ := by
  intro x₀ x₁ u
  let y₀ : F := if s.1 = 0 then 0 else rmThetaLift P e (r * r * n) s.1
  let y₁ : F := if s.2 = 0 then 0 else rmDualLift1 P e (r * r * n) s.2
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
  refine ⟨(rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]))⁻¹ * Complex.exp (-Φ_xy),
    (r : F) * (x₀ + y₀), (r : F) * (x₁ + y₁), ha_mem, hb_mem, fun τ ↦ ?_⟩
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

/-- **Full-level projective invariance of `RMLevelClosure.point` at ALL `ω`:**
for every `γ ∈ rmThetaCongSubgroup P e n (r ^ i * r)` and every `τ : ℍ^F`,
`C.point (γ • τ) = C.point τ`. -/
theorem rmLevelClosure_point_smul {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (C : RMLevelClosure P he hn hr hr1 i ιO)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n (r ^ i * r)) (τ : HilbertHalfSpace F) :
    C.point (γ • τ) = C.point τ := by
  have hr_big : Odd (r ^ i * r) := (hr.pow).mul hr
  have hr_big1 : 1 < r ^ i * r := by
    have : 1 ≤ r ^ i := Nat.one_le_pow i r hr.pos
    nlinarith
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  obtain ⟨μ, hμ_ne, -, hμ⟩ := rmThetaAb_exists_uniform_mul he hn hr_big hr_big1 hγ τ
  refine C.hom_ext fun ω ↦ ?_
  rw [C.point_comp_proj, C.point_comp_proj]
  apply Over.OverMorphism.ext
  let x₀ : F := if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1
  let x₁ : F := if ω.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) ω.2
  let u (z : HilbertHalfSpace F) : ℂ :=
    (rmGaussFactor e (r * r * n) z (rmLevelLift P e (r ^ i * (r * r * n)) z ω))⁻¹ *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
          ((realEmb w x₀ : ℂ) ^ 2 * (z w : ℂ) + 2 * (realEmb w x₀ : ℂ) * (realEmb w x₁ : ℂ)))
  have hu_ne (z : HilbertHalfSpace F) : u z ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hcoord_eq : (μ⁻¹ * u (γ • τ)) •
      (fun s ↦ rmLevelThetaCoord P e n r (γ • τ) s (rmLevelLift P e (r ^ i * (r * r * n)) (γ • τ) ω)) =
      u τ • (fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
    ext s
    obtain ⟨C_s, a, b, ha, hb, hC_s⟩ :=
      rmLevelThetaCoord_levelLift_eq_rescaled_rmThetaAb P he hn.pos.ne' hr.pos.ne' i ω s
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, hC_s (γ • τ), hC_s τ,
      hμ (by push_cast; exact ha) (by push_cast; exact hb)]
    field_simp [hμ_ne]
  have hc1 := (rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ιO ω (γ • τ)).smul
    (mul_ne_zero (inv_ne_zero hμ_ne) (hu_ne (γ • τ))).isUnit
  rw [hcoord_eq] at hc1
  have hc2 := (rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ιO ω τ).smul (hu_ne τ).isUnit
  exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords
    (by
      have hw1 := Over.w (rmLevelCoordPoint P he hn hr hr1 i ιO ω (γ • τ))
      have hw2 := Over.w (rmLevelCoordPoint P he hn hr hr1 i ιO ω τ)
      dsimp at hw1 hw2; rw [hw1, hw2])
    hc1 hc2 (LineBundle.exists_landsIn _ _)

omit [NumberField.IsTotallyReal F] in
/-- Subgroup inclusion `rmThetaCongSubgroup P e n (r ^ i * r) ≤ rmThetaCongSubgroup P e n r`. -/
lemma rmThetaCongSubgroup_pow_le (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ) :
    rmThetaCongSubgroup P e n (r ^ i * r) ≤ rmThetaCongSubgroup P e n r := by
  intro γ ⟨v, hdet, ⟨a₀, d₀, ha₀, hd₀⟩, hb, hc⟩
  have hfac : ((8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree P e : ℕ) : F) =
      ((8 * (r * r * n) * polDegree P e : ℕ) : F) * (((r ^ i * r ^ i : ℕ) : 𝓞 F) : F) := by
    push_cast; ring
  have hsmul {I : FractionalIdeal (𝓞 F)⁰ F} {x : F}
      (hx : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰
        ((8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree P e : ℕ) : F) * I) :
      x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) * I := by
    rw [FractionalIdeal.mem_singleton_mul] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨(((r ^ i * r ^ i : ℕ) : 𝓞 F) • y), (I : Submodule (𝓞 F) F).smul_mem _ hy, ?_⟩
    rw [hfac, Algebra.smul_def]; ring
  refine ⟨v, hdet, ⟨((r ^ i * r ^ i : ℕ) : 𝓞 F) * a₀, ((r ^ i * r ^ i : ℕ) : 𝓞 F) * d₀, ?_, ?_⟩,
    hsmul hb, hsmul hc⟩
  · rw [ha₀, hfac]; simp only [map_mul, map_natCast]; ring
  · rw [hd₀, hfac]; simp only [map_mul, map_natCast]; ring

/-- **Full-level projective invariance of `RMAugLevelClosure.point`:**
for every `γ ∈ rmThetaCongSubgroup P e n (r ^ i * r)`, `C_aug.point (γ • τ) = C_aug.point τ`. -/
theorem rmAugLevelClosure_point_smul {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0) {γ : GL (Fin 2) F}
    (hγ : γ ∈ rmThetaCongSubgroup P e n (r ^ i * r)) (τ : HilbertHalfSpace F) :
    C_aug.point (γ • τ) = C_aug.point τ := by
  refine C_aug.hom_ext fun b ↦ ?_
  rcases b with _ | _
  · rw [C_aug.point_comp_proj, C_aug.point_comp_proj]
    exact rmLevelClosure_point_smul C hγ τ
  · rw [C_aug.point_comp_proj, C_aug.point_comp_proj]
    exact rmAugNullClosure_point_smul C0 (rmThetaCongSubgroup_pow_le P e n r i hγ) τ

end FullLevelPointInvariance

end Lib.HilbertModularForms.Silliman.Rationality
