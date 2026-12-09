module

public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepPoint
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelThetaAb
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Henselian.Basic

/-!
# Level Theta Ratio Forms Separate Moduli Points (`SchemeModel.LevelSepForms`)

For a pair `c = (s, ω)` of a theta index `s` and a level point `ω`, the level theta coordinate
`θ_s(τ)(lift_τ ω)` is, up to an `s`-independent unit `u_ω(τ)` and a nonzero constant, the classical
theta constant `rmLevelAbFun c = rmThetaAb e n a_c b_c`. This file provides:

1. `rmLevelAbFun`, `isHolomorphic_rmLevelAbFun`, `exists_rmLevelAbFun_const`.
2. `rmLevelRatioForm c c' = Θ_c · Θ_{c'}^{N-1}` (`N = 4 · 2^g`), a weight-`2 · 2^g` form for
   `augThetaLevelGroup P cl e n (r ^ i * r)` (`slash_rmLevelRatioForm`, `rmLevelRatioForm_mem`).
3. `levelCoord_proportional_of_rmLevelRatioForm_eq`: equality of all `rmLevelRatioForm` values at
   `τ₁`, `τ₂` up to one common scalar forces proportionality of the level theta coordinates.
4. `exists_gammaPrincipal_one_smul_eq_of_rmLevelRatioForm_eq`: hence `X.ηU τ₁ = X.ηU τ₂` and
   `τ₁ ∈ GammaPrincipal P 1 cl • τ₂`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli TauCeti TauCeti.HilbertModular
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section AbFun

/-- First characteristic `a_c = r (x₀ + y₀)` of the pair `c = (s, ω)`. -/
def rmLevelAbChar0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (c : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) : F :=
  (r : F) * ((if c.2.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) c.2.1) +
    (if c.1.1 = 0 then 0 else rmThetaLift P e (r * r * n) c.1.1))

/-- Second characteristic `b_c = r (x₁ + y₁)` of the pair `c = (s, ω)`. -/
def rmLevelAbChar1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (c : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) : F :=
  (r : F) * ((if c.2.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) c.2.2) +
    (if c.1.2 = 0 then 0 else rmDualLift1 P e (r * r * n) c.1.2))

/-- The classical theta constant `Θ_c = rmThetaAb e n a_c b_c` attached to `c = (s, ω)`. -/
def rmLevelAbFun (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (c : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
    HilbertHalfSpace F → ℂ :=
  fun τ ↦ rmThetaAb e n (rmLevelAbChar0 P e n r i c) (rmLevelAbChar1 P e n r i c) τ

/-- The `s`-independent nonvanishing factor `u_ω(τ)`. -/
def rmLevelUnitFactor (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) : ℂ :=
  (rmGaussFactor e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹ *
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
        ((realEmb w (if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1) : ℂ) ^ 2 *
            (τ w : ℂ) +
          2 * (realEmb w (if ω.1 = 0 then 0 else rmThetaLift P e (r ^ i * (r * r * n)) ω.1) : ℂ) *
            (realEmb w (if ω.2 = 0 then 0 else rmDualLift1 P e (r ^ i * (r * r * n)) ω.2) : ℂ)))

theorem rmLevelUnitFactor_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
    rmLevelUnitFactor P e n r i ω τ ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

/-- The characteristics `(a_c, b_c)` lie in `(2 r^i r n e)⁻¹ P × (2 r^i r n e)⁻¹ 𝔡⁻¹`. -/
theorem rmLevelAbChar_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (i : ℕ)
    (c : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
    rmLevelAbChar0 P e n r i c ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      rmLevelAbChar1 P e n r i c ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ i * r) * n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 :=
  ⟨(rmLevelThetaCoord_levelLift_eq_rmThetaAb P he hn hr i c.2 c.1).1,
    (rmLevelThetaCoord_levelLift_eq_rmThetaAb P he hn hr i c.2 c.1).2.1⟩

/-- `u_ω(τ) · θ_s(τ)(lift_τ ω) = C · Θ_{(s, ω)}(τ)` with `C ≠ 0` independent of `τ`. -/
theorem exists_rmLevelAbFun_const (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ τ : HilbertHalfSpace F,
      rmLevelUnitFactor P e n r i ω τ *
          rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) =
        C * rmLevelAbFun P e n r i (s, ω) τ :=
  (rmLevelThetaCoord_levelLift_eq_rmThetaAb P he hn hr i ω s).2.2

/-- Every classical theta constant `τ ↦ rmThetaAb e n a b τ` is holomorphic on `ℍ^F`. -/
theorem isHolomorphic_rmThetaAb {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ}
    (hn : n ≠ 0) (a b : F) : IsHolomorphic (fun τ : HilbertHalfSpace F ↦ rmThetaAb e n a b τ) := by
  intro z₀ hz₀
  have han := rmClassicalTheta_periodMap_analyticAt_tau he hn 1 a ![0, b] hz₀
  have heq : (fun τ : InfinitePlace F → ℂ ↦
      let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
      rmClassicalTheta e n hτ a (((1 : ℕ) : ℂ) • rmPeriodMap hτ ![0, b])) =
      fun τ : InfinitePlace F → ℂ ↦
        rmThetaAb e n a b (fun w ↦ UpperHalfPlane.ofComplex (τ w)) := by
    ext τ
    dsimp only [rmThetaAb]
    congr 1
    ext w
    simp [rmPeriodMap]
  rw [heq] at han
  exact han.differentiableAt.differentiableWithinAt

theorem isHolomorphic_rmLevelAbFun (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : n ≠ 0) (r i : ℕ)
    (c : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
    IsHolomorphic (rmLevelAbFun P e n r i c) :=
  isHolomorphic_rmThetaAb he.2.1 hn _ _

end AbFun

section Forms

/-- The weight-`2 · 2^g` form `Θ_c · Θ_{c'}^{N - 1}`, `N = 4 · 2^g`, whose ratios encode the
level theta coordinates. -/
def rmLevelRatioForm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r i : ℕ)
    (c c' : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
    HolomorphicHalfSpaceRing F :=
  ⟨fun τ ↦ rmLevelAbFun P e n r i c τ *
      rmLevelAbFun P e n r i c' τ ^ (4 * 2 ^ Module.finrank ℚ F - 1),
    IsHolomorphic.mul (isHolomorphic_rmLevelAbFun P he hn.pos.ne' r i c)
      (show IsHolomorphic (fun τ ↦ rmLevelAbFun P e n r i c' τ ^ (4 * 2 ^ Module.finrank ℚ F - 1))
        from DifferentiableOn.fun_pow (isHolomorphic_rmLevelAbFun P he hn.pos.ne' r i c') _)⟩

private lemma automorphyFactor_mul_nat_levelSep (k : ℤ) (m : ℕ) (γ : GL (Fin 2) F)
    (τ : HilbertHalfSpace F) :
    automorphyFactor (k * m) γ τ = automorphyFactor k γ τ ^ m := by
  induction m with
  | zero => simp [automorphyFactor, detNormFactor]
  | succ m ih =>
    have h := congrFun (slash_add_weight (k * m) k γ (fun _ ↦ 1) (fun _ ↦ 1)) τ
    simp only [slash, mul_one] at h
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ, ← ih, h]

/-- Weight-`2 · 2^g` invariance of `rmLevelRatioForm` under `rmThetaCongSubgroup P e n (r^i r)`. -/
theorem slash_rmLevelRatioForm {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n (r ^ i * r))
    (c c' : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
    slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) γ (rmLevelRatioForm P he hn r i c c').1 =
      (rmLevelRatioForm P he hn r i c c').1 := by
  ext τ
  have hr_big : Odd (r ^ i * r) := (hr.pow).mul hr
  have hr_big1 : 1 < r ^ i * r := by
    have : 1 ≤ r ^ i := Nat.one_le_pow i r hr.pos
    nlinarith
  obtain ⟨μ, -, hμ8, hμ⟩ := rmThetaAb_exists_uniform_mul he hn hr_big hr_big1 hγ τ
  have hΘ (d : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
      rmLevelAbFun P e n r i d (γ • τ) = μ * rmLevelAbFun P e n r i d τ :=
    hμ (by push_cast; exact (rmLevelAbChar_mem P he hn.pos.ne' hr.pos.ne' i d).1)
      (by push_cast; exact (rmLevelAbChar_mem P he hn.pos.ne' hr.pos.ne' i d).2)
  have hg1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos.nat_succ_le
  have h2pow : 2 ^ Module.finrank ℚ F = 2 * 2 ^ (Module.finrank ℚ F - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hg1, pow_succ']
  have hwt : ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) = 4 * (2 ^ (Module.finrank ℚ F - 1) : ℕ) := by
    rw [h2pow]; push_cast; ring
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, 4 * 2 ^ Module.finrank ℚ F - 1 = N1 := ⟨_, rfl⟩
  have hexp : N1 + 1 = 8 * 2 ^ (Module.finrank ℚ F - 1) := by
    rw [← hN1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)), h2pow]; ring
  have key (A B : ℂ) : μ * A * (μ * B) ^ N1 = μ ^ (N1 + 1) * (A * B ^ N1) := by ring
  change automorphyFactor _ γ τ * (rmLevelAbFun P e n r i c (γ • τ) *
    rmLevelAbFun P e n r i c' (γ • τ) ^ (4 * 2 ^ Module.finrank ℚ F - 1)) =
      rmLevelAbFun P e n r i c τ * rmLevelAbFun P e n r i c' τ ^ (4 * 2 ^ Module.finrank ℚ F - 1)
  rw [hΘ c, hΘ c', hN1, key, hexp, hwt, automorphyFactor_mul_nat_levelSep, pow_mul, ← mul_assoc,
    ← mul_pow, hμ8, one_pow, one_mul]

/-- Each `rmLevelRatioForm c c'` is a weight-`2 · 2^g` form for
`augThetaLevelGroup P cl e n (r ^ i * r)`. -/
theorem rmLevelRatioForm_mem (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ}
    (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    (hM : 8 * ((r ^ i * r) * (r ^ i * r) * n) * polDegree (P.t cl) e ≠ 0)
    (c c' : RMLevelIndex (P.t cl) e (r * r * n) ×
      RMLevelIndex (P.t cl) e (r ^ i * (r * r * n))) :
    rmLevelRatioForm (P.t cl) he hn r i c c' ∈ classicalSubgroupSubmodule
      (augThetaLevelGroup P cl e n (r ^ i * r) hM) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
  mem_classicalSubgroupForms_of_rmThetaCongSubgroup hF P cl hM
    (rmLevelRatioForm (P.t cl) he hn r i c c').2
    fun _ hγ ↦ slash_rmLevelRatioForm he hn hr hr1 i hγ c c'

end Forms

section Separation

/-- **The level ratio forms determine the level theta coordinates projectively:** if all values
`rmLevelRatioForm c c'` at `τ₁` and `τ₂` agree up to the common scalars `t₁, t₂ ≠ 0`, then for
every level point `ω` the level theta coordinate vectors at `τ₁`, `τ₂` are proportional. -/
theorem levelCoord_proportional_of_rmLevelRatioForm_eq {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) {τ₁ τ₂ : HilbertHalfSpace F} {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (h : ∀ c c' : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n)),
      (rmLevelRatioForm P he hn r i c c').1 τ₁ / t₁ =
        (rmLevelRatioForm P he hn r i c c').1 τ₂ / t₂) :
    ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)), ∃ c : ℂ, c ≠ 0 ∧
      ∀ s : RMLevelIndex P e (r * r * n),
        rmLevelThetaCoord P e n r τ₂ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₂ ω) =
          c * rmLevelThetaCoord P e n r τ₁ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω) := by
  intro ω
  obtain ⟨s₀, hs₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ₁ hr1
    (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω)
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, 4 * 2 ^ Module.finrank ℚ F - 1 = N1 := ⟨_, rfl⟩
  have hu₁ := rmLevelUnitFactor_ne_zero P e n r i ω τ₁
  have hu₂ := rmLevelUnitFactor_ne_zero P e n r i ω τ₂
  obtain ⟨C₀, -, hC₀τ⟩ := exists_rmLevelAbFun_const P he hn.pos.ne' hr.pos.ne' i ω s₀
  have hA₀ : rmLevelAbFun P e n r i (s₀, ω) τ₁ ≠ 0 := by
    intro h0
    have h1 := hC₀τ τ₁
    rw [h0, mul_zero] at h1
    exact hs₀ ((mul_eq_zero.mp h1).resolve_left hu₁)
  have hmul (c c' : RMLevelIndex P e (r * r * n) × RMLevelIndex P e (r ^ i * (r * r * n))) :
      rmLevelAbFun P e n r i c τ₂ * rmLevelAbFun P e n r i c' τ₂ ^ N1 * t₁ =
        rmLevelAbFun P e n r i c τ₁ * rmLevelAbFun P e n r i c' τ₁ ^ N1 * t₂ := by
    have h1 := h c c'
    rw [div_eq_div_iff ht₁ ht₂] at h1
    rw [← hN1]
    exact h1.symm
  have hB₀ : rmLevelAbFun P e n r i (s₀, ω) τ₂ ≠ 0 := by
    intro h0
    have h1 := hmul (s₀, ω) (s₀, ω)
    rw [h0, zero_mul, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero hA₀ (pow_ne_zero _ hA₀)) ht₂ h1.symm
  have hBA (s : RMLevelIndex P e (r * r * n)) :
      rmLevelAbFun P e n r i (s, ω) τ₂ = rmLevelAbFun P e n r i (s₀, ω) τ₂ /
        rmLevelAbFun P e n r i (s₀, ω) τ₁ * rmLevelAbFun P e n r i (s, ω) τ₁ := by
    have h1 := hmul (s, ω) (s₀, ω)
    have h2 := hmul (s₀, ω) (s₀, ω)
    have hne : rmLevelAbFun P e n r i (s₀, ω) τ₂ ^ N1 * t₁ *
        (rmLevelAbFun P e n r i (s₀, ω) τ₁ ^ N1 * t₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hB₀) ht₁) (mul_ne_zero (pow_ne_zero _ hA₀) ht₂)
    rw [div_mul_eq_mul_div, eq_div_iff hA₀]
    refine mul_right_cancel₀ hne ?_
    linear_combination
      (rmLevelAbFun P e n r i (s₀, ω) τ₁ * rmLevelAbFun P e n r i (s₀, ω) τ₁ ^ N1 * t₂) * h1 -
        (rmLevelAbFun P e n r i (s, ω) τ₁ * rmLevelAbFun P e n r i (s₀, ω) τ₁ ^ N1 * t₂) * h2
  refine ⟨rmLevelAbFun P e n r i (s₀, ω) τ₂ / rmLevelAbFun P e n r i (s₀, ω) τ₁ *
    rmLevelUnitFactor P e n r i ω τ₁ / rmLevelUnitFactor P e n r i ω τ₂,
    div_ne_zero (mul_ne_zero (div_ne_zero hB₀ hA₀) hu₁) hu₂, fun s ↦ ?_⟩
  obtain ⟨C, -, hCτ⟩ := exists_rmLevelAbFun_const P he hn.pos.ne' hr.pos.ne' i ω s
  have e1 := hCτ τ₁
  have e2 := hCτ τ₂
  refine mul_left_cancel₀ hu₂ ?_
  rw [e2, hBA s]
  generalize rmLevelThetaCoord P e n r τ₁ s (rmLevelLift P e (r ^ i * (r * r * n)) τ₁ ω) = θ₁
    at e1 ⊢
  field_simp
  linear_combination -e1

/-- **Level ratio forms separate moduli points:** if all `rmLevelRatioForm c c'` agree at `τ₁`,
`τ₂` up to common scalars `t₁, t₂ ≠ 0`, then `X.ηU τ₁ = X.ηU τ₂` and `τ₁`, `τ₂` lie in one
`GammaPrincipal P 1 cl`-orbit. -/
theorem exists_gammaPrincipal_one_smul_eq_of_rmLevelRatioForm_eq (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ}
    {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {τ₁ τ₂ : HilbertHalfSpace F}
    {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (h : ∀ c c' : RMLevelIndex (P.t cl) e (r * r * n) ×
        RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)),
      (rmLevelRatioForm (P.t cl) he hn r i c c').1 τ₁ / t₁ =
        (rmLevelRatioForm (P.t cl) he hn r i c c').1 τ₂ / t₂) :
    X.ηU τ₁ = X.ηU τ₂ ∧ ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₂ = τ₁ :=
  have hprop := levelCoord_proportional_of_rmLevelRatioForm_eq he hn hr hr1 i ht₁ ht₂ h
  ⟨ηU_eq_of_levelCoord_proportional X hprop,
    exists_gammaPrincipal_one_smul_eq_of_levelCoord_proportional P cl X hprop⟩

end Separation

end Lib.HilbertModularForms.Silliman.Rationality
