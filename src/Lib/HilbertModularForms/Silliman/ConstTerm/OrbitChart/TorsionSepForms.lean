module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepForms
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.TorsionUniformisation
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaModularLaw
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadGaussCollapse
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularLawCZero
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Level Uniform Theta Multiplier and `μ_𝔫`-Torsion Separating Forms (`TorsionSepForms`)

1. `rmThetaAb_exists_uniform_mul_of_dvd`: generalizes `rmThetaAb_exists_uniform_mul` from odd `r`
   to any `r_big ≠ 0` divisible by an odd `r > 1`.
2. `torsRatioForm`: weight-`2 · 2^g` forms `Θ(t, s₁) · Θ(t, s₂)^{4 · 2^g - 1}` for
   `t : MuTorsIdx P 𝔫 cl`, modular for `augThetaLevelGroup P cl e 1 r_big hM_big` whenever
   `r ∣ r_big` and `torsNorm 𝔫 ∣ r_big`.
3. `exists_gamma_smul_eq_of_ηU_and_torsCoord_prop` and
   `exists_gamma_smul_eq_of_level_and_tors_forms_eq`: equality of `rmLevelRatioForm` and
   `torsRatioForm` ratios separates `Gamma P 𝔫 cl`-orbits on `ℍ^F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField
  NumberField.InfinitePlace Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  New New.LineBundle TauCeti TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section UniformMulDvd

omit [IsTotallyReal F] in
private lemma inv_spanSingleton_mul_mono {e : F} (he0 : e ≠ 0) {n r r_big : ℕ}
    (hn0 : n ≠ 0) (hr0 : r ≠ 0) (hdvd : r ∣ r_big) (hrb0 : r_big ≠ 0)
    (I : FractionalIdeal (𝓞 F)⁰ F) {x : F}
    (hx : x ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * I) :
    x ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * n : F) * e))⁻¹ * I := by
  obtain ⟨k, rfl⟩ := hdvd; have hk0 : k ≠ 0 := right_ne_zero_of_mul hrb0
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(k : 𝓞 F) • y, (I : Submodule (𝓞 F) F).smul_mem _ hy, ?_⟩
  rw [Algebra.smul_def, map_natCast]
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hkF : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  push_cast; field_simp [he0, hrF, hnF, hkF]

/-- **Even-level generalization of `rmThetaAb_exists_uniform_mul`:** works for any `r_big ≠ 0`
divisible by an odd `r > 1`. -/
theorem rmThetaAb_exists_uniform_mul_of_dvd {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r r_big : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (hdvd : r ∣ r_big) (hrb0 : r_big ≠ 0)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n r_big) (τ : HilbertHalfSpace F) :
    ∃ μ : ℂ, μ ≠ 0 ∧ automorphyFactor 4 γ τ * μ ^ 8 = 1 ∧
      ∀ {a b : F},
        a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * n : F) * e))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) →
        b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 →
        rmThetaAb e n a b (γ • τ) = μ * rmThetaAb e n a b τ := by
  classical
  have hmul_ex : ∃ μ : ℂ, ∀ {a b : F},
      a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) →
      b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 →
      rmThetaAb e n a b (γ • τ) = μ * rmThetaAb e n a b τ := by
    by_cases hc : γ 1 0 = 0
    · exact ⟨1, fun ha hb ↦ by
        rw [one_mul]; exact rmThetaAb_c_zero he hn.pos.ne' hrb0 hγ hc ha hb τ⟩
    · obtain ⟨γ', hdet', hGL, hc', hsmul, _, ⟨a₀, d₀, hA, hD⟩, hB, hC⟩ :=
        scale_unit_reduction_cNeZero hγ hc
      let he0 := ne_zero_of_isTotallyPositive he.2.1
      let J₀ := cosetJ0 e (γ' 1 0) n he0 hn.pos.ne' hc'
      let I₀ : Ideal (𝓞 F) := (J₀ : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
      let _ : Finite (𝓞 F ⧸ I₀) := finite_idealQuot (fun h ↦ J₀.ne_zero (by
        rw [← coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn.pos.ne' hc' hC)]
        change (I₀ : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h]; simp))
      let _ : Fintype (𝓞 F ⧸ I₀) := Fintype.ofFinite _
      let pre : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
        ∏ w : InfinitePlace F, (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
          (-Complex.I * ((realEmb w (γ' 1 0) : ℂ) *
            ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 1 1) : ℂ)))) ^ (1 / 2 : ℂ)
      refine ⟨pre * ∑ u : 𝓞 F ⧸ I₀, (thetaCosetQuadForm he hn.pos.ne' hc' hdet' hA hD hB hC).q u,
        fun ha hb ↦ ?_⟩
      rw [← hsmul τ]
      exact rmThetaAb_cNeZero_eq_gauss_mul he hn.pos.ne' hrb0 hGL hc' hdet' hA hD hB hC ha hb τ
  obtain ⟨μ, hμ⟩ := hmul_ex
  obtain ⟨s, hs_ne⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1 0
  obtain ⟨C, a_s, b_s, ha_s, hb_s, hC_s⟩ :=
    rmLevelThetaCoord_eq_const_mul_rmThetaAb P he hn.pos.ne' hr.pos.ne' s
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have ha_s' := inv_spanSingleton_mul_mono he0 hn.pos.ne' hr.pos.ne' hdvd hrb0 _ ha_s
  have hb_s' := inv_spanSingleton_mul_mono he0 hn.pos.ne' hr.pos.ne' hdvd hrb0 _ hb_s
  have hθ_ne : rmThetaAb e n a_s b_s τ ≠ 0 := fun h0 ↦ hs_ne (by rw [hC_s τ, h0, mul_zero])
  have hsl := congrFun (slash_rmThetaAb_pow_eight he hn.pos.ne' hrb0 hγ ha_s' hb_s') τ
  simp only [slash, hμ ha_s' hb_s', mul_pow] at hsl
  have hpow8 : automorphyFactor 4 γ τ * μ ^ 8 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 8 hθ_ne) (by linear_combination hsl)
  exact ⟨μ, fun h0 ↦ by rw [h0, zero_pow (by norm_num), mul_zero] at hpow8; exact zero_ne_one hpow8,
    hpow8, fun ha hb ↦ hμ ha hb⟩

end UniformMulDvd

section TorsRatioForms

/-- First characteristic `r · u₀(s)` for `μ_𝔫`-torsion theta constant. -/
def torsAbChar0 (P : PolarizationData F) (cl : NarrowClassGroup F) (e : F) (r : ℕ)
    (s : RMLevelIndex (P.t cl) e (r * r * 1)) : F :=
  (r : F) * rmLevelU0 (P.t cl) e (r * r * 1) s

/-- Second characteristic `r · (muTorsRep t + u₁(s))` for `μ_𝔫`-torsion theta constant. -/
def torsAbChar1 (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    (e : F) (r : ℕ) (t : MuTorsIdx P 𝔫 cl) (s : RMLevelIndex (P.t cl) e (r * r * 1)) : F :=
  (r : F) * (muTorsRep t + rmLevelU1 (P.t cl) e (r * r * 1) s)

/-- Classical theta constant `rmThetaAb e 1 (torsAbChar0 s) (torsAbChar1 t s)`. -/
def torsAbFun (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    (e : F) (r : ℕ) (t : MuTorsIdx P 𝔫 cl) (s : RMLevelIndex (P.t cl) e (r * r * 1)) :
    HilbertHalfSpace F → ℂ :=
  fun τ ↦ rmThetaAb e 1 (torsAbChar0 P cl e r s) (torsAbChar1 P 𝔫 cl e r t s) τ

theorem isHolomorphic_torsAbFun {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) (r : ℕ)
    (t : MuTorsIdx P 𝔫 cl) (s : RMLevelIndex (P.t cl) e (r * r * 1)) :
    IsHolomorphic (torsAbFun P 𝔫 cl e r t s) :=
  isHolomorphic_rmThetaAb he.2.1 one_ne_zero _ _

/-- Exact relation between `rmLevelThetaCoord` at `rmPeriodMap τ ![0, muTorsRep t]` and
`torsAbFun`. -/
theorem rmLevelThetaCoord_muTorsRep_eq_torsAbFun (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {r : ℕ}
    (hr : Odd r) (t : MuTorsIdx P 𝔫 cl) (s : RMLevelIndex (P.t cl) e (r * r * 1))
    (τ : HilbertHalfSpace F) :
    rmShiftScaleFactor e (r * r * 1) 0 (muTorsRep t) τ *
        rmLevelThetaCoord (P.t cl) e 1 r τ s (rmPeriodMap τ ![0, muTorsRep t]) =
      rmShiftPhase (P.t cl) e 1 r 0 s * torsAbFun P 𝔫 cl e r t s τ := by
  simpa [torsAbFun, torsAbChar0, torsAbChar1] using
    rmLevelThetaCoord_periodMap_eq_rmThetaAb (P.t cl) he odd_one hr 0 (muTorsRep t) s τ

/-- Characteristic membership for `torsAbChar0` and `torsAbChar1` at any level `r_big` divisible
by `r` and `torsNorm 𝔫`. -/
theorem torsAbChar_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {r r_big : ℕ} (hr0 : r ≠ 0)
    (hr_dvd : r ∣ r_big) (hn_dvd : torsNorm 𝔫 ∣ r_big) (hrb0 : r_big ≠ 0)
    (t : MuTorsIdx P 𝔫 cl) (s : RMLevelIndex (P.t cl) e (r * r * 1)) :
    torsAbChar0 P cl e r s ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * (1 : ℕ) : F) * e))⁻¹ *
          (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧
      torsAbChar1 P 𝔫 cl e r t s ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * (1 : ℕ) : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hbase := rmLevelAbChar_mem (P.t cl) he one_ne_zero hr0 0 (s, (0 : RMLevelIndex (P.t cl) e (r ^ 0 * (r * r * 1))))
  have ha0 : torsAbChar0 P cl e r s = rmLevelAbChar0 (P.t cl) e 1 r 0 (s, 0) := by
    simp only [torsAbChar0, rmLevelAbChar0, rmLevelU0, Prod.fst_zero, ↓reduceIte, zero_add]
  have hb0 : (r : F) * rmLevelU1 (P.t cl) e (r * r * 1) s = rmLevelAbChar1 (P.t cl) e 1 r 0 (s, 0) := by
    simp only [rmLevelAbChar1, rmLevelU1, Prod.snd_zero, ↓reduceIte, zero_add]
  have ha_base : torsAbChar0 P cl e r s ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [ha0]; simpa using hbase.1
  have hb_base : (r : F) * rmLevelU1 (P.t cl) e (r * r * 1) s ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [hb0]; simpa using hbase.2
  have hb_t : (r : F) * muTorsRep t ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * (1 : ℕ) : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    have htm : (torsNorm 𝔫 : F) * muTorsRep t ∈ muTorsFracIdeal P cl := muTorsRep_torsNorm_mem P 𝔫 cl t
    have hte : e * ((torsNorm 𝔫 : F) * muTorsRep t) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := FractionalIdeal.mul_mem_mul he.1 htm
      rwa [muTorsFracIdeal, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (P.t cl)), one_mul] at hm
    obtain ⟨m, hm⟩ := hn_dvd
    have htn0 : (torsNorm 𝔫 : F) ≠ 0 := Nat.cast_ne_zero.mpr (torsNorm_ne_zero 𝔫)
    have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hm ▸ hrb0))
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨((2 * r * m : ℕ) : 𝓞 F) • (e * ((torsNorm 𝔫 : F) * muTorsRep t)),
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hte, ?_⟩
    rw [Algebra.smul_def, map_natCast, hm]; push_cast; field_simp [he0, htn0, hmF]
  refine ⟨inv_spanSingleton_mul_mono he0 one_ne_zero hr0 hr_dvd hrb0 _ ha_base, ?_⟩
  rw [torsAbChar1, mul_add]; let J : FractionalIdeal (𝓞 F)⁰ F :=
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r_big * (1 : ℕ) : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  exact (J : Submodule (𝓞 F) F).add_mem hb_t (inv_spanSingleton_mul_mono he0 one_ne_zero hr0 hr_dvd hrb0 _ hb_base)

/-- Weight-`2 · 2^g` form `Θ(t, s₁) · Θ(t, s₂)^{4 · 2^g - 1}` whose ratios encode the
theta coordinates of `rmPeriodMap τ ![0, muTorsRep t]`. -/
def torsRatioForm (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) (r : ℕ) (t : MuTorsIdx P 𝔫 cl)
    (s₁ s₂ : RMLevelIndex (P.t cl) e (r * r * 1)) : HolomorphicHalfSpaceRing F :=
  ⟨fun τ ↦ torsAbFun P 𝔫 cl e r t s₁ τ *
      torsAbFun P 𝔫 cl e r t s₂ τ ^ (4 * 2 ^ Module.finrank ℚ F - 1),
    IsHolomorphic.mul (isHolomorphic_torsAbFun he r t s₁)
      (show IsHolomorphic (fun τ ↦ torsAbFun P 𝔫 cl e r t s₂ τ ^ (4 * 2 ^ Module.finrank ℚ F - 1))
        from DifferentiableOn.fun_pow (isHolomorphic_torsAbFun he r t s₂) _)⟩

private lemma automorphyFactor_mul_nat_tors (k : ℤ) (m : ℕ) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    automorphyFactor (k * m) γ τ = automorphyFactor k γ τ ^ m := by
  induction m with
  | zero => simp [automorphyFactor, detNormFactor]
  | succ m ih =>
    have h := congrFun (slash_add_weight (k * m) k γ (fun _ ↦ 1) (fun _ ↦ 1)) τ
    simp only [slash, mul_one] at h; rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ, ← ih, h]

/-- Weight-`2 · 2^g` invariance of `torsRatioForm` under `rmThetaCongSubgroup (P.t cl) e 1 r_big`. -/
theorem slash_torsRatioForm {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e)
    {r r_big : ℕ} (hr : Odd r) (hr1 : 1 < r) (hr_dvd : r ∣ r_big) (hn_dvd : torsNorm 𝔫 ∣ r_big)
    (hrb0 : r_big ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup (P.t cl) e 1 r_big)
    (t : MuTorsIdx P 𝔫 cl) (s₁ s₂ : RMLevelIndex (P.t cl) e (r * r * 1)) :
    slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) γ (torsRatioForm P 𝔫 cl he r t s₁ s₂).1 =
      (torsRatioForm P 𝔫 cl he r t s₁ s₂).1 := by
  ext τ
  obtain ⟨μ, -, hμ8, hμ⟩ :=
    rmThetaAb_exists_uniform_mul_of_dvd he odd_one hr hr1 hr_dvd hrb0 hγ τ
  have hΘ (s : RMLevelIndex (P.t cl) e (r * r * 1)) :
      torsAbFun P 𝔫 cl e r t s (γ • τ) = μ * torsAbFun P 𝔫 cl e r t s τ :=
    hμ (torsAbChar_mem P 𝔫 cl he hr.pos.ne' hr_dvd hn_dvd hrb0 t s).1
      (torsAbChar_mem P 𝔫 cl he hr.pos.ne' hr_dvd hn_dvd hrb0 t s).2
  have hg1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos.nat_succ_le
  have h2pow : 2 ^ Module.finrank ℚ F = 2 * 2 ^ (Module.finrank ℚ F - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hg1, pow_succ']
  have hwt : ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) = 4 * (2 ^ (Module.finrank ℚ F - 1) : ℕ) := by
    rw [h2pow]; push_cast; ring
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, 4 * 2 ^ Module.finrank ℚ F - 1 = N1 := ⟨_, rfl⟩
  have hexp : N1 + 1 = 8 * 2 ^ (Module.finrank ℚ F - 1) := by
    rw [← hN1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)), h2pow]; ring
  have key (A B : ℂ) : μ * A * (μ * B) ^ N1 = μ ^ (N1 + 1) * (A * B ^ N1) := by ring
  change automorphyFactor _ γ τ * (torsAbFun P 𝔫 cl e r t s₁ (γ • τ) *
    torsAbFun P 𝔫 cl e r t s₂ (γ • τ) ^ (4 * 2 ^ Module.finrank ℚ F - 1)) =
      torsAbFun P 𝔫 cl e r t s₁ τ * torsAbFun P 𝔫 cl e r t s₂ τ ^ (4 * 2 ^ Module.finrank ℚ F - 1)
  rw [hΘ s₁, hΘ s₂, hN1, key, hexp, hwt, automorphyFactor_mul_nat_tors, pow_mul, ← mul_assoc,
    ← mul_pow, hμ8, one_pow, one_mul]

/-- Each `torsRatioForm t s₁ s₂` is a weight-`2 · 2^g` modular form for
`augThetaLevelGroup P cl e 1 r_big hM_big`. -/
theorem torsRatioForm_mem (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice (P.t cl) p0 e) {r r_big : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (hr_dvd : r ∣ r_big) (hn_dvd : torsNorm 𝔫 ∣ r_big) (hrb0 : r_big ≠ 0)
    (hM_big : 8 * (r_big * r_big * 1) * polDegree (P.t cl) e ≠ 0)
    (t : MuTorsIdx P 𝔫 cl) (s₁ s₂ : RMLevelIndex (P.t cl) e (r * r * 1)) :
    torsRatioForm P 𝔫 cl he r t s₁ s₂ ∈ classicalSubgroupSubmodule
      (augThetaLevelGroup P cl e 1 r_big hM_big) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
  mem_classicalSubgroupForms_of_rmThetaCongSubgroup hF P cl hM_big
    (torsRatioForm P 𝔫 cl he r t s₁ s₂).2
    fun _ hγ ↦ slash_torsRatioForm he hr hr1 hr_dvd hn_dvd hrb0 hγ t s₁ s₂

end TorsRatioForms

section OrbitSeparation

/-- Equality of `torsRatioForm` ratios at `τ₁, τ₂` implies proportionality of the
`rmLevelThetaCoord` vectors at `rmPeriodMap τ ![0, muTorsRep t]`. -/
theorem torsCoord_proportional_of_torsRatioForm_eq {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {r : ℕ}
    (hr : Odd r) (hr1 : 1 < r) {τ₁ τ₂ : HilbertHalfSpace F} {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0)
    (ht₂ : t₂ ≠ 0) (t : MuTorsIdx P 𝔫 cl)
    (h : ∀ s₁ s₂ : RMLevelIndex (P.t cl) e (r * r * 1),
      (torsRatioForm P 𝔫 cl he r t s₁ s₂).1 τ₁ / t₁ =
        (torsRatioForm P 𝔫 cl he r t s₁ s₂).1 τ₂ / t₂) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s : RMLevelIndex (P.t cl) e (r * r * 1),
      rmLevelThetaCoord (P.t cl) e 1 r τ₂ s (rmPeriodMap τ₂ ![0, muTorsRep t]) =
        c * rmLevelThetaCoord (P.t cl) e 1 r τ₁ s (rmPeriodMap τ₁ ![0, muTorsRep t]) := by
  obtain ⟨s₀, hs₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t cl) he odd_one hr τ₁ hr1
    (rmPeriodMap τ₁ ![0, muTorsRep t])
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, 4 * 2 ^ Module.finrank ℚ F - 1 = N1 := ⟨_, rfl⟩
  have hu₁ := rmShiftScaleFactor_ne_zero e (r * r * 1) 0 (muTorsRep t) τ₁
  have hu₂ := rmShiftScaleFactor_ne_zero e (r * r * 1) 0 (muTorsRep t) τ₂
  have hA₀ : torsAbFun P 𝔫 cl e r t s₀ τ₁ ≠ 0 := fun h0 ↦ by
    have h1 := rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 cl he hr t s₀ τ₁
    rw [h0, mul_zero] at h1; exact hs₀ ((mul_eq_zero.mp h1).resolve_left hu₁)
  have hmul (s₁ s₂ : RMLevelIndex (P.t cl) e (r * r * 1)) :
      torsAbFun P 𝔫 cl e r t s₁ τ₂ * torsAbFun P 𝔫 cl e r t s₂ τ₂ ^ N1 * t₁ =
        torsAbFun P 𝔫 cl e r t s₁ τ₁ * torsAbFun P 𝔫 cl e r t s₂ τ₁ ^ N1 * t₂ := by
    have h1 := h s₁ s₂; rw [div_eq_div_iff ht₁ ht₂] at h1; rw [← hN1]; exact h1.symm
  have hB₀ : torsAbFun P 𝔫 cl e r t s₀ τ₂ ≠ 0 := fun h0 ↦ by
    have h1 := hmul s₀ s₀; rw [h0, zero_mul, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero hA₀ (pow_ne_zero _ hA₀)) ht₂ h1.symm
  have hBA (s : RMLevelIndex (P.t cl) e (r * r * 1)) :
      torsAbFun P 𝔫 cl e r t s τ₂ = torsAbFun P 𝔫 cl e r t s₀ τ₂ /
        torsAbFun P 𝔫 cl e r t s₀ τ₁ * torsAbFun P 𝔫 cl e r t s τ₁ := by
    have h1 := hmul s s₀; have h2 := hmul s₀ s₀
    have hne : torsAbFun P 𝔫 cl e r t s₀ τ₂ ^ N1 * t₁ * (torsAbFun P 𝔫 cl e r t s₀ τ₁ ^ N1 * t₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hB₀) ht₁) (mul_ne_zero (pow_ne_zero _ hA₀) ht₂)
    rw [div_mul_eq_mul_div, eq_div_iff hA₀]; refine mul_right_cancel₀ hne ?_
    linear_combination (torsAbFun P 𝔫 cl e r t s₀ τ₁ * torsAbFun P 𝔫 cl e r t s₀ τ₁ ^ N1 * t₂) * h1 -
      (torsAbFun P 𝔫 cl e r t s τ₁ * torsAbFun P 𝔫 cl e r t s₀ τ₁ ^ N1 * t₂) * h2
  refine ⟨torsAbFun P 𝔫 cl e r t s₀ τ₂ / torsAbFun P 𝔫 cl e r t s₀ τ₁ *
    rmShiftScaleFactor e (r * r * 1) 0 (muTorsRep t) τ₁ /
    rmShiftScaleFactor e (r * r * 1) 0 (muTorsRep t) τ₂,
    div_ne_zero (mul_ne_zero (div_ne_zero hB₀ hA₀) hu₁) hu₂, fun s ↦ ?_⟩
  have e1 := rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 cl he hr t s τ₁
  have e2 := rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 cl he hr t s τ₂
  refine mul_left_cancel₀ hu₂ ?_; rw [e2, hBA s]
  generalize rmLevelThetaCoord (P.t cl) e 1 r τ₁ s (rmPeriodMap τ₁ ![0, muTorsRep t]) = θ₁ at e1 ⊢
  field_simp [hu₁, hu₂, hA₀]; linear_combination -e1

private lemma rmExpPt_hasCoords_tors {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    X.N_U.IsHomogeneousCoords (rmExpPt X τ z) (fun s ↦ rmLevelThetaCoord P e n r τ s z) := by
  have heq : rmExpPt X τ z =
      atGeneric (X.u τ).expMap z ≫ ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left := by
    rw [rmExpPt, (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv_apply]; rfl
  rw [heq]; exact (X.u_theta τ).hasFieldCoords z

private lemma rmExpPt_eq_of_etaU_and_theta_prop {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {τ₁ τ₂ : HilbertHalfSpace F}
    {z₁ z₂ : RMComplexSpace F} (hη : X.ηU τ₁ = X.ηU τ₂) {c : ℂ} (hc : c ≠ 0)
    (hprop : ∀ s, rmLevelThetaCoord P e n r τ₂ s z₂ = c * rmLevelThetaCoord P e n r τ₁ s z₁) :
    rmExpPt X τ₁ z₁ = rmExpPt X τ₂ z₂ := by
  have hcoord : c • (fun s ↦ rmLevelThetaCoord P e n r τ₁ s z₁) = fun s ↦ rmLevelThetaCoord P e n r τ₂ s z₂ :=
    funext fun s ↦ (hprop s).symm
  have hc1 := (rmExpPt_hasCoords_tors X τ₁ z₁).smul hc.isUnit; rw [hcoord] at hc1
  exact X.embeds.eq_of_isHomogeneousCoords (by simp [rmExpPt, hη]) hc1
    (rmExpPt_hasCoords_tors X τ₂ z₂) (LineBundle.exists_landsIn _ _)

/-- **Moduli equality + proportional `μ_𝔫`-torsion theta coordinates gives one `Gamma P 𝔫 cl`-orbit.** -/
theorem exists_gamma_smul_eq_of_ηU_and_torsCoord_prop (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) {p0 : ℕ} {e : F}
    {he : IsOddPolChoice (P.t cl) p0 e} {r : ℕ} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * 1)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he odd_one hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he odd_one hr hr1 i ιO C)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη : X.ηU τ₁ = X.ηU τ₂)
    (htors : ∀ t : MuTorsIdx P 𝔫 cl, ∃ c : ℂ, c ≠ 0 ∧
      ∀ s : RMLevelIndex (P.t cl) e (r * r * 1),
        rmLevelThetaCoord (P.t cl) e 1 r τ₂ s (rmPeriodMap τ₂ ![0, muTorsRep t]) =
          c * rmLevelThetaCoord (P.t cl) e 1 r τ₁ s (rmPeriodMap τ₁ ![0, muTorsRep t])) :
    ∃ γ ∈ Gamma P 𝔫 cl, γ • τ₂ = τ₁ := by
  refine exists_gamma_smul_eq_of_rmExpPt_eq X 𝔫 hη fun t ht ↦ ?_
  have ht_sub : t ∈ muTorsSubmod P 𝔫 cl := fun a ha ↦ by
    have hm := FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a, ha, rfl⟩) ht
    have h𝔫0 : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
      rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact nonZeroDivisors.ne_zero 𝔫.2
    have hinv : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) *
        ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) =
        muTorsFracIdeal P cl := by
      rw [mul_left_comm, mul_inv_cancel₀ h𝔫0, mul_one, periodIdeal,
        TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
        inv_one, mul_one, muTorsFracIdeal, mul_comm]
    rwa [hinv] at hm
  let t_idx : MuTorsIdx P 𝔫 cl := Submodule.Quotient.mk ⟨t, ht_sub⟩
  have hdiff : t - muTorsRep t_idx ∈ muTorsDualIdeal P cl :=
    (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 cl)).mp (muTorsRep_mk_sub_mem P 𝔫 cl t_idx).symm
  have hlat (τ : HilbertHalfSpace F) : rmPeriodMap τ ![0, t - muTorsRep t_idx] ∈ rmLattice (P.t cl) τ := by
    refine ⟨![0, t - muTorsRep t_idx], ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, mem_polarizationLattice]
    exact ⟨FractionalIdeal.zero_mem _, hdiff⟩
  have hsplit (τ : HilbertHalfSpace F) :
      rmPeriodMap τ ![0, t] = rmPeriodMap τ ![0, muTorsRep t_idx] + rmPeriodMap τ ![0, t - muTorsRep t_idx] := by
    rw [← map_add]; congr 1; ext k; fin_cases k <;> simp
  rw [hsplit τ₁, hsplit τ₂, rmExpPt_add_of_mem_rmLattice X τ₁ _ (hlat τ₁),
    rmExpPt_add_of_mem_rmLattice X τ₂ _ (hlat τ₂)]
  obtain ⟨c, hc, hprop⟩ := htors t_idx
  exact rmExpPt_eq_of_etaU_and_theta_prop X hη hc hprop

/-- **Level + `μ_𝔫`-torsion ratio forms separate `Gamma P 𝔫 cl`-orbits.** -/
theorem exists_gamma_smul_eq_of_level_and_tors_forms_eq (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) {p0 : ℕ} {e : F}
    {he : IsOddPolChoice (P.t cl) p0 e} {r : ℕ} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * 1)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he odd_one hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he odd_one hr hr1 i ιO C)
    {τ₁ τ₂ : HilbertHalfSpace F} {t₁ t₂ : ℂ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (hlev : ∀ c c' : RMLevelIndex (P.t cl) e (r * r * 1) ×
        RMLevelIndex (P.t cl) e (r ^ i * (r * r * 1)),
      (rmLevelRatioForm (P.t cl) he odd_one r i c c').1 τ₁ / t₁ =
        (rmLevelRatioForm (P.t cl) he odd_one r i c c').1 τ₂ / t₂)
    (htors : ∀ (t : MuTorsIdx P 𝔫 cl) (s₁ s₂ : RMLevelIndex (P.t cl) e (r * r * 1)),
      (torsRatioForm P 𝔫 cl he r t s₁ s₂).1 τ₁ / t₁ =
        (torsRatioForm P 𝔫 cl he r t s₁ s₂).1 τ₂ / t₂) :
    ∃ γ ∈ Gamma P 𝔫 cl, γ • τ₂ = τ₁ :=
  exists_gamma_smul_eq_of_ηU_and_torsCoord_prop P 𝔫 cl X
    (exists_gammaPrincipal_one_smul_eq_of_rmLevelRatioForm_eq P cl X ht₁ ht₂ hlev).1
    fun t ↦ torsCoord_proportional_of_torsRatioForm_eq he hr hr1 ht₁ ht₂ t (htors t)

end OrbitSeparation

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
