module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BruhatThetaQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FactorCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGenBuild
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaModularLaw
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadGaussCollapse
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularLawCZero
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Theta Multiplier (`3 ∣ r`), Bruhat Automorphy, and Level Bounds (`ThetaRatioForms`)

1. `rmThetaAb_exists_uniform_mul_of_dvd_three`: extends `rmThetaAb_exists_uniform_mul` at `n = 1`
   to any `r ≠ 0` with `3 ∣ r` (even or odd, covering `2 ∣ torsNorm 𝔫`).
2. `bruhatAutomorphy_pow_eight`: relates `bruhatAutomorphy ^ 8` to `C(γ) * (automorphyFactor 4 γ τ)⁻¹`.
3. `rmThetaRatioMod`, `ab_chars_mem_ratioMod`, `tors_chars_mem_ratioMod`: uniform level bounds.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section UniformMultiplierAndBruhat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma mem_inv_span_mul_iff' {a : F} (ha : a ≠ 0) (I : FractionalIdeal (𝓞 F)⁰ F) (x : F) :
    x ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ a)⁻¹ * I ↔ a * x ∈ I := by
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · intro hx; exact ⟨a * x, hx, by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]⟩

omit [NumberField.IsTotallyReal F] in
lemma inv_span_two_mul_le_of_dvd {r₁ r₂ : ℕ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hdvd : r₁ ∣ r₂)
    (e : F) (he : e ≠ 0) (I : FractionalIdeal (𝓞 F)⁰ F) :
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r₁ * 1 : F) * e))⁻¹ * I ≤
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r₂ * 1 : F) * e))⁻¹ * I := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : m ≠ 0 := right_ne_zero_of_mul hr₂
  intro x hx
  have h1 : (2 * r₁ * 1 : F) * e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hr₁)) one_ne_zero) he
  have h2 : (2 * (r₁ * m : ℕ) * 1 : F) * e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hr₂)) one_ne_zero) he
  rw [mem_inv_span_mul_iff' h2]
  have hmem := (mem_inv_span_mul_iff' h1 _ _).mp hx
  have heq : (2 * (r₁ * m : ℕ) * 1 : F) * e * x = (m : 𝓞 F) • ((2 * r₁ * 1 : F) * e * x) := by
    simp only [Algebra.smul_def, map_natCast, Nat.cast_mul]; ring
  rw [heq]; exact Submodule.smul_mem _ _ hmem

/-- Uniform `(a, b)`-independent multiplier for `rmThetaAb` at `n = 1` and any `r ≠ 0` with `3 ∣ r`. -/
theorem rmThetaAb_exists_uniform_mul_of_dvd_three {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {r : ℕ} (hr0 : r ≠ 0) (h3 : 3 ∣ r)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e 1 r) (τ : HilbertHalfSpace F) :
    ∃ μ : ℂ, μ ≠ 0 ∧ automorphyFactor 4 γ τ * μ ^ 8 = 1 ∧
      ∀ {a b : F},
        a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) →
        b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 →
        rmThetaAb e 1 a b (γ • τ) = μ * rmThetaAb e 1 a b τ := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hmul_ex : ∃ μ : ℂ, ∀ {a b : F},
      a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) →
      b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 →
      rmThetaAb e 1 a b (γ • τ) = μ * rmThetaAb e 1 a b τ := by
    by_cases hc : γ 1 0 = 0
    · exact ⟨1, fun ha hb ↦ by rw [one_mul]; exact rmThetaAb_c_zero he one_ne_zero hr0 hγ hc ha hb τ⟩
    · obtain ⟨γ', hdet', hGL, hc', hsmul, _, ⟨a₀, d₀, hA, hD⟩, hB, hC⟩ :=
        scale_unit_reduction_cNeZero hγ hc
      let J₀ := cosetJ0 e (γ' 1 0) 1 he0 one_ne_zero hc'
      let I₀ : Ideal (𝓞 F) := (J₀ : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
      have _ : Finite (𝓞 F ⧸ I₀) := finite_idealQuot (fun h ↦ J₀.ne_zero (by
        rw [← coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he one_ne_zero hc' hC)]
        change (I₀ : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h]; simp))
      let _ : Fintype (𝓞 F ⧸ I₀) := Fintype.ofFinite _
      let pre : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
        ∏ w : InfinitePlace F, (Real.sqrt (((1 : ℕ) : ℝ) * realEmb w e) : ℂ)⁻¹ *
          (-Complex.I * ((realEmb w (γ' 1 0) : ℂ) *
            ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 1 1) : ℂ)))) ^ (1 / 2 : ℂ)
      refine ⟨pre * ∑ u : 𝓞 F ⧸ I₀, (thetaCosetQuadForm he one_ne_zero hc' hdet' hA hD hB hC).q u,
        fun ha hb ↦ ?_⟩
      rw [← hsmul τ]
      exact rmThetaAb_cNeZero_eq_gauss_mul he one_ne_zero hr0 hGL hc' hdet' hA hD hB hC ha hb τ
  obtain ⟨μ, hμ⟩ := hmul_ex
  obtain ⟨s, hs_ne⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he odd_one (by decide : Odd 3) τ (by decide : 1 < 3) 0
  obtain ⟨C, a_s, b_s, ha_s, hb_s, hC_s⟩ :=
    rmLevelThetaCoord_eq_const_mul_rmThetaAb P he one_ne_zero (by norm_num : (3 : ℕ) ≠ 0) s
  have ha_s' : a_s ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [Nat.cast_one] using inv_span_two_mul_le_of_dvd (by norm_num) hr0 h3 e he0 _ (by simpa using ha_s)
  have hb_s' : b_s ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * (1 : ℕ) : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    simpa only [Nat.cast_one] using inv_span_two_mul_le_of_dvd (by norm_num) hr0 h3 e he0 _ (by simpa using hb_s)
  have hθ_ne : rmThetaAb e 1 a_s b_s τ ≠ 0 := fun h0 ↦ hs_ne (by rw [hC_s τ, h0, mul_zero])
  have hsl := congrFun (slash_rmThetaAb_pow_eight he one_ne_zero hr0 hγ ha_s' hb_s') τ
  simp only [slash, hμ ha_s' hb_s', mul_pow] at hsl
  have hpow8 : automorphyFactor 4 γ τ * μ ^ 8 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 8 hθ_ne) (by linear_combination hsl)
  exact ⟨μ, fun h0 ↦ by rw [h0, zero_pow (by norm_num), mul_zero] at hpow8; exact zero_ne_one hpow8,
    hpow8, fun ha hb ↦ hμ ha hb⟩

private lemma cpow_half_pow_eight' {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 8 = z ^ 4 := by
  have hsq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hsq]

theorem bruhatAutomorphy_pow_eight {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ τ : HilbertHalfSpace F,
      bruhatAutomorphy hγ hα τ ^ 8 = C * (automorphyFactor 4 γ τ)⁻¹ := by
  let α := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let β := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ : F := (γ.det : F)
  have hΔ : Δ ≠ 0 := ne_zero_of_isTotallyPositive (mem_GL2Plus_iff.mp hγ)
  have hdet_eq : α * d - β * c = Δ := by
    rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
  let C_pre : ℂ := (∏ w : InfinitePlace F, (realEmb w (α / Δ) : ℂ) ^ 4) * detNormFactor 4 γ
  have hC_ne : C_pre ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero 4 ?_) ?_
    · exact Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr (div_ne_zero hα hΔ))
    · rw [detNormFactor, Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
        ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero))) _).ne'
  refine ⟨C_pre, hC_ne, fun τ ↦ ?_⟩
  let hs := isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ)
  have hfac (w : InfinitePlace F) :
      (realEmb w (c / α) : ℂ) * ((borelMat (α ^ 2 / Δ) (α * β / Δ)
          (ne_zero_of_isTotallyPositive hs) • τ) w : ℂ) + 1 =
        (realEmb w (α / Δ) : ℂ) * (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
    have hαw : (realEmb w α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hα)
    have hΔw : (realEmb w Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hΔ)
    have hdetw : (realEmb w α : ℂ) * (realEmb w d : ℂ) - (realEmb w β : ℂ) * (realEmb w c : ℂ) =
        (realEmb w Δ : ℂ) := by
      exact_mod_cast (by simpa [map_sub, map_mul] using congrArg (realEmb w) hdet_eq)
    rw [borelMat_smul_coe hs]
    change (realEmb w (c / α) : ℂ) * ((realEmb w (α ^ 2 / Δ) : ℂ) * (τ w : ℂ) +
        (realEmb w (α * β / Δ) : ℂ)) + 1 =
      (realEmb w (α / Δ) : ℂ) * ((realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ))
    simp only [map_div₀, map_pow, map_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
    field_simp [hαw, hΔw]; linear_combination -hdetw
  have hne_w (w : InfinitePlace F) :
      (realEmb w (c / α) : ℂ) * ((borelMat (α ^ 2 / Δ) (α * β / Δ)
          (ne_zero_of_isTotallyPositive hs) • τ) w : ℂ) + 1 ≠ 0 := by
    rw [hfac w]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr (div_ne_zero hα hΔ)))
      (UpperHalfPlane.denom_ne_zero _ _)
  have hprod8 : bruhatAutomorphy hγ hα τ ^ 8 =
      (∏ w : InfinitePlace F, (realEmb w (α / Δ) : ℂ) ^ 4) *
        ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ 4 := by
    calc bruhatAutomorphy hγ hα τ ^ 8
        = ∏ w : InfinitePlace F,
            (((realEmb w (c / α) : ℂ) * ((borelMat (α ^ 2 / Δ) (α * β / Δ)
                (ne_zero_of_isTotallyPositive hs) • τ) w : ℂ) + 1) ^ (1 / 2 : ℂ)) ^ 8 := by
            rw [bruhatAutomorphy, ← Finset.prod_pow]
      _ = ∏ w : InfinitePlace F,
            ((realEmb w (α / Δ) : ℂ) ^ 4 * UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ 4) := by
            refine Finset.prod_congr rfl fun w _ ↦ ?_
            rw [cpow_half_pow_eight' (hne_w w), hfac w, mul_pow]
      _ = (∏ w : InfinitePlace F, (realEmb w (α / Δ) : ℂ) ^ 4) *
            ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ 4 :=
            Finset.prod_mul_distrib
  have hdet4_ne : detNormFactor 4 γ ≠ 0 := by
    rw [detNormFactor, Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
      ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero))) _).ne'
  rw [hprod8]
  dsimp only [C_pre]
  rw [automorphyFactor, mul_inv]
  have hden : (∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ (-4 : ℤ))⁻¹ =
      ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ 4 := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_inv]
  rw [hden]; field_simp [hdet4_ne]

end UniformMultiplierAndBruhat

section RatioModBounds

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Level modulus `3 * r_k^(i_k + 1) * torsNorm 𝔫` covering all `.ab` and `.tors` characteristics. -/
def rmThetaRatioMod (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c_k : NarrowClassGroup F) : ℕ :=
  3 * U.G.r c_k ^ (U.G.i c_k + 1) * torsNorm 𝔫

lemma rmThetaRatioMod_ne_zero (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c_k : NarrowClassGroup F) : rmThetaRatioMod U 𝔫 c_k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (U.G.hr c_k).pos.ne')) (torsNorm_ne_zero 𝔫)

lemma three_dvd_rmThetaRatioMod (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c_k : NarrowClassGroup F) : 3 ∣ rmThetaRatioMod U 𝔫 c_k :=
  ⟨U.G.r c_k ^ (U.G.i c_k + 1) * torsNorm 𝔫, by dsimp only [rmThetaRatioMod]; ring⟩

lemma ab_chars_mem_ratioMod (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c_k : NarrowClassGroup F) (ω : OrbitΩ U.G c_k) (s : OrbitT U.G c_k) :
    let u₀ := rmLevelU0 (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1)) ω
    let u₁ := rmLevelU1 (P.t c_k) (U.G.e c_k) (U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1)) ω
    let v₀ := rmLevelU0 (P.t c_k) (U.G.e c_k) (U.G.r c_k * U.G.r c_k * 1) s
    let v₁ := rmLevelU1 (P.t c_k) (U.G.e c_k) (U.G.r c_k * U.G.r c_k * 1) s
    (U.G.r c_k : F) * (u₀ + v₀) ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * rmThetaRatioMod U 𝔫 c_k * (1 : ℕ) : F) * U.G.e c_k))⁻¹ *
        (P.t c_k : FractionalIdeal (𝓞 F)⁰ F) ∧
    (U.G.r c_k : F) * (u₁ + v₁) ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * rmThetaRatioMod U 𝔫 c_k * (1 : ℕ) : F) * U.G.e c_k))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 := by
  intro u₀ u₁ v₀ v₁
  have he0 := ne_zero_of_isTotallyPositive (U.G.he c_k).2.1
  have hr0 := (U.G.hr c_k).pos.ne'
  have hN1_0 : U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1) ≠ 0 := by positivity
  have hN0_0 : U.G.r c_k * U.G.r c_k * 1 ≠ 0 := by positivity
  have hdvd : U.G.r c_k ^ (U.G.i c_k + 1) ∣ rmThetaRatioMod U 𝔫 c_k :=
    ⟨3 * torsNorm 𝔫, by dsimp only [rmThetaRatioMod]; ring⟩
  simpa only [Nat.cast_one] using And.intro
    (inv_span_two_mul_le_of_dvd (pow_ne_zero _ hr0) (rmThetaRatioMod_ne_zero U 𝔫 c_k) hdvd (U.G.e c_k) he0 _ (by
      rw [mem_inv_span_mul_iff' (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Nat.cast_ne_zero.mpr (pow_ne_zero _ hr0))) one_ne_zero) he0)]
      have h1 := mul_rmLevelU0_mem_P (P.t c_k) he0 hN1_0 ω
      have h2 := mul_rmLevelU0_mem_P (P.t c_k) he0 hN0_0 s
      have hsum : (2 * (U.G.r c_k ^ (U.G.i c_k + 1) : ℕ) * 1 : F) * U.G.e c_k * ((U.G.r c_k : F) * (u₀ + v₀)) =
          (2 : 𝓞 F) • ((U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1) : ℕ) * U.G.e c_k * u₀) +
          (2 * U.G.r c_k ^ U.G.i c_k : 𝓞 F) • ((U.G.r c_k * U.G.r c_k * 1 : ℕ) * U.G.e c_k * v₀) := by
        simp only [Algebra.smul_def, map_ofNat, map_mul, map_pow, map_natCast, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_one]; rw [pow_succ]; ring
      rw [hsum]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)))
    (inv_span_two_mul_le_of_dvd (pow_ne_zero _ hr0) (rmThetaRatioMod_ne_zero U 𝔫 c_k) hdvd (U.G.e c_k) he0 _ (by
      rw [mem_inv_span_mul_iff' (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Nat.cast_ne_zero.mpr (pow_ne_zero _ hr0))) one_ne_zero) he0)]
      have h1 := mul_rmLevelU1_mem_dual (P.t c_k) he0 hN1_0 ω
      have h2 := mul_rmLevelU1_mem_dual (P.t c_k) he0 hN0_0 s
      have hsum : (2 * (U.G.r c_k ^ (U.G.i c_k + 1) : ℕ) * 1 : F) * U.G.e c_k * ((U.G.r c_k : F) * (u₁ + v₁)) =
          (2 : 𝓞 F) • ((U.G.r c_k ^ U.G.i c_k * (U.G.r c_k * U.G.r c_k * 1) : ℕ) * U.G.e c_k * u₁) +
          (2 * U.G.r c_k ^ U.G.i c_k : 𝓞 F) • ((U.G.r c_k * U.G.r c_k * 1 : ℕ) * U.G.e c_k * v₁) := by
        simp only [Algebra.smul_def, map_ofNat, map_mul, map_pow, map_natCast, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_one]; rw [pow_succ]; ring
      rw [hsum]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)))

lemma tors_chars_mem_ratioMod (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c_k : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c_k) (s : OrbitT U.G c_k) :
    let v₀ := rmLevelU0 (P.t c_k) (U.G.e c_k) (U.G.r c_k * U.G.r c_k * 1) s
    let v₁ := rmLevelU1 (P.t c_k) (U.G.e c_k) (U.G.r c_k * U.G.r c_k * 1) s
    (U.G.r c_k : F) * (0 + v₀) ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * rmThetaRatioMod U 𝔫 c_k * (1 : ℕ) : F) * U.G.e c_k))⁻¹ *
        (P.t c_k : FractionalIdeal (𝓞 F)⁰ F) ∧
    (U.G.r c_k : F) * (muTorsRep t + v₁) ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * rmThetaRatioMod U 𝔫 c_k * (1 : ℕ) : F) * U.G.e c_k))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 := by
  intro v₀ v₁
  have he0 := ne_zero_of_isTotallyPositive (U.G.he c_k).2.1
  have hN0_0 : U.G.r c_k * U.G.r c_k * 1 ≠ 0 := by have := (U.G.hr c_k).pos.ne'; positivity
  have hM_ne : (2 * (rmThetaRatioMod U 𝔫 c_k : F) * (1 : ℕ) : F) * U.G.e c_k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Nat.cast_ne_zero.mpr (rmThetaRatioMod_ne_zero U 𝔫 c_k))) (by norm_num)) he0
  refine ⟨?_, ?_⟩
  · rw [zero_add, mem_inv_span_mul_iff' hM_ne]
    have h2 := mul_rmLevelU0_mem_P (P.t c_k) he0 hN0_0 s
    have heq : (2 * (rmThetaRatioMod U 𝔫 c_k : F) * (1 : ℕ) : F) * U.G.e c_k * ((U.G.r c_k : F) * v₀) =
        ((2 * 3 * U.G.r c_k ^ U.G.i c_k * torsNorm 𝔫 : ℕ) : 𝓞 F) •
          ((U.G.r c_k * U.G.r c_k * 1 : ℕ) * U.G.e c_k * v₀) := by
      rw [Algebra.smul_def, map_natCast, rmThetaRatioMod]
      push_cast; rw [pow_succ]; ring
    rw [heq]; exact Submodule.smul_mem _ _ h2
  · rw [mem_inv_span_mul_iff' hM_ne]
    have ht_mem : (torsNorm 𝔫 : F) * U.G.e c_k * muTorsRep t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm1 : U.G.e c_k ∈ (P.t c_k : FractionalIdeal (𝓞 F)⁰ F) := (U.G.he c_k).1
      have hm2 : (torsNorm 𝔫 : F) * muTorsRep t ∈
          (P.t c_k : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 :=
        muTorsRep_torsNorm_mem P 𝔫 c_k t
      have hprod := FractionalIdeal.mul_mem_mul hm1 hm2
      rw [← mul_assoc, mul_inv_cancel₀ (P.t c_k).ne_zero, one_mul] at hprod
      rwa [mul_comm (torsNorm 𝔫 : F) (U.G.e c_k), mul_assoc]
    have hv_mem := mul_rmLevelU1_mem_dual (P.t c_k) he0 hN0_0 s
    have hsum : (2 * (rmThetaRatioMod U 𝔫 c_k : F) * (1 : ℕ) : F) * U.G.e c_k * ((U.G.r c_k : F) * (muTorsRep t + v₁)) =
        (2 * 3 * U.G.r c_k ^ (U.G.i c_k + 2) : 𝓞 F) • ((torsNorm 𝔫 : F) * U.G.e c_k * muTorsRep t) +
        (2 * 3 * U.G.r c_k ^ U.G.i c_k * torsNorm 𝔫 : 𝓞 F) •
          ((U.G.r c_k * U.G.r c_k * 1 : ℕ) * U.G.e c_k * v₁) := by
      simp only [Algebra.smul_def, map_mul, map_ofNat, map_pow, map_natCast, rmThetaRatioMod]
      push_cast; ring
    rw [hsum]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ ht_mem) (Submodule.smul_mem _ _ hv_mem)

end RatioModBounds

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
