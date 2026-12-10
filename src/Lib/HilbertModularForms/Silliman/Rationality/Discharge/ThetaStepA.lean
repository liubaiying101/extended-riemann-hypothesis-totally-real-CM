module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GammaWhitehead
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaIdealFactor
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaVerticalLimits
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Step A & `c = 0` Case of `Γ₀ ≤ Scalar((𝓞 F)ˣ) · Gamma P 𝔫 cl` (`ThetaStepA`)

1. `gamma_mem_of_c_zero`: if `γ ∈ GammaPrincipal P 1 cl` has `γ 1 0 = 0`, then
   `∃ v : (𝓞 F)ˣ, scUnit v * γ ∈ Gamma P 𝔫 cl`.
2. `theta_coset_sum_c0_ne_zero` (Step A): for `γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀` with `c = γ 1 0 ≠ 0`,
   evaluating `slash W₀ γ` on `(rmThetaAb e 4 0 u₁)^{4 · 2^g}` along `γ⁻¹ • (i y)` as `y → +∞`
   forces the `ξ = 0` coset sum `C₀(0, u₁)` to be nonzero.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section StepA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exp_two_pi_I_trace_eq_one {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w t : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht
    1 (FractionalIdeal.one_mem_one _)
  have htr : ∑ w : InfinitePlace F, (realEmb w t : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, show t = t * 1 from (mul_one t).symm,
      ← Algebra.traceForm_apply, ← hm]; simp
  rw [htr, show 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

omit [NumberField.IsTotallyReal F] in
/-- Upper-triangular elements (`γ 1 0 = 0`) of `GammaPrincipal P 1 cl` scale into `Gamma P 𝔫 cl`. -/
theorem gamma_mem_of_c_zero (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GammaPrincipal P 1 cl)
    (hc0 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ∃ v : (𝓞 F)ˣ, scUnit v * γ ∈ Gamma P 𝔫 cl := by
  obtain ⟨hpos, ha1, -, hb, -, hd1, -, ⟨u₀, hdet⟩⟩ := (mem_GammaPrincipal_iff P 1 cl).mp hγ
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha1
  obtain ⟨d₀, hd₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hd1
  have hmul : a₀ * d₀ = (u₀ : 𝓞 F) := FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
    have hdet' : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 =
        ((u₀ : 𝓞 F) : F) := by
      have hd : (γ : Matrix (Fin 2) (Fin 2) F).det = ((u₀ : 𝓞 F) : F) := by
        simpa [Units.coe_map] using (congrArg Units.val hdet).symm
      rw [Matrix.det_fin_two] at hd; exact hd
    rw [map_mul, ha₀, hd₀]; linear_combination hdet' + (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * hc0
  let v : (𝓞 F)ˣ := ⟨d₀, a₀ * u₀⁻¹.1,
    FaithfulSMul.algebraMap_injective (𝓞 F) F (by
      push_cast; calc (d₀ : F) * ((a₀ : F) * ((u₀⁻¹ : (𝓞 F)ˣ) : F))
          = ((a₀ * d₀ : 𝓞 F) : F) * ((u₀⁻¹ : (𝓞 F)ˣ) : F) := by push_cast; ring
        _ = ((u₀ : 𝓞 F) : F) * ((u₀⁻¹ : (𝓞 F)ˣ) : F) := by rw [hmul]
        _ = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]),
    FaithfulSMul.algebraMap_injective (𝓞 F) F (by
      push_cast; calc ((a₀ : F) * ((u₀⁻¹ : (𝓞 F)ˣ) : F)) * (d₀ : F)
          = ((a₀ * d₀ : 𝓞 F) : F) * ((u₀⁻¹ : (𝓞 F)ˣ) : F) := by push_cast; ring
        _ = ((u₀ : 𝓞 F) : F) * ((u₀⁻¹ : (𝓞 F)ˣ) : F) := by rw [hmul]
        _ = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])⟩
  have hsc_mul (i j : Fin 2) :
      ((scUnit v⁻¹ * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
        ((v⁻¹ : (𝓞 F)ˣ) : F) * (γ : Matrix (Fin 2) (Fin 2) F) i j := by
    change ((scUnit v⁻¹ : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) i j = _
    rw [scUnit_coe]; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨v⁻¹, (mem_Gamma_iff P 𝔫 cl).mpr ⟨(GL2Plus F).mul_mem (scUnit_mem_GL2Plus v⁻¹) hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsc_mul, ← ha₀, ← map_mul]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨_, rfl⟩
  · rw [hsc_mul, ← Algebra.smul_def]
    have hb' : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * 1 :=
      (mul_le_mul' le_rfl (FractionalIdeal.coeIdeal_le_one (I := (1 : (Ideal (𝓞 F))⁰).1))) hb
    rw [mul_one] at hb'; exact Submodule.smul_mem _ _ hb'
  · rw [hsc_mul, hc0, mul_zero]; exact Submodule.zero_mem _
  · rw [hsc_mul, ← hd₀, show d₀ = (v : 𝓞 F) from rfl, ← map_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one]
    exact FractionalIdeal.one_mem_one _
  · rw [hsc_mul, ← hd₀, show d₀ = (v : 𝓞 F) from rfl, ← map_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one, sub_self]
    exact Submodule.zero_mem _
  · refine ⟨v⁻¹ ^ 2 * u₀, Units.ext ?_⟩
    simp only [Units.coe_map, map_mul, map_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, scUnit_det, ← hdet]; rfl

omit [NumberField.IsTotallyReal F] in
lemma periodIdeal_mul_inv (P : PolarizationData F) (cl : NarrowClassGroup F) :
    ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
  have hdp' := (FractionalIdeal.dual_eq_mul_inv ℤ ℚ
    (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)).symm.trans (dual_periodIdeal P cl)
  have hdp'' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := congrArg (· * (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) hdp'
    rw [mul_assoc, inv_mul_cancel₀ (periodIdeal P cl).ne_zero, mul_one] at h1
    exact h1
  have h1 : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hdp'', ← mul_assoc, inv_mul_cancel₀ (P.t cl).ne_zero, one_mul]
  rw [h1, mul_inv, inv_inv, mul_comm]

/-- Step A: nonvanishing of the `ξ = 0` Fourier/Poisson coset sum of `rmThetaAb e 4 0 u₁`. -/
theorem theta_coset_sum_c0_ne_zero (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0)
    (s₂ : RMDualIndex1 (P.t cl) (ep_fn P 𝔫 cl).e (extEvenLevel F 𝔫))
    {M : ℕ} (hM : 0 < M)
    (hM1 : 4 * (ep_fn P 𝔫 cl).e * (M : F) *
      (-((γ : Matrix (Fin 2) (Fin 2) F) 1 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hM3 : 4 * (ep_fn P 𝔫 cl).e * (M : F) *
      rmLevelU1 (P.t cl) (ep_fn P 𝔫 cl).e (extEvenLevel F 𝔫) (0, s₂) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hM4 : 2 * (ep_fn P 𝔫 cl).e * (M : F) ^ 2 *
      (-((γ : Matrix (Fin 2) (Fin 2) F) 1 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)})] :
    let ep := ep_fn P 𝔫 cl
    let α : F := -((γ : Matrix (Fin 2) (Fin 2) F) 1 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0)
    let u₁ : F := rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) (0, s₂)
    ∑ q : 𝓞 F ⧸ Ideal.span {(M : 𝓞 F)},
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((4 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) ^ 2 *
            (realEmb w α : ℂ) +
          ((8 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) *
            (realEmb w u₁ : ℂ))) ≠ 0 := by
  intro ep α u₁
  let pkg := pkg_fn hF P 𝔫 cl
  obtain ⟨c_γ, hc_pow, -, -, hsl_all⟩ := exists_slash_const_of_mem_Γ₀ hF ep pkg hγ
  have hc_ne : c_γ ≠ 0 := fun h0 ↦ by
    have hpow := hc_pow; rw [h0, zero_pow (extIndexInOne_pos ep).ne'] at hpow; exact zero_ne_one hpow
  let s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) := (0, s₂)
  have hu0 : rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s = 0 := by simp [rmLevelU0, s]
  have hu1 : rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s = u₁ := rfl
  let a : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let u : F := (γ.det : F)
  have hdet_eq : a * d - b * c = u := by
    have hd : (γ : Matrix (Fin 2) (Fin 2) F).det = u := rfl
    rwa [Matrix.det_fin_two] at hd
  have hγ_pos : γ ∈ GL2Plus F := (pkg.hΓ₀G hγ).1
  have hu_pos : NumberField.IsTotallyPositive u := mem_GL2Plus_iff.mp hγ_pos
  have hc_w (w : InfinitePlace F) : realEmb w c ≠ 0 := mt (map_eq_zero (realEmb w)).mp hc
  have hu_w (w : InfinitePlace F) : 0 < realEmb w u :=
    NumberField.isTotallyPositive_iff.mp hu_pos w (IsTotallyReal.isReal w)
  let σ_y (y : ℝ) (hy : 0 < y) : HilbertHalfSpace F := fun _ ↦ ⟨y * Complex.I, by simp [hy]⟩
  let τ_y (y : ℝ) (hy : 0 < y) : HilbertHalfSpace F := γ⁻¹ • σ_y y hy
  have hζ_im (y : ℝ) (hy : 0 < y) (w : InfinitePlace F) :
      0 < (((τ_y y hy w : ℂ) - (realEmb w α : ℂ))).im := by
    simpa [Complex.sub_im] using (τ_y y hy w).im_pos
  let ζ_y (y : ℝ) (hy : 0 < y) : HilbertHalfSpace F :=
    fun w ↦ ⟨(τ_y y hy w : ℂ) - (realEmb w α : ℂ), hζ_im y hy w⟩
  have hJ_ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hM.ne')
  let J := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F)) hJ_ne
  let C_norm : ℂ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
    Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  let W₀ : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hden_eq (y : ℝ) (hy : 0 < y) (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ) (τ_y y hy w) = (realEmb w c : ℂ) * (ζ_y y hy w : ℂ) := by
    change (realEmb w c : ℂ) * (τ_y y hy w : ℂ) + (realEmb w d : ℂ) =
      (realEmb w c : ℂ) * ((τ_y y hy w : ℂ) - (realEmb w (-(d / c)) : ℂ))
    have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_w w)
    simp only [map_neg, map_div₀, Complex.ofReal_neg, Complex.ofReal_div]
    field_simp [hcw]; ring
  let Jdual := Units.mk0 (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero)
  let C_ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) → ℂ := fun ξ ↦
    ∑ q : 𝓞 F ⧸ Ideal.span {(M : 𝓞 F)},
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((4 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) ^ 2 *
            (realEmb w α : ℂ) +
          ((8 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) *
            (realEmb w u₁ : ℂ) +
          2 * (realEmb w (ξ : F) : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ)))
  have hCξ_bdd : ∃ B : ℝ, ∀ ξ, ‖C_ξ ξ‖ ≤ B := by
    refine ⟨Fintype.card (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}), fun ξ ↦ (norm_sum_le _ _).trans_eq ?_⟩
    have hnorm1 (q : 𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :
        ‖Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((4 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) ^ 2 *
              (realEmb w α : ℂ) +
            ((8 : ℝ) * realEmb w ep.e : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ) *
              (realEmb w u₁ : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) * (realEmb w (Quotient.out q : 𝓞 F) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp, Real.exp_eq_one_iff]
      simp [Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im, sq]
    exact (Finset.sum_congr rfl fun q _ ↦ hnorm1 q).trans (by simp)
  let A : InfinitePlace F → ℝ := fun w ↦ (realEmb w c) ^ 2 / (4 * realEmb w ep.e * realEmb w u)
  let φ : InfinitePlace F → ℝ := fun w ↦ -(realEmb w a * realEmb w c) / (4 * realEmb w ep.e * realEmb w u)
  have hA : ∀ w, 0 < A w := fun w ↦ div_pos (sq_pos_iff.mpr (hc_w w))
    (mul_pos (mul_pos (by norm_num) (NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)))
      (hu_w w))
  have hinv_ζ (y : ℝ) (hy : 0 < y) (w : InfinitePlace F) :
      (-1 / (ζ_y y hy w : ℂ)) / ((4 : ℝ) * realEmb w ep.e : ℂ) =
        (A w : ℂ) * Complex.I * (y : ℂ) + (φ w : ℂ) := by
    have hcw : (realEmb w c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_w w)
    have huw : (realEmb w u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu_w w).ne'
    have hew : (realEmb w ep.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)).ne'
    let D_w : ℂ := -(realEmb w c : ℂ) * ((y : ℂ) * Complex.I) + (realEmb w a : ℂ)
    have hden_nz : D_w ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [D_w, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero, zero_im] at him
      exact hc_w w (by nlinarith)
    have hτw : (τ_y y hy w : ℂ) =
        ((realEmb w d : ℂ) * ((y : ℂ) * Complex.I) - (realEmb w b : ℂ)) / D_w := by
      have hinv_pos := (GL2Plus F).inv_mem hγ_pos
      have hu0 : u ≠ 0 := fun h0 ↦ (hu_w (Classical.arbitrary _)).ne' (by simp [h0])
      let G_inv : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
        !![u⁻¹ * d, u⁻¹ * (-b); u⁻¹ * (-c), u⁻¹ * a] <| by
          rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (u⁻¹ * d) * (u⁻¹ * a) - (u⁻¹ * (-b)) * (u⁻¹ * (-c)) =
              u⁻¹ * u⁻¹ * (a * d - b * c) by ring, hdet_eq]
          exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hu0)) hu0
      have hG_coe : (G_inv : Matrix (Fin 2) (Fin 2) F) = !![u⁻¹ * d, u⁻¹ * (-b); u⁻¹ * (-c), u⁻¹ * a] := rfl
      have hγ_inv : γ⁻¹ = G_inv := inv_eq_of_mul_eq_one_right <| by
        ext i j; change ((γ : Matrix (Fin 2) (Fin 2) F) * (G_inv : Matrix (Fin 2) (Fin 2) F)) i j =
          (1 : Matrix (Fin 2) (Fin 2) F) i j
        rw [hG_coe]
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
        · change a * (u⁻¹ * d) + b * (u⁻¹ * (-c)) = 1
          rw [show a * (u⁻¹ * d) + b * (u⁻¹ * (-c)) = u⁻¹ * (a * d - b * c) by ring, hdet_eq, inv_mul_cancel₀ hu0]
        · change a * (u⁻¹ * (-b)) + b * (u⁻¹ * a) = 0; ring
        · change c * (u⁻¹ * d) + d * (u⁻¹ * (-c)) = 0; ring
        · change c * (u⁻¹ * (-b)) + d * (u⁻¹ * a) = 1
          rw [show c * (u⁻¹ * (-b)) + d * (u⁻¹ * a) = u⁻¹ * (a * d - b * c) by ring, hdet_eq, inv_mul_cancel₀ hu0]
      change ((γ⁻¹ • σ_y y hy) w : ℂ) = _
      rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hinv_pos w), hγ_inv]
      simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
        hG_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, map_neg, map_inv₀, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, σ_y]
      change ((realEmb w u : ℂ)⁻¹ * (realEmb w d : ℂ) * ((y : ℂ) * Complex.I) +
          (realEmb w u : ℂ)⁻¹ * -(realEmb w b : ℂ)) /
        ((realEmb w u : ℂ)⁻¹ * -(realEmb w c : ℂ) * ((y : ℂ) * Complex.I) +
          (realEmb w u : ℂ)⁻¹ * (realEmb w a : ℂ)) = _
      have hD_eq : (realEmb w u : ℂ)⁻¹ * -(realEmb w c : ℂ) * ((y : ℂ) * Complex.I) +
          (realEmb w u : ℂ)⁻¹ * (realEmb w a : ℂ) = (realEmb w u : ℂ)⁻¹ * D_w := by
        dsimp only [D_w]; ring
      rw [hD_eq, show (realEmb w u : ℂ)⁻¹ * (realEmb w d : ℂ) * ((y : ℂ) * Complex.I) +
          (realEmb w u : ℂ)⁻¹ * -(realEmb w b : ℂ) =
          (realEmb w u : ℂ)⁻¹ * ((realEmb w d : ℂ) * ((y : ℂ) * Complex.I) - (realEmb w b : ℂ)) by ring]
      exact mul_div_mul_left _ _ (inv_ne_zero huw)
    have hζw : (ζ_y y hy w : ℂ) = (realEmb w u : ℂ) / ((realEmb w c : ℂ) * D_w) := by
      change (τ_y y hy w : ℂ) - (realEmb w α : ℂ) = _
      rw [hτw]; simp only [α, map_neg, map_div₀, Complex.ofReal_neg, Complex.ofReal_div]
      have hdetC : (realEmb w a : ℂ) * (realEmb w d : ℂ) - (realEmb w b : ℂ) * (realEmb w c : ℂ) =
          (realEmb w u : ℂ) := by
        simpa only [map_sub, map_mul, Complex.ofReal_sub, Complex.ofReal_mul] using
          congrArg (fun z : F ↦ (realEmb w z : ℂ)) hdet_eq
      rw [sub_neg_eq_add, div_add_div _ _ hden_nz hcw, mul_comm D_w (realEmb w c : ℂ)]
      congr 1; dsimp only [D_w]; linear_combination hdetC
    rw [hζw]
    have h4C : (4 : ℂ) ≠ 0 := by norm_num
    have hdiv_inv : -1 / ((realEmb w u : ℂ) / ((realEmb w c : ℂ) * D_w)) /
        ((4 : ℝ) * realEmb w ep.e : ℂ) =
        -((realEmb w c : ℂ) * D_w) / ((4 : ℂ) * (realEmb w ep.e : ℂ) * (realEmb w u : ℂ)) := by
      push_cast; field_simp [hcw, huw, hew, h4C]
    rw [hdiv_inv]; dsimp only [A, φ, D_w]; push_cast
    field_simp [hcw, huw, hew, h4C]; ring
  have hLHS_eq (y : ℝ) (hy : 0 < y) :
      detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)) *
          (rmThetaAb ep.e 4 0 u₁ (σ_y y hy)) ^ (4 * 2 ^ Module.finrank ℚ F) =
        c_γ * C_norm ^ (4 * 2 ^ Module.finrank ℚ F) *
          (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
          (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F), C_ξ ξ *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I * (y : ℂ) + (φ w : ℂ)))) ^
            (4 * 2 ^ Module.finrank ℚ F) := by
    have hsl := hsl_all (Sum.inr (Sum.inl s)) (τ_y y hy)
    have hgam : γ • τ_y y hy = σ_y y hy := smul_inv_smul γ (σ_y y hy)
    have hrhs_s : (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 (τ_y y hy) =
        rmThetaAb ep.e 4 0 u₁ (τ_y y hy) ^ (4 * 2 ^ Module.finrank ℚ F) := by
      simp [rmExtNullForm, rmExtNullCoords, hu0, hu1]
    have hlhs_s : (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 (γ • τ_y y hy) =
        rmThetaAb ep.e 4 0 u₁ (σ_y y hy) ^ (4 * 2 ^ Module.finrank ℚ F) := by
      rw [hgam]; simp [rmExtNullForm, rmExtNullCoords, hu0, hu1]
    have hpois := rmThetaAb_coset_poisson ep.he.2.1 hM 0 u₁ α hM1
      (by rw [mul_zero, zero_mul]; exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)).zero_mem)
      hM3 hM4 (ζ_y y hy) (τ_y y hy) (fun w ↦ by change (τ_y y hy w : ℂ) = _ + (_ - _); ring) J rfl
    simp only [add_zero] at hpois
    change automorphyFactor W₀ γ (τ_y y hy) *
        (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 (γ • τ_y y hy) =
      c_γ * (rmExtNullForm ep (Sum.inr (Sum.inl s))).1 (τ_y y hy) at hsl
    rw [hlhs_s, hrhs_s, automorphyFactor] at hsl
    simp_rw [hden_eq y hy, mul_zpow, Finset.prod_mul_distrib] at hsl
    rw [hpois, mul_pow, mul_pow, ← Finset.prod_pow] at hsl
    have hcpow_w (w : InfinitePlace F) :
        ((-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ) * (ζ_y y hy w : ℂ)) ^ (-(1 / 2 : ℂ))) ^
          (4 * 2 ^ Module.finrank ℚ F) =
        (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀) * (ζ_y y hy w : ℂ) ^ (-W₀) := by
      have hexp : ((4 * 2 ^ Module.finrank ℚ F : ℕ) : ℂ) * -(1 / 2 : ℂ) = ((-W₀ : ℤ) : ℂ) := by
        dsimp only [W₀]; push_cast; ring
      rw [← Complex.cpow_nat_mul, hexp, Complex.cpow_intCast, mul_zpow]
    have hζ_prod_nz : (∏ w : InfinitePlace F, (ζ_y y hy w : ℂ) ^ (-W₀)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.ne_zero (ζ_y y hy w))
    simp_rw [hcpow_w, Finset.prod_mul_distrib] at hsl
    have hsum_congr :
        (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w ep.e : ℂ) * (-1 / (ζ_y y hy w : ℂ)))) =
        (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I * (y : ℂ) + (φ w : ℂ)))) :=
      tsum_congr fun ξ ↦ congrArg (C_ξ ξ * ·) <| congrArg Complex.exp <| congrArg _ <|
        Finset.sum_congr rfl fun w _ ↦ by rw [div_mul_eq_mul_div, mul_div_assoc, hinv_ζ y hy w]
    change _ = c_γ * (C_norm ^ (4 * 2 ^ Module.finrank ℚ F) *
        ((∏ x, (-Complex.I * ((4 : ℝ) * realEmb x ep.e : ℂ)) ^ (-W₀)) *
          ∏ x, (ζ_y y hy x : ℂ) ^ (-W₀)) *
        (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w ep.e : ℂ) *
              (-1 / (ζ_y y hy w : ℂ)))) ^ (4 * 2 ^ Module.finrank ℚ F)) at hsl
    rw [hsum_congr] at hsl
    have hsl' :
        (detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)) *
            (rmThetaAb ep.e 4 0 u₁ (σ_y y hy)) ^ (4 * 2 ^ Module.finrank ℚ F)) *
          (∏ w : InfinitePlace F, (ζ_y y hy w : ℂ) ^ (-W₀)) =
        (c_γ * C_norm ^ (4 * 2 ^ Module.finrank ℚ F) *
            (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
            (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
              C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
                (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I * (y : ℂ) + (φ w : ℂ)))) ^
              (4 * 2 ^ Module.finrank ℚ F)) *
          (∏ w : InfinitePlace F, (ζ_y y hy w : ℂ) ^ (-W₀)) := by
      linear_combination hsl
    exact mul_right_cancel₀ hζ_prod_nz hsl'
  have hlimL : Tendsto (fun y : ℝ ↦
      detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)) *
        (if hy : 0 < y then rmThetaAb ep.e 4 0 u₁ (σ_y y hy) else 0) ^
          (4 * 2 ^ Module.finrank ℚ F))
      atTop (𝓝 (detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)))) := by
    simpa only [one_pow, mul_one] using
      ((tendsto_rmThetaAb_vertical ep.he.2.1 u₁).pow (4 * 2 ^ Module.finrank ℚ F)).const_mul
        (detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)))
  have hlimR : Tendsto (fun y : ℝ ↦
      c_γ * C_norm ^ (4 * 2 ^ Module.finrank ℚ F) *
        (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
        (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I * (y : ℂ) + (φ w : ℂ)))) ^
          (4 * 2 ^ Module.finrank ℚ F))
      atTop (𝓝 (c_γ * C_norm ^ (4 * 2 ^ Module.finrank ℚ F) *
        (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
        (C_ξ 0) ^ (4 * 2 ^ Module.finrank ℚ F))) :=
    ((tendsto_dual_sum_atTop_zero Jdual C_ξ hCξ_bdd hA).pow _).const_mul _
  have hlim_ev :
      (fun y : ℝ ↦ detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)) *
        (if hy : 0 < y then rmThetaAb ep.e 4 0 u₁ (σ_y y hy) else 0) ^
          (4 * 2 ^ Module.finrank ℚ F)) =ᶠ[atTop]
      (fun y : ℝ ↦ c_γ * C_norm ^ (4 * 2 ^ Module.finrank ℚ F) *
        (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ (-W₀)) *
        (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I * (y : ℂ) + (φ w : ℂ)))) ^
          (4 * 2 ^ Module.finrank ℚ F)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [hy, ↓reduceDIte]; exact hLHS_eq y hy
  have heq_lim := tendsto_nhds_unique hlimL (hlimR.congr' hlim_ev.symm)
  have hLHS_nz : detNormFactor W₀ γ * (∏ w : InfinitePlace F, (realEmb w c : ℂ) ^ (-W₀)) ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun w _ ↦
      zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hc_w w)))
    rw [detNormFactor]; exact Complex.ofReal_ne_zero.mpr <| (Real.rpow_pos_of_pos
      (abs_pos.mpr (Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr
        (by exact_mod_cast (show u ≠ 0 from fun h0 ↦ (hu_w (Classical.arbitrary _)).ne' (by simp [h0])))))) _).ne'
  intro hC0_zero
  have hCξ0 : C_ξ 0 = 0 := by simpa [C_ξ] using hC0_zero
  rw [hCξ0, zero_pow (by positivity), mul_zero] at heq_lim
  exact hLHS_nz heq_lim

end StepA

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
