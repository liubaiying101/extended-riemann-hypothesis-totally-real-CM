module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylBase
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepA
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylReciprocity
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# General-`γ ∈ GL₂⁺(F)` Bruhat `q`-Series and Galois Shift Law (`BruhatThetaQSeries`)

Extends `e21ThetaQSeries` (`ThetaWeylBase` / `ThetaWeylReciprocity`) from `E₂₁(c)` to arbitrary
`γ ∈ GL₂⁺(F)` via the unified Bruhat decomposition:
- `gl2_smul_eq_e21_borel`: for `γ = [[α, β], [c, δ]] ∈ GL₂⁺(F)` with `α ≠ 0`,
  `γ • τ = E21 (c / α) • (borelMat (α² / Δ) (α * β / Δ) • τ)` (covering both `c = 0` and `c ≠ 0`).
- `rmThetaAb_e12_period` & `exists_e12_shift_00_ne_zero`: reduce `α = 0` to `α₁ ≠ 0` by `E12 m`.
- `bruhatThetaQSeries`, `isConvergentQSeries_bruhatThetaQSeries`, and `bruhatThetaQSeries_gal_shift`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section BruhatDecompAndGal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma galShiftedMat_mem_GL2Plus {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) :
    galShiftedMat γ hα D c_σ d_σ q₀ hcd ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, galShiftedMat_det]; exact mem_GL2Plus_iff.mp hγ

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma galShiftedMat_hMs {γ : GL (Fin 2) F} (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F)) :
    ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 /
        ((galShiftedMat γ hα D c_σ d_σ q₀ hcd).det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [galShiftedMat_det]; exact hMs

/-- Unified Bruhat factorization on `ℍ^F` for any `γ = [[α, β], [c, δ]] ∈ GL₂⁺(F)` with `α ≠ 0`. -/
theorem gl2_smul_eq_e21_borel {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) (τ : HilbertHalfSpace F) :
    let α := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
    let β := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
    let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let Δ : F := (γ.det : F)
    let hs : NumberField.IsTotallyPositive (α ^ 2 / Δ) :=
      isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ)
    γ • τ = E21 (c / α) • (borelMat (α ^ 2 / Δ) (α * β / Δ) (ne_zero_of_isTotallyPositive hs) • τ) := by
  intro α β c Δ hs
  have hΔ : Δ ≠ 0 := ne_zero_of_isTotallyPositive (mem_GL2Plus_iff.mp hγ)
  have hdet_eq : α * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - β * c = Δ := by
    rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
  ext w
  have hdetγ : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
  have hdetE : 0 < ((toGLReal w (E21 (c / α))).det : ℝ) := toGLReal_det_pos (E21_mem_GL2Plus _) w
  have hαw : (realEmb w α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hα)
  have hΔw : (realEmb w Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hΔ)
  let τb : HilbertHalfSpace F := borelMat (α ^ 2 / Δ) (α * β / Δ) (ne_zero_of_isTotallyPositive hs) • τ
  have hdenγ : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hdenE : UpperHalfPlane.denom (toGLReal w (E21 (c / α))) (τb w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hdetw : (realEmb w α : ℂ) * (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) -
      (realEmb w β : ℂ) * (realEmb w c : ℂ) = (realEmb w Δ : ℂ) := by
    exact_mod_cast (by simpa [map_sub, map_mul] using congrArg (realEmb w) hdet_eq)
  change ((γ • τ) w : ℂ) = ((E21 (c / α) • τb) w : ℂ)
  rw [smul_apply, smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdetγ,
    UpperHalfPlane.coe_smul_of_det_pos hdetE]
  simp only [τb, UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, E21_coe,
    Matrix.GeneralLinearGroup.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one, map_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, add_zero, borelMat_smul_coe hs] at hdenγ hdenE ⊢
  simp only [map_div₀, map_pow, map_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
    at hdenE ⊢
  rw [div_eq_div_iff hdenγ hdenE]
  change ((realEmb w α : ℂ) * (τ w : ℂ) + (realEmb w β : ℂ)) * _ =
    _ * ((realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ))
  field_simp [hαw, hΔw]
  linear_combination -((realEmb w α : ℂ) * (τ w : ℂ) + (realEmb w β : ℂ)) * hdetw

/-- Periodicity of `rmThetaAb` under `E12 m • τ = τ + m` when `m` clears `2 * dual⁻¹`. -/
theorem rmThetaAb_e12_period {e : F} {n : ℕ} (a b : F) {m : ℕ}
    (hm_e : ∃ y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      (m : F) * ((n : F) * e) = 2 * y)
    (hm_a : (m : F) * ((n : F) * e * a) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hm_a2 : ∃ y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      (m : F) * ((n : F) * e * a ^ 2) = 2 * y)
    (τ : HilbertHalfSpace F) :
    rmThetaAb e n a b (E12 (m : F) • τ) = rmThetaAb e n a b τ := by
  have he12 (w : InfinitePlace F) : (((E12 (m : F) • τ) w : UpperHalfPlane) : ℂ) = (τ w : ℂ) + (m : ℂ) := by
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos (E12_mem_GL2Plus (m : F)) w)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, E12_coe]
  obtain ⟨y_e, hy_e, hme⟩ := hm_e; obtain ⟨y_a2, hy_a2, hma2⟩ := hm_a2
  refine tsum_congr fun x : 𝓞 F ↦ ?_; simp only [rmThetaTerm, he12]
  have hmem : (m : F) * ((n : F) * e * ((x : F) + a) ^ 2) / 2 ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (m : F) * ((n : F) * e * ((x : F) + a) ^ 2) / 2 =
        (x ^ 2 : 𝓞 F) • y_e + x • ((m : F) * ((n : F) * e * a)) + y_a2 by
      simp only [Algebra.smul_def, map_pow]; linear_combination (x : F) ^ 2 / 2 * hme + (1 / 2 : F) * hma2]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy_e) (Submodule.smul_mem _ _ hm_a)) hy_a2
  conv_rhs => rw [← mul_one (Complex.exp _), ← exp_two_pi_I_trace_eq_one hmem, ← Complex.exp_add]
  congr 1; rw [show 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w ((m : F) * ((n : F) * e * ((x : F) + a) ^ 2) / 2) : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 * (m : ℂ) by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_div₀, map_mul, map_pow, map_add, map_natCast, map_ofNat, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]; ring]
  rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- Automorphy factor `∏_w ((c/α)_w ((α²/Δ)_w τ_w + (αβ/Δ)_w) + 1)^{1/2}` (independent of `e, n, a, b`). -/
def bruhatAutomorphy {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) (τ : HilbertHalfSpace F) : ℂ :=
  let hs := isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ)
  ∏ w : InfinitePlace F,
    ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) *
      ((borelMat ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F))
        ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))
        (ne_zero_of_isTotallyPositive hs) • τ) w : ℂ) + 1) ^ (1 / 2 : ℂ)

theorem bruhatAutomorphy_ne_zero {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) (τ : HilbertHalfSpace F) :
    bruhatAutomorphy hγ hα τ ≠ 0 := by
  let hs := isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ)
  refine Finset.prod_ne_zero_iff.mpr fun w _ h ↦ ?_
  have hd := UpperHalfPlane.denom_ne_zero
    (toGLReal w (E21 ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)))
    ((borelMat ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F))
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))
      (ne_zero_of_isTotallyPositive hs) • τ) w)
  simp only [toGLReal, UpperHalfPlane.denom, E21_coe, Matrix.GeneralLinearGroup.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, Complex.ofReal_one] at hd
  rw [Complex.cpow_eq_zero_iff] at h; exact hd h.1

/-- General-`γ` Bruhat `q`-series of `(bruhatAutomorphy hγ hα τ)⁻¹ * rmThetaAb e n a b (γ • τ)`. -/
def bruhatThetaQSeries {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (e : F) (he : NumberField.IsTotallyPositive e) (n M_W : ℕ) (hn : n ≠ 0) (a b : F)
    {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : FormalQSeries F M' ℂ :=
  borelQSeriesHom (isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ))
    ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F)) hMs
    (e21ThetaQSeries e he n M_W hn a b
      ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) M_L)

theorem isConvergentQSeries_bruhatThetaQSeries {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    {e : F} (he : NumberField.IsTotallyPositive e) {n M₀ M_W : ℕ} (hn : n ≠ 0)
    (hM0 : 0 < M₀) (hMW : 0 < M_W) {a b : F} {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hm_le : ∀ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}, ∀ m : 𝓞 F,
      quadE21 e n M_W m x₀ ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F))
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) *
      (2 * (n : F) * e)⁻¹ * 1 ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_b : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b) * (M_W : F) *
        ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})] [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    IsConvergentQSeries (bruhatThetaQSeries hγ hα e he n M_W hn a b hMs)
      (fun τ ↦ (bruhatAutomorphy hγ hα τ)⁻¹ * rmThetaAb e n a b (γ • τ)) := by
  have hconv := isConvergentQSeries_borelQSeriesHom
    (isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ))
    ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F)) hMs
    (isConvergentQSeries_e21ThetaQSeries he hn hM0 hMW hm_le hb_M0 hc1 hc_cross_b ha_MW)
  intro τ; obtain ⟨hs, hh⟩ := hconv τ
  refine ⟨hs, ?_⟩; dsimp only; rw [gl2_smul_eq_e21_borel hγ hα τ]; exact hh

/-- Congruence cancellation `e21ThetaQSeries(..., c_σ * (d_σ * c)) = e21ThetaQSeries(..., c)`. -/
theorem e21ThetaQSeries_c_mul_cancel {D c_σ d_σ : ℕ} (hD : 0 < D) (hEven : Even D)
    (hmod : (c_σ * d_σ) % D = 1 % D) {e : F} (he : NumberField.IsTotallyPositive e)
    {n M_W : ℕ} (hn : n ≠ 0) (a b c : F) (M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    e21ThetaQSeries e he n M_W hn a b ((c_σ : F) * ((d_σ : F) * c)) M_L =
      e21ThetaQSeries e he n M_W hn a b c M_L := by
  ext ν; dsimp only [e21ThetaQSeries]
  congr 1; refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [coeffE21Term]; congr 1; dsimp only [C_e21]
  refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  have hsplit (z : F) :
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w z : ℂ) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
            (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (-(((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * z) : ℂ)) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
            (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_neg, map_div₀, map_mul, map_pow, map_sub, map_natCast, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_natCast]; ring
  rw [hsplit, hsplit]
  have hx_neg : ((D / 2 : ℕ) : F) * (-(((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((D / 2 : ℕ) : F) * (-(((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) =
        -(((D / 2 : ℕ) : F) * ((((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c)) by ring]
    exact Submodule.neg_mem _ (hD_quad (Quotient.out r₀))
  rw [show -(((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * ((c_σ : F) * ((d_σ : F) * c)) =
      (c_σ : F) * ((d_σ : F) * (-(((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c)) by ring,
    exp_pi_I_mul_cancel hD hEven hmod hx_neg]

/-- Exact Galois shift formula for `bruhatThetaQSeries` using `c_σ * d_σ = 1 + q₀ * D`. -/
theorem bruhatThetaQSeries_gal_shift {σ_ℂ : ℂ ≃+* ℂ} {D c_σ d_σ q₀ : ℕ} (hD : 0 < D)
    (hEven : Even D) (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hcop : Nat.Coprime c_σ D) (hcd : c_σ * d_σ = 1 + q₀ * D)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    {e : F} (he : NumberField.IsTotallyPositive e) {n M₀ M_W : ℕ} (hn : n ≠ 0)
    (hMW : 0 < M_W) (hMW_D : M_W ∣ (D / 2)) (hM0W_D : M₀ * M_W ∣ D)
    {a b b_σ δ_b : F} {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hDt : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hbσ : b_σ = (c_σ : F) * b + δ_b)
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hδb : (n : F) * e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) *
      (2 * (n : F) * e)⁻¹ * 1 ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_bσ : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b_σ) * (M_W : F) *
        ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) *
        ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ (bruhatThetaQSeries hγ hα e he n M_W hn a b hMs) =
      FormalQSeries.constHom (Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w ((n : F) * e * a * δ_b) : ℂ))) *
        bruhatThetaQSeries (galShiftedMat_mem_GL2Plus hγ hα D c_σ d_σ q₀ hcd)
          (galShiftedMat_00_ne_zero hα D c_σ d_σ q₀ hcd) e he n M_W hn a b_σ
          (galShiftedMat_hMs hα D c_σ d_σ q₀ hcd hMs) := by
  have hmod : (c_σ * d_σ) % D = 1 % D := by rw [hcd, Nat.add_mul_mod_self_right]
  have hD_quad_d (r₀ : dualOneZ F) : ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) *
        ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) *
        ((d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0))) =
        (d_σ : 𝓞 F) • (((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) *
          ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0))) by
      rw [Algebra.smul_def]; simp; ring]
    exact Submodule.smul_mem _ _ (hD_quad r₀)
  dsimp only [bruhatThetaQSeries]
  rw [mapFormalQSeries_borelQSeriesHom hD hζσ _ _ hMs hDt,
    ← e21ThetaQSeries_c_mul_cancel hD hEven hmod he hn a b _ M_L hD_quad,
    e21ThetaQSeries_gal_shift hD hEven hζσ hcop he hn hMW hMW_D hM0W_D M_L hbσ hb_M0 hδb ha_MW
      hc1 hc_cross_bσ hD_quad_d,
    map_mul, borelQSeriesHom_constHom]
  congr 1; ext ν'
  have hdet_eq : ((galShiftedMat γ hα D c_σ d_σ q₀ hcd).det : F) = (γ.det : F) :=
    congrArg Units.val (galShiftedMat_det γ hα D c_σ d_σ q₀ hcd)
  have h00_eq : (galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 := rfl
  have h01_eq : (galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) 0 1 =
      (c_σ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 := rfl
  have h10_eq : (galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) 1 0 =
      (d_σ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 := rfl
  simp only [borelQSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hdet_eq, h00_eq,
    h01_eq, h10_eq]
  rw [show (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * ((c_σ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 0 1) / (γ.det : F) =
      (c_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F)) by ring,
    show (d_σ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (d_σ : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0) by ring]

omit [NumberField.IsTotallyReal F] in
/-- Given `γ ∈ GL₂⁺(F)` and `m₀ > 0`, produces `m` divisible by `m₀` such that
`γ₁ := E12 (-(m : F)) * γ ∈ GL₂⁺(F)` has `(γ₁) 0 0 ≠ 0` and `γ = E12 m * γ₁`. -/
lemma exists_e12_shift_00_ne_zero {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {m₀ : ℕ} (hm₀ : 0 < m₀) :
    ∃ m : ℕ, m₀ ∣ m ∧
      let γ₁ : GL (Fin 2) F := E12 (-(m : F)) * γ
      γ₁ ∈ GL2Plus F ∧ (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧ γ = E12 (m : F) * γ₁ := by
  have hE0 : E12 (0 : F) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe]
  by_cases hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0
  · refine ⟨0, dvd_zero m₀, ?_⟩
    simp only [Nat.cast_zero, neg_zero, hE0, one_mul]; exact ⟨hγ, hα, trivial⟩
  · push Not at hα
    have hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := by
      intro hc0; apply γ.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hα, hc0]; ring
    refine ⟨m₀, dvd_rfl, mul_mem (E12_mem_GL2Plus _) hγ, ?_, ?_⟩
    · change ((E12 (-(m₀ : F)) : Matrix (Fin 2) (Fin 2) F) * (γ : Matrix (Fin 2) (Fin 2) F)) 0 0 ≠ 0
      rw [E12_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hα, zero_add]
      exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm₀.ne')) hc
    · rw [← mul_assoc, show E12 (m₀ : F) * E12 (-(m₀ : F)) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, E12_coe], one_mul]

end BruhatDecompAndGal

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
