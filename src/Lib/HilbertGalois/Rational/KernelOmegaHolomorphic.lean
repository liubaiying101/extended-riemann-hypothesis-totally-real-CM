module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelOmegaMHolomorphic
import Lib.HilbertGalois.Rational.TsumHolomorphic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Holomorphy of `Ω(z; τ)` in `z ∈ ℍ²` and of `Ω(z; τ)`, `Ω^c(z; τ)` in `τ ∈ ℍ`

* `isHolomorphic_kernelOmega_z`: `IsHolomorphic (fun z ↦ kernelOmega d k 𝔫 ψ z τ)` for every `τ ∈ ℍ`.
* `differentiableOn_kernelOmega_tau`: `DifferentiableOn ℂ (fun τ ↦ kernelOmegaOnC ... z τ) {Im τ > 0}`.
* `differentiableOn_kernelOmegaConj_tau`: `DifferentiableOn ℂ (fun τ ↦ kernelOmegaConjOnC ... z τ) {Im τ > 0}`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma mem_halfSpaceSet_exists_ball_kernelBox (d : ℕ)
    [NumberField.IsTotallyReal (realQuadField d)]
    {z₀ : InfinitePlace (realQuadField d) → ℂ} (hz₀ : z₀ ∈ halfSpaceSet (realQuadField d)) :
    ∃ R δ r : ℝ, 0 < δ ∧ 0 < r ∧
      Metric.ball z₀ r ⊆ kernelBox d R δ ∧ kernelBox d R δ ⊆ halfSpaceSet (realQuadField d) := by
  obtain ⟨w_min, -, hw_min⟩ := Finset.exists_min_image Finset.univ
    (fun w : InfinitePlace (realQuadField d) ↦ (z₀ w).im) ⟨realQuadPosPlace d, Finset.mem_univ _⟩
  have hpos : 0 < (z₀ w_min).im := hz₀ w_min
  refine ⟨‖z₀‖ + (z₀ w_min).im / 2, (z₀ w_min).im / 2, (z₀ w_min).im / 2,
    half_pos hpos, half_pos hpos, ?_, ?_⟩
  · intro z hz w
    have hnorm : ‖z w - z₀ w‖ < (z₀ w_min).im / 2 :=
      (norm_le_pi_norm (z - z₀) w).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have him : |(z w - z₀ w).im| < (z₀ w_min).im / 2 :=
      (Complex.abs_im_le_norm _).trans_lt hnorm
    have hzw : ‖z w‖ ≤ ‖z₀‖ + (z₀ w_min).im / 2 := by
      have h1 : ‖z w‖ ≤ ‖z w - z₀ w‖ + ‖z₀ w‖ := by
        simpa [sub_add_cancel] using norm_add_le (z w - z₀ w) (z₀ w)
      linarith [norm_le_pi_norm z₀ w]
    refine ⟨(Complex.abs_re_le_norm _).trans hzw, ?_,
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hzw)⟩
    have him_sub : (z w).im - (z₀ w).im = (z w - z₀ w).im := by simp
    have hmin : (z₀ w_min).im ≤ (z₀ w).im := hw_min w (Finset.mem_univ w)
    linarith [(abs_lt.mp him).1]
  · intro z hz w
    linarith [(hz w).2.1]

private lemma mem_halfSpaceSet_exists_kernelBox (d : ℕ)
    [NumberField.IsTotallyReal (realQuadField d)]
    {z : InfinitePlace (realQuadField d) → ℂ} (hz : z ∈ halfSpaceSet (realQuadField d)) :
    ∃ R δ : ℝ, 0 < δ ∧ z ∈ kernelBox d R δ := by
  obtain ⟨R, δ, r, hδ, hr, hball, _⟩ := mem_halfSpaceSet_exists_ball_kernelBox d hz
  exact ⟨R, δ, hδ, hball (Metric.mem_ball_self hr)⟩

private lemma summable_succ_pow_mul_exp (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ p *
      Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ε)) := by
  let q : ℝ := Real.exp (-2 * Real.pi * ε)
  have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq_nonneg] using hq_lt
  have hsum := (summable_pow_mul_geometric_of_norm_lt_one p hq_norm).comp_injective
    Nat.succ_injective
  refine hsum.congr fun m ↦ ?_
  dsimp [Function.comp_def, q]
  rw [show -2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * ε) by ring,
    Real.exp_natCast_mul]

private lemma rpow_quarter_mul_pow_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ (k - 1) * x ^ (1 / 4 : ℝ) ≤ x ^ k := by
  have hq : x ^ (1 / 4 : ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hmul := mul_le_mul_of_nonneg_left hq (pow_nonneg (zero_le_one.trans hx) (k - 1))
  rwa [← pow_succ, Nat.sub_add_cancel hk] at hmul

private lemma norm_cexp_two_pi_I_mul (n : ℕ) (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * τ)‖ =
      Real.exp (-2 * Real.pi * (n : ℝ) * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  have hre : (2 * Real.pi * Complex.I * (n : ℂ) * τ).re =
      (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I * τ).re := by
    congr 1
    push_cast
    ring
  rw [hre, Complex.mul_re]
  simp [Complex.mul_re, Complex.mul_im]

private lemma differentiableOn_qseries_tau {k : ℕ} (hk : 1 ≤ k) {a : ℕ → ℂ} {C : ℝ}
    (hC : 0 < C) (ha : ∀ m : ℕ, ‖a m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :
    DifferentiableOn ℂ
      (fun τ : ℂ ↦ ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * a m *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ))
      { τ : ℂ | 0 < τ.im } := by
  let f : ℕ → ℂ → ℂ := fun m τ ↦ ((m + 1 : ℕ) : ℂ) ^ (k - 1) * a m *
    Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ)
  let f' : ℕ → ℂ → ℂ →L[ℂ] ℂ := fun m τ ↦
    ContinuousLinearMap.toSpanSingleton ℂ (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * f m τ)
  refine differentiableOn_tsum_of_local_ball_bound (f := f) (f' := f') ?_
  intro τ₀ hτ₀
  have hε : 0 < τ₀.im / 2 := half_pos hτ₀
  refine ⟨τ₀.im / 2, hε,
    fun m ↦ C * (((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))),
    fun m ↦ (2 * Real.pi * C) *
      (((m + 1 : ℕ) : ℝ) ^ (k + 1) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))),
    (summable_succ_pow_mul_exp k hε).mul_left C,
    (summable_succ_pow_mul_exp (k + 1) hε).mul_left (2 * Real.pi * C), ?_, ?_, ?_⟩
  · intro m τ _
    have hmul : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * w)
        (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ))
    have hexp : HasDerivAt
        (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * w))
        (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * τ) *
          (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ))) τ :=
      (Complex.hasDerivAt_exp _).comp τ hmul
    have hf_deriv : HasDerivAt (f m) (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * f m τ) τ := by
      convert hexp.const_mul (((m + 1 : ℕ) : ℂ) ^ (k - 1) * a m) using 1
      ring
    exact hf_deriv.hasFDerivAt
  · intro m τ hτ
    have him : τ₀.im / 2 ≤ τ.im := by
      have h1 : |(τ - τ₀).im| < τ₀.im / 2 :=
        (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hτ)
      have h2 : (τ - τ₀).im = τ.im - τ₀.im := by simp
      linarith [(abs_lt.mp h1).1]
    have hexp_le : Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) ≤
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith)
    have hx1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hnorm_f : ‖f m τ‖ = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖a m‖ *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) := by
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_cexp_two_pi_I_mul]
    calc ‖f m τ‖
        = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖a m‖ *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) := hnorm_f
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (C * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) := by
          gcongr
          exact ha m
      _ = C * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) := by ring
      _ ≤ C * (((m + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))) := by
          rw [mul_assoc C]
          gcongr
          exact rpow_quarter_mul_pow_le hx1 hk
  · intro m τ hτ
    have him : τ₀.im / 2 ≤ τ.im := by
      have h1 : |(τ - τ₀).im| < τ₀.im / 2 :=
        (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hτ)
      have h2 : (τ - τ₀).im = τ.im - τ₀.im := by simp
      linarith [(abs_lt.mp h1).1]
    have hexp_le : Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) ≤
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith)
    have hx1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hnorm_f : ‖f m τ‖ = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖a m‖ *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) := by
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_cexp_two_pi_I_mul]
    have hf_bd : ‖f m τ‖ ≤ C * (((m + 1 : ℕ) : ℝ) ^ k *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))) := by
      calc ‖f m τ‖
          = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ‖a m‖ *
              Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * τ.im) := hnorm_f
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (C * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
              Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) := by
            gcongr; exact ha m
        _ ≤ C * (((m + 1 : ℕ) : ℝ) ^ k *
              Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))) := by
            rw [show ((m + 1 : ℕ) : ℝ) ^ (k - 1) * (C * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
                Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) =
              C * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
                Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)) by ring, mul_assoc C]
            gcongr
            exact rpow_quarter_mul_pow_le hx1 hk
    have hcoeff : ‖2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ)‖ =
        2 * Real.pi * ((m + 1 : ℕ) : ℝ) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
    have hf'_smul : f' m τ =
        (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * f m τ) • ContinuousLinearMap.id ℂ ℂ := by
      ext
      simp [f']
    calc ‖f' m τ‖
        ≤ ‖2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * f m τ‖ *
            ‖ContinuousLinearMap.id ℂ ℂ‖ := by
          rw [hf'_smul]
          exact norm_smul_le _ _
      _ ≤ ‖2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ)‖ * ‖f m τ‖ * 1 := by
          gcongr
          · rw [norm_mul]
          · exact ContinuousLinearMap.norm_id_le
      _ = 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ‖f m τ‖ := by rw [hcoeff, mul_one]
      _ ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (C * (((m + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2)))) := by gcongr
      _ = (2 * Real.pi * C) * (((m + 1 : ℕ) : ℝ) ^ (k + 1) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ₀.im / 2))) := by
          rw [pow_succ']
          ring

/-- `z ↦ Ω(z; τ)` is holomorphic on `HilbertHalfSpace (realQuadField d)` for every `τ ∈ ℍ`. -/
theorem isHolomorphic_kernelOmega_z {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (τ : UpperHalfPlane) :
    IsHolomorphic (fun z ↦ kernelOmega d k 𝔫 ψ z τ) := by
  have hk1 : 1 ≤ k := by omega
  have hcongr_m : ∀ (m : ℕ) (z : InfinitePlace (realQuadField d) → ℂ),
      z ∈ halfSpaceSet (realQuadField d) →
      kernelOmegaM d k 𝔫 ψ m (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        kernelOmegaMOnC d k 𝔫 ψ m z := by
    intro m z hz
    simp only [kernelOmegaM, kernelOmegaMOnC, kernelTerm, kernelTermOnC, kernelPoly,
      kernelPolyMatrix, kernelPolyOnC]
    congr 1 with X
    congr 2
    have hcoe : ∀ w, (UpperHalfPlane.ofComplex (z w) : ℂ) = z w := fun w ↦ by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
    simp only [hcoe]
  have hcongr_om : ∀ z ∈ halfSpaceSet (realQuadField d),
      kernelOmega d k 𝔫 ψ (fun w ↦ UpperHalfPlane.ofComplex (z w)) τ =
        kernelOmegaOnC d k 𝔫 ψ z (τ : ℂ) := by
    intro z hz
    simp only [kernelOmega, kernelOmegaOnC]
    congr 1 with m
    rw [hcongr_m (m + 1) z hz]
  refine DifferentiableOn.congr ?_ hcongr_om
  let c : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) ^ (k - 1) *
    Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ : ℂ))
  let f : ℕ → (InfinitePlace (realQuadField d) → ℂ) → ℂ :=
    fun m z ↦ c m * kernelOmegaMOnC d k 𝔫 ψ (m + 1) z
  let f' : ℕ → (InfinitePlace (realQuadField d) → ℂ) →
      ((InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ) :=
    fun m z ↦ c m • fderiv ℂ (kernelOmegaMOnC d k 𝔫 ψ (m + 1)) z
  have hEq : (fun z ↦ kernelOmegaOnC d k 𝔫 ψ z (τ : ℂ)) = fun z ↦ ∑' m : ℕ, f m z := by
    ext z
    simp only [kernelOmegaOnC, f, c]
    congr 1 with m
    ring
  rw [hEq]
  refine differentiableOn_tsum_of_local_ball_bound (f := f) (f' := f') ?_
  intro z₀ hz₀
  obtain ⟨R, δ, r, hδ, hr, hball, hsub⟩ := mem_halfSpaceSet_exists_ball_kernelBox d hz₀
  obtain ⟨C₀, hC₀, hbd₀⟩ := (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).2 (R := R) hδ
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_fderiv_kernelOmegaMOnC_le hd8 hk3 𝔫 ψ (R := R) hδ
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  refine ⟨r, hr,
    fun m ↦ C₀ * (((m + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)),
    fun m ↦ C₁ * (((m + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)),
    (summable_succ_pow_mul_exp k hτ).mul_left C₀,
    (summable_succ_pow_mul_exp k hτ).mul_left C₁, ?_, ?_, ?_⟩
  · intro m z hz
    have hzs : z ∈ halfSpaceSet (realQuadField d) := hsub (hball hz)
    have hdiffOn : DifferentiableOn ℂ (kernelOmegaMOnC d k 𝔫 ψ (m + 1))
        (halfSpaceSet (realQuadField d)) :=
      (isHolomorphic_kernelOmegaM hd8 hk3 𝔫 ψ (Nat.succ_pos m)).congr
        (fun w hw ↦ (hcongr_m (m + 1) w hw).symm)
    have hdiffAt : DifferentiableAt ℂ (kernelOmegaMOnC d k 𝔫 ψ (m + 1)) z :=
      hdiffOn.differentiableAt (isOpen_halfSpaceSet.mem_nhds hzs)
    convert hdiffAt.hasFDerivAt.const_smul (c m) using 1
  · intro m z hz
    have hzbox : z ∈ kernelBox d R δ := hball hz
    have hx1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hc_norm : ‖c m‖ = ((m + 1 : ℕ) : ℝ) ^ (k - 1) *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) := by
      dsimp only [c]
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_cexp_two_pi_I_mul]
    calc ‖f m z‖
        = ‖c m‖ * ‖kernelOmegaMOnC d k 𝔫 ψ (m + 1) z‖ := norm_mul _ _
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) *
            (C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hc_norm]
          gcongr
          exact hbd₀ (Nat.succ_pos m) z hzbox
      _ = C₀ * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)) := by ring
      _ ≤ C₀ * (((m + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)) := by
          gcongr
          exact rpow_quarter_mul_pow_le hx1 hk1
  · intro m z hz
    have hzbox : z ∈ kernelBox d R δ := hball hz
    have hx1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hc_norm : ‖c m‖ = ((m + 1 : ℕ) : ℝ) ^ (k - 1) *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) := by
      dsimp only [c]
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_cexp_two_pi_I_mul]
    calc ‖f' m z‖
        ≤ ‖c m‖ * ‖fderiv ℂ (kernelOmegaMOnC d k 𝔫 ψ (m + 1)) z‖ := norm_smul_le _ _
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (k - 1) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im) *
            (C₁ * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hc_norm]
          gcongr
          exact hbd₁ (Nat.succ_pos m) z hzbox
      _ = C₁ * (((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)) := by ring
      _ ≤ C₁ * (((m + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (τ : ℂ).im)) := by
          gcongr
          exact rpow_quarter_mul_pow_le hx1 hk1

/-- `τ ↦ Ω(z; τ)` is holomorphic on `{τ : ℂ | 0 < τ.im}` for every `z ∈ ℍ²`. -/
theorem differentiableOn_kernelOmega_tau {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ kernelOmegaOnC d k 𝔫 ψ (fun w ↦ (z w : ℂ)) τ)
      { τ : ℂ | 0 < τ.im } := by
  have hz_mem : (fun w ↦ (z w : ℂ)) ∈ halfSpaceSet (realQuadField d) := fun w ↦ (z w).im_pos
  obtain ⟨R, δ, hδ, hzbox⟩ := mem_halfSpaceSet_exists_kernelBox d hz_mem
  obtain ⟨C, hC, hbd⟩ := (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).2 (R := R) hδ
  exact differentiableOn_qseries_tau (by omega) hC fun m ↦
    hbd (Nat.succ_pos m) (fun w ↦ (z w : ℂ)) hzbox

/-- `τ ↦ Ω^c(z; τ)` is holomorphic on `{τ : ℂ | 0 < τ.im}` for every `z ∈ ℍ²`. -/
theorem differentiableOn_kernelOmegaConj_tau {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (z : HilbertHalfSpace (realQuadField d)) :
    DifferentiableOn ℂ (fun τ : ℂ ↦ kernelOmegaConjOnC d k 𝔫 ψ z τ) { τ : ℂ | 0 < τ.im } := by
  have hz_mem : (fun w ↦ (z w : ℂ)) ∈ halfSpaceSet (realQuadField d) := fun w ↦ (z w).im_pos
  obtain ⟨R, δ, hδ, hzbox⟩ := mem_halfSpaceSet_exists_kernelBox d hz_mem
  obtain ⟨C, hC, hbd⟩ := (summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).2 (R := R) hδ
  refine differentiableOn_qseries_tau (by omega) hC fun m ↦ ?_
  rw [Complex.norm_conj]
  exact hbd (Nat.succ_pos m) (fun w ↦ (z w : ℂ)) hzbox

end Lib.HilbertGalois.Rational
