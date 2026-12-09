module

public import Lib.HilbertGalois.Quaternion.BergmanBase
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shimizu (1963) Theorem 1: Hyperbolic orbital integral vanishing for `[F : ℚ] ≥ 2, k ≥ 3`

* 1D hyperbolic Bergman kernel `hypKernel1D k r u = (((1 + r) + i(r - 1)u) / 2)^{-k}`.
* `L¹`-integrability of `hypKernel1D k r` and `log(1 + u²) * hypKernel1D k r` for `k ≥ 2`, `r > 0`,
  `r ≠ 1`, and exact vanishing `∫ u : ℝ, hypKernel1D k r u = 0` via explicit antiderivative + FTC.
* Exact reduction of the diagonal Bergman kernel `K_k(z, diag(λ₁, λ₂) • z)` to `hypKernel1D`.
* Shimizu (1963) Thm 1 vanishing of the truncated `g`-dimensional hyperbolic orbital integral
  `∫_{ℝ^F} (2 log T + ∑_τ log(1 + u_τ²)) ∏_τ hypKernel1D k (r τ) (u τ) du = 0` for `[F:ℚ] ≥ 2`
  and `k ≥ 3`, plus vanishing of mixed real-complex quadratic orbits (at least one hyperbolic place)
  and compact fundamental domain of the totally positive unit centralizer via `SiegelGeometry.lean`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
open scoped ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- 1D hyperbolic Bergman kernel integrand `(((1 + r) + i (r - 1) u) / 2)^{-k}` for dilation
ratio `r > 0`, `r ≠ 1`. -/
def hypKernel1D (k : ℕ) (r : ℝ) (u : ℝ) : ℂ :=
  ((((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (u : ℂ)) / 2) ^ (-(k : ℤ))

/-- Explicit antiderivative of `hypKernel1D k r` on `ℝ` for `k ≥ 2`, `r ≠ 1`. -/
def hypKernel1DPrimitive (k : ℕ) (r : ℝ) (u : ℝ) : ℂ :=
  (2 / (Complex.I * ((r - 1 : ℝ) : ℂ) * (1 - (k : ℂ)))) *
    ((((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (u : ℂ)) / 2) ^ (1 - (k : ℤ))

/-- A matrix `γ ∈ GL₂⁺(F)` is hyperbolic over `F` if it has two distinct eigenvalues `μ₁ ≠ μ₂ ∈ F`. -/
def IsHyperbolicGL2 (γ : GL (Fin 2) F) : Prop :=
  γ ∈ GL2Plus F ∧ ∃ μ₁ μ₂ : F, μ₁ ≠ μ₂ ∧
    (γ : Matrix (Fin 2) (Fin 2) F).charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)

/-- A matrix `γ ∈ GL₂⁺(F)` is hyperbolic at a real place `τ` if `tr_τ(γ)² > 4 det_τ(γ)`. -/
def IsHyperbolicAtPlace (γ : GL (Fin 2) F) (τ : InfinitePlace F) : Prop :=
  4 * realEmb τ (γ.det : F) < (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))) ^ 2

/-- Shimizu's truncated `g`-dimensional hyperbolic orbital integral over `u ∈ ℝ^F` at cutoff `T`. -/
def hypTruncatedOrbitalIntegral (k : ℕ) (r : InfinitePlace F → ℝ) (T : ℝ) : ℂ :=
  ∫ u : InfinitePlace F → ℝ,
    ((2 * Real.log T + ∑ τ : InfinitePlace F, Real.log (1 + (u τ) ^ 2) : ℝ) : ℂ) *
      ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ)

/-! ### 1D integrability and FTC vanishing -/

theorem hypKernel1D_denom_ne_zero {r : ℝ} (hr : 0 < r) (u : ℝ) :
    (((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (u : ℂ)) / 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
    Complex.zero_re] at hre
  linarith

theorem hasDerivAt_hypKernel1DPrimitive {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hne : r ≠ 1)
    (u : ℝ) :
    HasDerivAt (hypKernel1DPrimitive k r) (hypKernel1D k r u) u := by
  let g : ℝ → ℂ := fun x ↦ (((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (x : ℂ)) / 2
  have hg : HasDerivAt g (Complex.I * ((r - 1 : ℝ) : ℂ) / 2) u := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
      (Complex.I * ((r - 1 : ℝ) : ℂ))).const_add ((1 + r : ℝ) : ℂ)
    simpa [g, Complex.ofRealCLM_apply] using h1.div_const 2
  have hz := ((hasDerivAt_zpow (1 - (k : ℤ)) (g u)
    (Or.inl (hypKernel1D_denom_ne_zero hr u))).scomp u hg).const_mul
    (2 / (Complex.I * ((r - 1 : ℝ) : ℂ) * (1 - (k : ℂ))))
  have hne_c : ((r - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hk_ne : (1 - (k : ℂ)) ≠ 0 := by
    intro h
    have h' : (k : ℝ) = 1 := by
      have : (1 : ℝ) - k = 0 := by exact_mod_cast h
      linarith
    have hk1 : k = 1 := by exact_mod_cast h'
    omega
  change HasDerivAt (fun y ↦ 2 / (Complex.I * ((r - 1 : ℝ) : ℂ) * (1 - (k : ℂ))) * ((· ^ (1 - (k : ℤ))) ∘ g) y)
    (hypKernel1D k r u) u
  convert hz using 1
  simp only [hypKernel1D, g, Int.cast_sub, Int.cast_one, Int.cast_natCast, smul_eq_mul]
  rw [show (1 - (k : ℤ) - 1 : ℤ) = -(k : ℤ) by ring]
  field_simp [Complex.I_ne_zero, hne_c, hk_ne]

private lemma hypKernel1D_norm_le {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖hypKernel1D k r u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
  let m : ℝ := min (((1 + r) ^ 2) / 4) (((r - 1) ^ 2) / 4)
  have hm_pos : 0 < m :=
    lt_min (by positivity) (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num))
  refine ⟨(m ^ ((k : ℝ) / 2))⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos hm_pos _), fun u ↦ ?_⟩
  let z : ℂ := (((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (u : ℂ)) / 2
  have hz_sq : ‖z‖ ^ 2 = ((1 + r) ^ 2 + (r - 1) ^ 2 * u ^ 2) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : z.re = (1 + r) / 2 := by simp [z, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re]
    have him : z.im = (r - 1) * u / 2 := by simp [z, Complex.div_ofNat_im, Complex.add_im, Complex.mul_im]
    rw [hre, him]; ring
  have hm_le : m * (1 + u ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [hz_sq]; nlinarith [min_le_left ((1 + r) ^ 2 / 4) ((r - 1) ^ 2 / 4),
      min_le_right ((1 + r) ^ 2 / 4) ((r - 1) ^ 2 / 4), sq_nonneg u]
  have h1u : (1 : ℝ) ≤ 1 + u ^ 2 := le_add_of_nonneg_right (sq_nonneg u)
  have hk_half : (1 : ℝ) ≤ (k : ℝ) / 2 := by linarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk]
  have hpow_le : m ^ ((k : ℝ) / 2) * (1 + u ^ 2) ≤ ‖z‖ ^ k := by
    calc m ^ ((k : ℝ) / 2) * (1 + u ^ 2)
        = m ^ ((k : ℝ) / 2) * (1 + u ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ m ^ ((k : ℝ) / 2) * (1 + u ^ 2) ^ ((k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1u hk_half) (by positivity)
      _ = (m * (1 + u ^ 2)) ^ ((k : ℝ) / 2) := (Real.mul_rpow hm_pos.le (by positivity)).symm
      _ ≤ (‖z‖ ^ 2) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hm_le (by positivity)
      _ = ‖z‖ ^ (k : ℝ) := by rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
      _ = ‖z‖ ^ k := Real.rpow_natCast ‖z‖ k
  have hnorm : ‖hypKernel1D k r u‖ = (‖z‖ ^ k)⁻¹ := by
    simp only [hypKernel1D, z, zpow_neg, zpow_natCast, norm_inv, norm_pow]
  rw [hnorm]
  calc (‖z‖ ^ k)⁻¹
      ≤ (m ^ ((k : ℝ) / 2) * (1 + u ^ 2))⁻¹ :=
        inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hm_pos _) (by positivity)) hpow_le
    _ = (m ^ ((k : ℝ) / 2))⁻¹ * (1 + u ^ 2)⁻¹ := by rw [mul_inv, mul_comm]

theorem integrable_hypKernel1D {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    Integrable (hypKernel1D k r) volume := by
  obtain ⟨C, _, hC⟩ := hypKernel1D_norm_le hk hr hne
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact Measurable.aestronglyMeasurable (by unfold hypKernel1D; fun_prop)
  · simpa [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + u ^ 2))] using hC u

theorem integrable_log_mul_hypKernel1D {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    Integrable (fun u : ℝ ↦ (Real.log (1 + u ^ 2) : ℂ) * hypKernel1D k r u) volume := by
  obtain ⟨C, _, hC⟩ := hypKernel1D_norm_le hk hr hne
  have hdom : Integrable (fun u : ℝ ↦ (4 * C) * (1 + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (by simp; norm_num)).const_mul (4 * C)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact Measurable.aestronglyMeasurable (by unfold hypKernel1D; fun_prop)
  · have h1u : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have hlog_le : Real.log (1 + u ^ 2) ≤ 4 * (1 + u ^ 2) ^ ((1 : ℝ) / 4) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1u ((1 : ℝ) / 4))
      rw [Real.log_rpow h1u] at hsub; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg u]))]
    calc Real.log (1 + u ^ 2) * ‖hypKernel1D k r u‖
        ≤ (4 * (1 + u ^ 2) ^ ((1 : ℝ) / 4)) * (C * (1 + u ^ 2)⁻¹) :=
          mul_le_mul hlog_le (hC u) (norm_nonneg _) (by positivity)
      _ = (4 * C) * ((1 + u ^ 2) ^ ((1 : ℝ) / 4) * (1 + u ^ 2) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = (4 * C) * (1 + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
          rw [← Real.rpow_add h1u, Real.norm_eq_abs, sq_abs]; norm_num

/-- **1D hyperbolic Bergman integral vanishes identically** for all `k ≥ 2`, `r > 0`, `r ≠ 1`. -/
theorem integral_hypKernel1D_eq_zero {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    ∫ u : ℝ, hypKernel1D k r u = 0 := by
  have htend : ∀ (l : Filter ℝ), Filter.Tendsto (fun u : ℝ ↦ |u|) l Filter.atTop →
      Filter.Tendsto (hypKernel1DPrimitive k r) l (nhds 0) := fun l hl ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : (0 : ℝ) < |r - 1| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    have hnorm_z : Filter.Tendsto (fun u : ℝ ↦
        ‖(((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (u : ℂ)) / 2‖) l Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun u ↦ ?_) (hl.const_mul_atTop hc)
      calc (|r - 1| / 2) * |u|
          = |((((1 + r : ℝ) : ℂ) + Complex.I * ((r - 1 : ℝ) : ℂ) * (u : ℂ)) / 2).im| := by
            simp [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, abs_div, abs_mul]; ring
        _ ≤ _ := Complex.abs_im_le_norm _
    have hpow := ((Filter.tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp hnorm_z).inv_tendsto_atTop
    simpa [hypKernel1DPrimitive, norm_mul, show (1 - (k : ℤ) : ℤ) = -((k - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast] using hpow.const_mul ‖2 / (Complex.I * ((r - 1 : ℝ) : ℂ) * (1 - (k : ℂ)))‖
  have hbot := htend Filter.atBot (Filter.tendsto_atTop_mono neg_le_abs Filter.tendsto_neg_atBot_atTop)
  have htop := htend Filter.atTop (Filter.tendsto_atTop_mono le_abs_self Filter.tendsto_id)
  simpa using integral_of_hasDerivAt_of_tendsto (hasDerivAt_hypKernel1DPrimitive hk hr hne)
    (integrable_hypKernel1D hk hr hne) hbot htop

/-! ### Bergman kernel reduction on diagonal hyperbolic elements -/

theorem bergmanFactor1D_diag_eq {k : ℕ} {a b : ℝ} (hab : 0 < a * b) (z : UpperHalfPlane) :
    bergmanFactor1D k z (TauCeti.diagGL ![Units.mk0 a (by intro h; simp [h] at hab),
        Units.mk0 b (by intro h; simp [h] at hab)] • z) *
      conj ((((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ) =
      (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k) *
        (((a / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * hypKernel1D k (a / b) (z.re / z.im) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hab
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hab
  let g : GL (Fin 2) ℝ := TauCeti.diagGL ![Units.mk0 a ha0, Units.mk0 b hb0]
  have hdet : 0 < (g.det : ℝ) := by simpa [g, TauCeti.det_diagGL, Fin.prod_univ_two] using hab
  have hsmul : ((g • z : UpperHalfPlane) : ℂ) = ((a / b : ℝ) : ℂ) * (z : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [g, UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.diagGL_coe, Fin.isValue,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, Units.val_mk0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hb0]; ring
  have him0 : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hdiff : ((z : ℂ) - conj ((g • z : UpperHalfPlane) : ℂ)) / (2 * Complex.I) =
      (z.im : ℂ) * ((((1 + a / b : ℝ) : ℂ) +
        Complex.I * ((a / b - 1 : ℝ) : ℂ) * ((z.re / z.im : ℝ) : ℂ)) / 2) := by
    have hz_eq : (z : ℂ) = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      rw [← Complex.re_add_im (z : ℂ), mul_comm]; rfl
    have hconj_eq : conj (z : ℂ) = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
      rw [hz_eq, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hsmul, map_mul, Complex.conj_ofReal, hconj_eq, hz_eq]
    push_cast; field_simp [Complex.I_ne_zero, him0]; ring_nf; rw [Complex.I_sq]; ring
  have hkern : bergmanFactor1D k z (g • z) * ((z.im : ℝ) ^ k : ℂ) =
      hypKernel1D k (a / b) (z.re / z.im) := by
    rw [bergmanFactor1D, hdiff, mul_zpow, hypKernel1D, mul_assoc,
      show ((z.im : ℝ) ^ k : ℂ) = (z.im : ℂ) ^ (k : ℤ) by simp,
      ← mul_assoc, mul_comm ((z.im : ℂ) ^ (-(k : ℤ))), mul_assoc,
      ← zpow_add₀ him0, neg_add_cancel, zpow_zero, mul_one]
  have hconj_real : conj ((((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) ^ (-(k : ℤ))) =
      (((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) ^ (-(k : ℤ)) := by
    rw [map_mul, Complex.conj_ofReal, map_zpow₀, Complex.conj_ofReal]
  have hpos_scale : ∀ {x y : ℝ}, 0 < x → 0 < y →
      (x * y) ^ ((k : ℝ) / 2) * y ^ (-(k : ℤ)) = (x / y) ^ ((k : ℝ) / 2) := fun {x y} hx hy ↦ by
    have h1 : y ^ (-(k : ℤ)) = (y ^ ((k : ℝ) / 2) * y ^ ((k : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hy, show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring,
        Real.rpow_natCast, zpow_neg, zpow_natCast]
    rw [Real.mul_rpow hx.le hy.le, h1, mul_inv, Real.div_rpow hx.le hy.le]
    field_simp [(Real.rpow_pos_of_pos hy ((k : ℝ) / 2)).ne']
  have hscale : (((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) ^ (-(k : ℤ)) =
      (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k) * (((a / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    by_cases hb : 0 < b
    · rw [ite_eq_left hb, one_mul]; exact_mod_cast hpos_scale (pos_of_mul_pos_left hab hb.le) hb
    · have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hb0
      have ha_neg : a < 0 := by nlinarith
      rw [ite_eq_right hb, show (b : ℂ) = (-1 : ℂ) * ((-b : ℝ) : ℂ) by push_cast; ring, mul_zpow,
        show (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k by
          rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]]
      have hpos := hpos_scale (neg_pos.mpr ha_neg) (neg_pos.mpr hb_neg)
      rw [neg_mul_neg, neg_div_neg_eq] at hpos
      have hposC : ((((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((-b : ℝ) : ℂ) ^ (-(k : ℤ))) =
          (((a / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by exact_mod_cast hpos
      rw [← hposC]; ring
  calc bergmanFactor1D k z (g • z) *
        conj ((((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ)
      = ((((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) ^ (-(k : ℤ))) *
          (bergmanFactor1D k z (g • z) * ((z.im : ℝ) ^ k : ℂ)) := by rw [hconj_real]; ring
    _ = _ := by rw [hscale, hkern, mul_assoc]

/-! ### Shimizu (1963) Theorem 1: `g ≥ 2` hyperbolic vanishing & unit-centralizer compactness -/

private noncomputable def hypTerm [DecidableEq (InfinitePlace F)] (k : ℕ)
    (r : InfinitePlace F → ℝ) (σ τ : InfinitePlace F) : ℝ → ℂ :=
  fun u ↦ if τ = σ then (Real.log (1 + u ^ 2) : ℂ) * hypKernel1D k (r τ) u else hypKernel1D k (r τ) u

omit [NumberField.IsTotallyReal F] in
private lemma integrable_hypTerm [DecidableEq (InfinitePlace F)] {k : ℕ} (hk : 2 ≤ k)
    (r : InfinitePlace F → ℝ) (hr_pos : ∀ τ, 0 < r τ) (hr_ne : ∀ τ, r τ ≠ 1)
    (σ : InfinitePlace F) :
    Integrable (fun u : InfinitePlace F → ℝ ↦ ∏ τ : InfinitePlace F, hypTerm k r σ τ (u τ)) volume := by
  refine Integrable.fintype_prod fun τ ↦ ?_
  by_cases h : τ = σ
  · subst h; unfold hypTerm; simp only [↓reduceIte]; exact integrable_log_mul_hypKernel1D hk (hr_pos τ) (hr_ne τ)
  · unfold hypTerm; simp only [h, ↓reduceIte]; exact integrable_hypKernel1D hk (hr_pos τ) (hr_ne τ)

omit [NumberField.IsTotallyReal F] in
private lemma hypTruncatedIntegrand_eq [DecidableEq (InfinitePlace F)] (k : ℕ)
    (r : InfinitePlace F → ℝ) (T : ℝ) (u : InfinitePlace F → ℝ) :
    ((2 * Real.log T + ∑ τ : InfinitePlace F, Real.log (1 + (u τ) ^ 2) : ℝ) : ℂ) *
        ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ) =
      ((2 * Real.log T : ℝ) : ℂ) * (∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ)) +
        ∑ σ : InfinitePlace F, ∏ τ : InfinitePlace F, hypTerm k r σ τ (u τ) := by
  have hterm : ∀ σ : InfinitePlace F,
      ∏ τ : InfinitePlace F, hypTerm k r σ τ (u τ) =
        (Real.log (1 + (u σ) ^ 2) : ℂ) * ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ) := fun σ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ),
      ← Finset.mul_prod_erase Finset.univ (fun τ ↦ hypKernel1D k (r τ) (u τ)) (Finset.mem_univ σ)]
    have hσ : hypTerm k r σ σ (u σ) = (Real.log (1 + (u σ) ^ 2) : ℂ) * hypKernel1D k (r σ) (u σ) := by
      simp [hypTerm]
    have hrest : ∏ τ ∈ Finset.univ.erase σ, hypTerm k r σ τ (u τ) =
        ∏ τ ∈ Finset.univ.erase σ, hypKernel1D k (r τ) (u τ) :=
      Finset.prod_congr rfl fun τ hτ ↦ by simp [hypTerm, Finset.ne_of_mem_erase hτ]
    rw [hσ, hrest, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul, Complex.ofReal_add, Complex.ofReal_sum, add_mul]

theorem integrable_hypTruncatedIntegrand {k : ℕ} (hk : 2 ≤ k) (r : InfinitePlace F → ℝ)
    (hr_pos : ∀ τ, 0 < r τ) (hr_ne : ∀ τ, r τ ≠ 1) (T : ℝ) :
    Integrable (fun u : InfinitePlace F → ℝ ↦
      ((2 * Real.log T + ∑ τ : InfinitePlace F, Real.log (1 + (u τ) ^ 2) : ℝ) : ℂ) *
        ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ)) volume := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  simp_rw [hypTruncatedIntegrand_eq]
  exact ((Integrable.fintype_prod fun τ ↦ integrable_hypKernel1D hk (hr_pos τ) (hr_ne τ)).const_mul _).add
    (integrable_finsetSum Finset.univ fun σ _ ↦ integrable_hypTerm hk r hr_pos hr_ne σ)

/-- **Shimizu (1963) Theorem 1 (hyperbolic vanishing)**: for `[F : ℚ] ≥ 2` and `k ≥ 3` (in fact
`k ≥ 2`), the truncated hyperbolic orbital integral vanishes identically for every cutoff `T`. -/
theorem hypTruncatedOrbitalIntegral_eq_zero (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k)
    (r : InfinitePlace F → ℝ) (hr_pos : ∀ τ, 0 < r τ) (hr_ne : ∀ τ, r τ ≠ 1) (T : ℝ) :
    hypTruncatedOrbitalIntegral k r T = 0 := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hcard : 2 ≤ Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← NumberField.IsTotallyReal.finrank]
    exact hg
  have hfirst : ∫ u : InfinitePlace F → ℝ, ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ) = 0 := by
    rw [integral_fintype_prod_volume_eq_prod]
    obtain ⟨τ₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (InfinitePlace F))
    exact Finset.prod_eq_zero (Finset.mem_univ τ₀) (integral_hypKernel1D_eq_zero hk2 (hr_pos τ₀) (hr_ne τ₀))
  have hrest : ∀ σ : InfinitePlace F,
      ∫ u : InfinitePlace F → ℝ, ∏ τ : InfinitePlace F, hypTerm k r σ τ (u τ) = 0 := fun σ ↦ by
    rw [integral_fintype_prod_volume_eq_prod]
    obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ]; omega)
    refine Finset.prod_eq_zero (Finset.mem_univ τ₀) ?_
    simp only [hypTerm, ite_eq_right (Finset.ne_of_mem_erase hτ₀)]
    exact integral_hypKernel1D_eq_zero hk2 (hr_pos τ₀) (hr_ne τ₀)
  have hint1 : Integrable (fun u : InfinitePlace F → ℝ ↦
      ((2 * Real.log T : ℝ) : ℂ) * ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ)) volume :=
    (Integrable.fintype_prod fun τ ↦ integrable_hypKernel1D hk2 (hr_pos τ) (hr_ne τ)).const_mul _
  have hint2 : Integrable (fun u : InfinitePlace F → ℝ ↦
      ∑ σ : InfinitePlace F, ∏ τ : InfinitePlace F, hypTerm k r σ τ (u τ)) volume :=
    integrable_finsetSum Finset.univ fun σ _ ↦ integrable_hypTerm hk2 r hr_pos hr_ne σ
  unfold hypTruncatedOrbitalIntegral
  simp_rw [hypTruncatedIntegrand_eq]
  rw [integral_add hint1 hint2, integral_const_mul, hfirst, mul_zero, zero_add,
    integral_finsetSum Finset.univ fun σ _ ↦ integrable_hypTerm hk2 r hr_pos hr_ne σ]
  exact Finset.sum_eq_zero fun σ _ ↦ hrest σ

/-- **Mixed real-complex quadratic orbit vanishing**: if `γ` is hyperbolic at even a single real
place `τ₀`, the product archimedean integral over `u_τ ∈ ℝ` vanishes identically. -/
theorem prod_integral_hypKernel1D_eq_zero_of_exists_hyperbolic {k : ℕ} (hk : 3 ≤ k)
    {r : InfinitePlace F → ℝ} (hr_pos : ∀ τ, 0 < r τ)
    (hex : ∃ τ₀ : InfinitePlace F, r τ₀ ≠ 1)
    (f_other : InfinitePlace F → ℂ) :
    (∏ τ : InfinitePlace F, if r τ ≠ 1 then ∫ u : ℝ, hypKernel1D k (r τ) u else f_other τ) = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨τ₀, hτ₀⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ τ₀) ?_
  rw [ite_eq_left hτ₀]
  exact integral_hypKernel1D_eq_zero (by omega) (hr_pos τ₀) hτ₀

/-- **Bounded fundamental domain for totally positive unit balancing** (from `SiegelGeometry.lean`):
for any positive vector `y : InfinitePlace F → ℝ` of product `1`, some totally positive unit
`ε ∈ (𝓞_F)ˣ_+` translates `y` into a fixed compact box `[c, c⁻¹]^g`. -/
theorem exists_totallyPositiveUnit_compact_fundDomain :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ y : InfinitePlace F → ℝ, (∀ τ, 0 < y τ) → (∏ τ, y τ = 1) →
        ∃ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
          ∀ τ : InfinitePlace F, c ≤ realEmb τ ((ε : 𝓞 F) : F) * y τ ∧
            realEmb τ ((ε : 𝓞 F) : F) * y τ ≤ c ^ (-(Fintype.card (InfinitePlace F) - 1 : ℤ)) := by
  classical
  obtain ⟨c₀, hc₀_pos, hbal⟩ := Lib.HilbertModularForms.exists_totallyPositiveUnit_balance F
  refine ⟨min c₀ 1, lt_min hc₀_pos zero_lt_one, min_le_right _ _, fun y hy hprod ↦ ?_⟩
  obtain ⟨ε, hε, hle⟩ := hbal y hy
  refine ⟨ε, hε, fun τ ↦ ?_⟩
  have hlow : ∀ σ : InfinitePlace F, min c₀ 1 ≤ realEmb σ ((ε : 𝓞 F) : F) * y σ := fun σ ↦ by
    have hσ := hle σ; rw [hprod, Real.one_rpow, mul_one] at hσ; exact (min_le_left c₀ 1).trans hσ
  have hε_pos : ∀ σ : InfinitePlace F, 0 < realEmb σ ((ε : 𝓞 F) : F) := fun σ ↦
    NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hε) σ
      (NumberField.IsTotallyReal.isReal σ)
  have hprod_ε : ∏ σ : InfinitePlace F, realEmb σ ((ε : 𝓞 F) : F) = 1 := by
    rw [Lib.HilbertModularForms.prod_realEmb_eq_norm]
    have h_int : IsUnit (Algebra.norm ℤ (ε : 𝓞 F)) := ε.isUnit.map (Algebra.norm ℤ)
    have hnorm_abs : |(Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ)| = 1 := by
      have hq : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℚ) = (Algebra.norm ℤ (ε : 𝓞 F) : ℚ) := by
        simpa using (Algebra.coe_norm_int (ε : 𝓞 F)).symm
      rw [hq]; rcases Int.isUnit_iff.mp h_int with h1 | h1 <;> simp [h1]
    rwa [abs_of_pos (by rw [← Lib.HilbertModularForms.prod_realEmb_eq_norm]; exact Finset.prod_pos fun σ _ ↦ hε_pos σ)] at hnorm_abs
  have hprod_one : ∏ σ : InfinitePlace F, realEmb σ ((ε : 𝓞 F) : F) * y σ = 1 := by
    rw [Finset.prod_mul_distrib, hprod_ε, hprod, mul_one]
  refine ⟨hlow τ, ?_⟩
  have hc_pos : 0 < min c₀ 1 := lt_min hc₀_pos zero_lt_one
  have herase : (min c₀ 1) ^ (Fintype.card (InfinitePlace F) - 1) ≤
      ∏ σ ∈ Finset.univ.erase τ, realEmb σ ((ε : 𝓞 F) : F) * y σ := by
    calc (min c₀ 1) ^ (Fintype.card (InfinitePlace F) - 1)
        = ∏ _σ ∈ Finset.univ.erase τ, min c₀ 1 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
      _ ≤ ∏ σ ∈ Finset.univ.erase τ, realEmb σ ((ε : 𝓞 F) : F) * y σ := by gcongr with σ _; exact hlow σ
  have hmul_erase : (realEmb τ ((ε : 𝓞 F) : F) * y τ) *
      (∏ σ ∈ Finset.univ.erase τ, realEmb σ ((ε : 𝓞 F) : F) * y σ) = 1 := by
    rwa [← Finset.mul_prod_erase Finset.univ (fun σ ↦ realEmb σ ((ε : 𝓞 F) : F) * y σ) (Finset.mem_univ τ)] at hprod_one
  have hcard1 : 1 ≤ Fintype.card (InfinitePlace F) := Fintype.card_pos
  calc realEmb τ ((ε : 𝓞 F) : F) * y τ
      = (∏ σ ∈ Finset.univ.erase τ, realEmb σ ((ε : 𝓞 F) : F) * y σ)⁻¹ := eq_inv_of_mul_eq_one_left hmul_erase
    _ ≤ ((min c₀ 1) ^ (Fintype.card (InfinitePlace F) - 1))⁻¹ := inv_anti₀ (pow_pos hc_pos _) herase
    _ = (min c₀ 1) ^ (-(Fintype.card (InfinitePlace F) - 1 : ℤ)) := by
        rw [zpow_neg]; congr 1; rw [← zpow_natCast, Int.ofNat_sub hcard1, Nat.cast_one]

end Lib.HilbertGalois
