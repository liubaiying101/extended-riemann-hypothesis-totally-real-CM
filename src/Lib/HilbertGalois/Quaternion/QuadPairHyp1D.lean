module

public import Lib.HilbertGalois.Quaternion.QuadPairCollapse1D
import Lib.HilbertGalois.Quaternion.QuadPairJointL1
import Lib.Speed

/-!
# 1D hyperbolic twisted pair-kernel analysis (`k ≥ 3`)

* `bergmanPairDiag1D_conj_smul`: `GL₂⁺(ℝ) × GL₂⁺(ℝ)` conjugation invariance of `bergmanPairDiag1D`.
* `hypPairKernel1D` & `bergmanPairDiag1D_diag_eq_hypPairKernel1D`: diagonal reduction in `(u₁, u₂, d)`.
* `integrable_hypPairKernel1D`, `integrable_log1_mul_hypPairKernel1D`,
  `integrable_log2_mul_hypPairKernel1D`, `integral_hypPairKernel1D_eq_zero`: `k ≥ 3` `L¹` and vanishing.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped ComplexConjugate Matrix

namespace Lib.HilbertGalois

private def denom1D_hyp1d (k : ℕ) (g : GL (Fin 2) ℝ) (z : UpperHalfPlane) : ℂ :=
  (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g z) ^ (-(k : ℤ))
private lemma denom1D_mul_hyp1d (k : ℕ) {g₁ g₂ : GL (Fin 2) ℝ} (hg₁ : 0 < (g₁.det : ℝ))
    (hg₂ : 0 < (g₂.det : ℝ)) (z : UpperHalfPlane) :
    denom1D_hyp1d k (g₁ * g₂) z = denom1D_hyp1d k g₁ (g₂ • z) * denom1D_hyp1d k g₂ z := by
  have hσ : UpperHalfPlane.σ g₂ = .refl ℝ ℂ := by rw [UpperHalfPlane.σ, ite_eq_left hg₂]
  simp only [denom1D_hyp1d, map_mul, Units.val_mul, Real.mul_rpow hg₁.le hg₂.le,
    Complex.ofReal_mul, UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply, mul_zpow]; ring
private lemma im_pow_smul_hyp1d (k : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ)) (z : UpperHalfPlane) :
    (((g • z).im : ℝ) ^ k : ℂ) = denom1D_hyp1d k g z * conj (denom1D_hyp1d k g z) * ((z.im : ℝ) ^ k : ℂ) := by
  have hden_ne : (Complex.normSq (UpperHalfPlane.denom g z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g z)).ne'
  have hdet_pow : (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * conj (((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (g.det : ℂ) ^ k := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hg, add_halves, Real.rpow_natCast, Complex.ofReal_pow]
  have hnsq_pow : (UpperHalfPlane.denom g z) ^ (-(k : ℤ)) * conj ((UpperHalfPlane.denom g z) ^ (-(k : ℤ))) =
      ((Complex.normSq (UpperHalfPlane.denom g z) : ℂ) ^ k)⁻¹ := by
    rw [map_zpow₀, ← mul_zpow, Complex.mul_conj, zpow_neg, zpow_natCast]
  rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]; push_cast; rw [div_pow, mul_pow, denom1D_hyp1d]
  calc ((g.det : ℂ) ^ k * (z.im : ℂ) ^ k) / (Complex.normSq (UpperHalfPlane.denom g z) : ℂ) ^ k
      = (((g.det : ℂ) ^ k) * ((Complex.normSq (UpperHalfPlane.denom g z) : ℂ) ^ k)⁻¹) * ((z.im : ℂ) ^ k) := by field_simp [hden_ne]
    _ = _ := by rw [← hdet_pow, ← hnsq_pow, map_mul]; ring

/-- Conjugation invariance of `bergmanPairDiag1D` under `(h₁, h₂) ∈ GL₂⁺(ℝ) × GL₂⁺(ℝ)`. -/
theorem bergmanPairDiag1D_conj_smul {k : ℕ} {g₁ g₂ h₁ h₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ))
    (hh₁ : 0 < (h₁.det : ℝ)) (hh₂ : 0 < (h₂.det : ℝ)) (ζ₁ ζ₂ : UpperHalfPlane) :
    bergmanPairDiag1D k g₁ g₂ (h₂⁻¹ • ζ₁) (h₁⁻¹ • ζ₂) =
      bergmanPairDiag1D k (h₂ * g₁ * h₁⁻¹) (h₁ * g₂ * h₂⁻¹) ζ₁ ζ₂ := by
  let z₁ : UpperHalfPlane := h₂⁻¹ • ζ₁; let z₂ : UpperHalfPlane := h₁⁻¹ • ζ₂
  have hζ₁ : h₂ • z₁ = ζ₁ := smul_inv_smul h₂ ζ₁; have hζ₂ : h₁ • z₂ = ζ₂ := smul_inv_smul h₁ ζ₂
  have hinv₁ : conj (denom1D_hyp1d k h₁⁻¹ (h₁ • z₂)) * conj (denom1D_hyp1d k h₁ z₂) = 1 := by
    rw [← map_mul, ← denom1D_mul_hyp1d k (by simpa using inv_pos.mpr hh₁) hh₁ z₂, inv_mul_cancel]; simp [denom1D_hyp1d]
  have hinv₂ : conj (denom1D_hyp1d k h₂⁻¹ (h₂ • z₁)) * conj (denom1D_hyp1d k h₂ z₁) = 1 := by
    rw [← map_mul, ← denom1D_mul_hyp1d k (by simpa using inv_pos.mpr hh₂) hh₂ z₁, inv_mul_cancel]; simp [denom1D_hyp1d]
  have hbf₁ : bergmanFactor1D k (h₂ • z₁) (h₂ • (g₁ • z₂)) * denom1D_hyp1d k h₂ z₁ * conj (denom1D_hyp1d k h₂ (g₁ • z₂)) =
      bergmanFactor1D k z₁ (g₁ • z₂) := by exact bergmanFactor1D_smul k hh₂ z₁ (g₁ • z₂)
  have hbf₂ : bergmanFactor1D k (h₁ • z₂) (h₁ • (g₂ • z₁)) * denom1D_hyp1d k h₁ z₂ * conj (denom1D_hyp1d k h₁ (g₂ • z₁)) =
      bergmanFactor1D k z₂ (g₂ • z₁) := by exact bergmanFactor1D_smul k hh₁ z₂ (g₂ • z₁)
  symm; change bergmanFactor1D k ζ₁ ((h₂ * g₁ * h₁⁻¹) • ζ₂) * bergmanFactor1D k ζ₂ ((h₁ * g₂ * h₂⁻¹) • ζ₁) *
      conj (denom1D_hyp1d k (h₂ * g₁ * h₁⁻¹) ζ₂) * conj (denom1D_hyp1d k (h₁ * g₂ * h₂⁻¹) ζ₁) * ((ζ₁.im : ℝ) ^ k : ℂ) * ((ζ₂.im : ℝ) ^ k : ℂ) =
    bergmanFactor1D k z₁ (g₁ • z₂) * bergmanFactor1D k z₂ (g₂ • z₁) *
      conj (denom1D_hyp1d k g₁ z₂) * conj (denom1D_hyp1d k g₂ z₁) * ((z₁.im : ℝ) ^ k : ℂ) * ((z₂.im : ℝ) ^ k : ℂ)
  rw [show (h₂ * g₁ * h₁⁻¹) • ζ₂ = h₂ • (g₁ • z₂) from by rw [← hζ₂, ← mul_smul, show h₂ * g₁ * h₁⁻¹ * h₁ = h₂ * g₁ by group, mul_smul],
    show (h₁ * g₂ * h₂⁻¹) • ζ₁ = h₁ • (g₂ • z₁) from by rw [← hζ₁, ← mul_smul, show h₁ * g₂ * h₂⁻¹ * h₂ = h₁ * g₂ by group, mul_smul],
    ← hζ₁, ← hζ₂, denom1D_mul_hyp1d k (by simpa using mul_pos hh₂ hg₁) (by simpa using inv_pos.mpr hh₁) (h₁ • z₂), inv_smul_smul,
    denom1D_mul_hyp1d k hh₂ hg₁ z₂, denom1D_mul_hyp1d k (by simpa using mul_pos hh₁ hg₂) (by simpa using inv_pos.mpr hh₂) (h₂ • z₁),
    inv_smul_smul, denom1D_mul_hyp1d k hh₁ hg₂ z₁, map_mul, map_mul, map_mul, map_mul, im_pow_smul_hyp1d k hh₂ z₁, im_pow_smul_hyp1d k hh₁ z₂]
  calc _ = (bergmanFactor1D k (h₂ • z₁) (h₂ • (g₁ • z₂)) * denom1D_hyp1d k h₂ z₁ * conj (denom1D_hyp1d k h₂ (g₁ • z₂))) *
          (bergmanFactor1D k (h₁ • z₂) (h₁ • (g₂ • z₁)) * denom1D_hyp1d k h₁ z₂ * conj (denom1D_hyp1d k h₁ (g₂ • z₁))) *
          (conj (denom1D_hyp1d k h₁⁻¹ (h₁ • z₂)) * conj (denom1D_hyp1d k h₁ z₂)) *
          (conj (denom1D_hyp1d k h₂⁻¹ (h₂ • z₁)) * conj (denom1D_hyp1d k h₂ z₁)) *
          conj (denom1D_hyp1d k g₁ z₂) * conj (denom1D_hyp1d k g₂ z₁) * ((z₁.im : ℝ) ^ k : ℂ) * ((z₂.im : ℝ) ^ k : ℂ) := by ring
    _ = _ := by rw [hbf₁, hbf₂, hinv₁, hinv₂]; ring

/-- 1D hyperbolic twisted pair kernel in `(u₁, u₂, d)` coordinates with `d = t₂ - t₁`. -/
def hypPairKernel1D (k : ℕ) (r₁ r₂ u₁ u₂ d : ℝ) : ℂ :=
  if hr : r₁ ≠ 0 ∧ r₂ ≠ 0 then
    bergmanPairDiag1D k (TauCeti.diagGL ![Units.mk0 r₁ hr.1, 1])
      (TauCeti.diagGL ![Units.mk0 r₂ hr.2, 1]) (uhpUTEquiv (u₁, 0)) (uhpUTEquiv (u₂, d))
  else 0

private abbrev diag1_hyp1d (r : ℝ) (hr : r ≠ 0) : GL (Fin 2) ℝ := TauCeti.diagGL ![Units.mk0 r hr, 1]
private lemma diagGL_smul_coe_hyp1d {a b : ℝ} (hab : 0 < a * b) (w : UpperHalfPlane) :
    ((TauCeti.diagGL ![Units.mk0 a (fun h ↦ by simp [h] at hab),
        Units.mk0 b (fun h ↦ by simp [h] at hab)] • w : UpperHalfPlane) : ℂ) = ((a / b : ℝ) : ℂ) * (w : ℂ) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hab
  have hdet : 0 < ((TauCeti.diagGL ![Units.mk0 a (fun h ↦ by simp [h] at hab), Units.mk0 b hb0]).det : ℝ) := by
    simpa [TauCeti.det_diagGL, Fin.prod_univ_two] using hab
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.diagGL_coe, Fin.isValue,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
    Units.val_mk0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
    zero_mul, add_zero, zero_add]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hb0]
private lemma diag1_uhpUTEquiv_hyp1d (c u t : ℝ) :
    diag1_hyp1d (Real.exp c) (Real.exp_pos c).ne' • uhpUTEquiv (u, t) = uhpUTEquiv (u, t + c) := by
  apply UpperHalfPlane.ext
  have hcoe := diagGL_smul_coe_hyp1d (a := Real.exp c) (b := 1) (by simpa using Real.exp_pos c) (uhpUTEquiv (u, t))
  rw [show (Units.mk0 (1 : ℝ) one_ne_zero : ℝˣ) = 1 from Units.ext rfl, div_one] at hcoe
  change _ = ((uhpUTEquiv (u, t + c) : UpperHalfPlane) : ℂ); rw [hcoe]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    uhpUTEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, UpperHalfPlane.coe_mk, Real.exp_add] <;> ring
private lemma diagGL_comm_hyp1d (a₁ b₁ a₂ b₂ : ℝˣ) :
    TauCeti.diagGL ![a₁, b₁] * TauCeti.diagGL ![a₂, b₂] = TauCeti.diagGL ![a₂, b₂] * TauCeti.diagGL ![a₁, b₁] := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
private lemma diagGL_smul_div_hyp1d {a b : ℝ} (hab : 0 < a * b) (w : UpperHalfPlane) :
    TauCeti.diagGL ![Units.mk0 a (fun h ↦ by simp [h] at hab), Units.mk0 b (fun h ↦ by simp [h] at hab)] • w =
      diag1_hyp1d (a / b) (div_ne_zero (fun h ↦ by simp [h] at hab) (fun h ↦ by simp [h] at hab)) • w := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hab
  have hab' : 0 < (a / b) * 1 := by
    rw [mul_one, div_eq_mul_inv, show a * b⁻¹ = a * b * (b ^ 2)⁻¹ by field_simp [hb0]]
    exact mul_pos hab (inv_pos.mpr (sq_pos_of_ne_zero hb0))
  apply UpperHalfPlane.ext; have hR := diagGL_smul_coe_hyp1d hab' w
  rw [show (Units.mk0 (1 : ℝ) one_ne_zero : ℝˣ) = 1 from Units.ext rfl, div_one] at hR
  exact (diagGL_smul_coe_hyp1d hab w).trans hR.symm
private lemma denom1D_diag_eq_hyp1d (k : ℕ) {a b : ℝ} (hab : 0 < a * b) (w : UpperHalfPlane) :
    denom1D_hyp1d k (TauCeti.diagGL ![Units.mk0 a (fun h ↦ by simp [h] at hab), Units.mk0 b (fun h ↦ by simp [h] at hab)]) w =
      (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k) * denom1D_hyp1d k (diag1_hyp1d (a / b)
        (div_ne_zero (fun h ↦ by simp [h] at hab) (fun h ↦ by simp [h] at hab))) w := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hab
  have hpos_scale : ∀ {x y : ℝ}, 0 < x → 0 < y → (x * y) ^ ((k : ℝ) / 2) * y ^ (-(k : ℤ)) = (x / y) ^ ((k : ℝ) / 2) :=
    fun {x y} hx hy ↦ by
      rw [Real.mul_rpow hx.le hy.le, show y ^ (-(k : ℤ)) = (y ^ ((k : ℝ) / 2) * y ^ ((k : ℝ) / 2))⁻¹ from by
        rw [← Real.rpow_add hy, add_halves, Real.rpow_natCast, zpow_neg, zpow_natCast],
        mul_inv, Real.div_rpow hx.le hy.le]; field_simp [(Real.rpow_pos_of_pos hy ((k : ℝ) / 2)).ne']
  simp only [denom1D_hyp1d, TauCeti.det_diagGL, Fin.prod_univ_two, Units.val_mul, Units.val_mk0, Units.val_one,
    UpperHalfPlane.denom, TauCeti.diagGL_coe, Fin.isValue, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero,
    not_false_eq_true, Complex.ofReal_zero, zero_mul, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, Complex.ofReal_one, one_zpow, mul_one]
  by_cases hb : 0 < b
  · rw [ite_eq_left hb, one_mul]; exact_mod_cast hpos_scale (pos_of_mul_pos_left hab hb.le) hb
  · have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hb0
    rw [ite_eq_right hb, show (b : ℂ) = (-1 : ℂ) * ((-b : ℝ) : ℂ) by push_cast; ring, mul_zpow,
      show (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k by rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]]
    have hposC : ((((a * b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((-b : ℝ) : ℂ) ^ (-(k : ℤ))) = (((a / b) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
      have hpos := hpos_scale (neg_pos.mpr (by nlinarith : a < 0)) (neg_pos.mpr hb_neg)
      rw [neg_mul_neg, neg_div_neg_eq] at hpos; exact_mod_cast hpos
    rw [← hposC]; ring

/-- Diagonal evaluation of `bergmanPairDiag1D` in `uhpUTEquiv` coordinates reduces to
`hypPairKernel1D` depending only on `t₂ - t₁`. -/
theorem bergmanPairDiag1D_diag_eq_hypPairKernel1D {k : ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : 0 < a₁ * b₁) (hab₂ : 0 < a₂ * b₂) (u₁ t₁ u₂ t₂ : ℝ) :
    bergmanPairDiag1D k
        (TauCeti.diagGL ![Units.mk0 a₁ (by intro h; simp [h] at hab₁), Units.mk0 b₁ (by intro h; simp [h] at hab₁)])
        (TauCeti.diagGL ![Units.mk0 a₂ (by intro h; simp [h] at hab₂), Units.mk0 b₂ (by intro h; simp [h] at hab₂)])
        (uhpUTEquiv (u₁, t₁)) (uhpUTEquiv (u₂, t₂)) =
      (if 0 < b₁ then (1 : ℂ) else (-1 : ℂ) ^ k) * (if 0 < b₂ then (1 : ℂ) else (-1 : ℂ) ^ k) *
        hypPairKernel1D k (a₁ / b₁) (a₂ / b₂) u₁ u₂ (t₂ - t₁) := by
  have ha₁ : a₁ ≠ 0 := fun h ↦ by simp [h] at hab₁
  have hb₁ : b₁ ≠ 0 := fun h ↦ by simp [h] at hab₁
  have ha₂ : a₂ ≠ 0 := fun h ↦ by simp [h] at hab₂
  have hb₂ : b₂ ≠ 0 := fun h ↦ by simp [h] at hab₂
  let g₁ := TauCeti.diagGL ![Units.mk0 a₁ ha₁, Units.mk0 b₁ hb₁]; let g₂ := TauCeti.diagGL ![Units.mk0 a₂ ha₂, Units.mk0 b₂ hb₂]
  let h := diag1_hyp1d (Real.exp (-t₁)) (Real.exp_pos (-t₁)).ne'
  have hsgn : ∀ b : ℝ, conj (if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k) = if 0 < b then (1 : ℂ) else (-1 : ℂ) ^ k := fun b ↦ by split_ifs <;> simp
  rw [show bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, t₁)) (uhpUTEquiv (u₂, t₂)) =
      bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, 0)) (uhpUTEquiv (u₂, t₂ - t₁)) from by
    rw [← show h⁻¹ • uhpUTEquiv (u₁, 0) = uhpUTEquiv (u₁, t₁) from by rw [inv_smul_eq_iff, diag1_uhpUTEquiv_hyp1d]; simp,
      ← show h⁻¹ • uhpUTEquiv (u₂, t₂ - t₁) = uhpUTEquiv (u₂, t₂) from by rw [inv_smul_eq_iff, diag1_uhpUTEquiv_hyp1d]; ring_nf,
      bergmanPairDiag1D_conj_smul (by simpa [g₁, TauCeti.det_diagGL, Fin.prod_univ_two] using hab₁)
        (by simpa [g₂, TauCeti.det_diagGL, Fin.prod_univ_two] using hab₂)
        (by simp [h, TauCeti.det_diagGL, Fin.prod_univ_two, Real.exp_pos])
        (by simp [h, TauCeti.det_diagGL, Fin.prod_univ_two, Real.exp_pos]),
      show h * g₁ * h⁻¹ = g₁ from by rw [diagGL_comm_hyp1d, mul_inv_cancel_right],
      show h * g₂ * h⁻¹ = g₂ from by rw [diagGL_comm_hyp1d, mul_inv_cancel_right]],
    hypPairKernel1D, dite_eq_left ⟨div_ne_zero ha₁ hb₁, div_ne_zero ha₂ hb₂⟩]
  simp only [bergmanPairDiag1D]
  change _ * conj (denom1D_hyp1d k g₁ _) * conj (denom1D_hyp1d k g₂ _) * _ * _ = _ * _ *
    (_ * conj (denom1D_hyp1d k (diag1_hyp1d (a₁ / b₁) _) _) * conj (denom1D_hyp1d k (diag1_hyp1d (a₂ / b₂) _) _) * _ * _)
  rw [diagGL_smul_div_hyp1d hab₁, diagGL_smul_div_hyp1d hab₂,
    denom1D_diag_eq_hyp1d k hab₁, denom1D_diag_eq_hyp1d k hab₂, map_mul, map_mul, hsgn b₁, hsgn b₂]; ring

private lemma pair_cube_bound_hyp1d {x y A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y ≤ 2 * A) :
    (x * y) ^ 3 ≤ Real.sqrt (2 * A) ^ 3 * ((x ^ 3 + y ^ 3) / 2) := by
  have hpq : Real.sqrt x * Real.sqrt y ≤ Real.sqrt (2 * A) := by rw [← Real.sqrt_mul hx]; exact Real.sqrt_le_sqrt hxy
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 ≤ p ∧ p ^ 2 = x := ⟨_, Real.sqrt_nonneg x, Real.sq_sqrt hx⟩
  obtain ⟨q, hq0, rfl⟩ : ∃ q, 0 ≤ q ∧ q ^ 2 = y := ⟨_, Real.sqrt_nonneg y, Real.sq_sqrt hy⟩
  rw [Real.sqrt_sq hp0, Real.sqrt_sq hq0] at hpq
  calc (p ^ 2 * q ^ 2) ^ 3 = (p * q) ^ 3 * (p * q) ^ 3 := by ring
    _ ≤ Real.sqrt (2 * A) ^ 3 * (((p ^ 2) ^ 3 + (q ^ 2) ^ 3) / 2) :=
        mul_le_mul (pow_le_pow_left₀ (mul_nonneg hp0 hq0) hpq 3) (by nlinarith [sq_nonneg (p ^ 3 - q ^ 3)]) (by positivity) (by positivity)
private lemma diag_hypCoshInv_le_hyp1d {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u : ℝ, hypCoshInv (uhpUTEquiv (u, 0)) (diag1_hyp1d r hr.ne' • uhpUTEquiv (u, 0)) ≤ C₀ * (Real.sqrt (1 + u ^ 2))⁻¹ := by
  let m : ℝ := min ((1 - r) ^ 2) ((1 + r) ^ 2)
  have hm_pos : 0 < m := lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1.symm)) (by positivity)
  refine ⟨2 * Real.sqrt r / Real.sqrt m, by positivity, fun u ↦ ?_⟩
  let z := uhpUTEquiv (u, 0)
  have hz : (z : ℂ) = (u : ℂ) + Complex.I := by apply Complex.ext <;> simp [z, uhpUTEquiv]
  have hgz : ((diag1_hyp1d r hr.ne' • z : UpperHalfPlane) : ℂ) = (r : ℂ) * ((u : ℂ) + Complex.I) := by
    have h := diagGL_smul_coe_hyp1d (a := r) (b := 1) (by simpa using hr) z
    rw [show (Units.mk0 (1 : ℝ) one_ne_zero : ℝˣ) = 1 from Units.ext rfl, div_one] at h; simpa [hz] using h
  have hnsq : ‖(z : ℂ) - conj ((diag1_hyp1d r hr.ne' • z : UpperHalfPlane) : ℂ)‖ ^ 2 = (1 - r) ^ 2 * u ^ 2 + (1 + r) ^ 2 := by
    have hd : (z : ℂ) - conj ((diag1_hyp1d r hr.ne' • z : UpperHalfPlane) : ℂ) = (((1 - r) * u : ℝ) : ℂ) + (((1 + r : ℝ) : ℂ) * Complex.I) := by
      rw [hz, hgz, map_mul, map_add, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [hd, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsqrt_le : Real.sqrt m * Real.sqrt (1 + u ^ 2) ≤ ‖(z : ℂ) - conj ((diag1_hyp1d r hr.ne' • z : UpperHalfPlane) : ℂ)‖ := by
    rw [← Real.sqrt_mul hm_pos.le, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; rw [hnsq]; nlinarith [min_le_left ((1 - r) ^ 2) ((1 + r) ^ 2), min_le_right ((1 - r) ^ 2) ((1 + r) ^ 2), sq_nonneg u]
  rw [hypCoshInv, show z.im = 1 from by simp [z, uhpUTEquiv],
    show (diag1_hyp1d r hr.ne' • z).im = r from by change ((_ : UpperHalfPlane) : ℂ).im = r; rw [hgz]; simp, one_mul]
  calc Real.sqrt r * (2 * ‖(z : ℂ) - conj ((diag1_hyp1d r hr.ne' • z : UpperHalfPlane) : ℂ)‖⁻¹)
      ≤ Real.sqrt r * (2 * (Real.sqrt m * Real.sqrt (1 + u ^ 2))⁻¹) := by gcongr
    _ = (2 * Real.sqrt r / Real.sqrt m) * (Real.sqrt (1 + u ^ 2))⁻¹ := by rw [mul_inv, div_eq_mul_inv]; ring
private lemma hypPairMajorant_diag_bound_hyp1d {k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ * r₂ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u₁ u₂ d : ℝ,
      hypPairMajorant k (diag1_hyp1d r₁ hr₁.ne') (diag1_hyp1d r₂ hr₂.ne') (uhpUTEquiv (u₁, 0), uhpUTEquiv (u₂, d)) ≤
        C * (1 + u₁ ^ 2) ^ (-(3 : ℝ) / 4) *
          ((hypCoshInv (uhpUTEquiv (u₁, 0)) (diag1_hyp1d r₁ hr₁.ne' • uhpUTEquiv (u₂, d)) ^ 3 +
            hypCoshInv (diag1_hyp1d r₂ hr₂.ne' • uhpUTEquiv (u₁, 0)) (uhpUTEquiv (u₂, d)) ^ 3) / 2) := by
  have hmul_diag : diag1_hyp1d r₁ hr₁.ne' * diag1_hyp1d r₂ hr₂.ne' = diag1_hyp1d (r₁ * r₂) (mul_pos hr₁ hr₂).ne' := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨C₀, _, hC₀⟩ := diag_hypCoshInv_le_hyp1d (mul_pos hr₁ hr₂) hr
  refine ⟨Real.sqrt (2 * C₀) ^ 3, by positivity, fun u₁ u₂ d ↦ ?_⟩
  let z₁ := uhpUTEquiv (u₁, 0); let z₂ := uhpUTEquiv (u₂, d); let g₁ := diag1_hyp1d r₁ hr₁.ne'; let g₂ := diag1_hyp1d r₂ hr₂.ne'
  have hx0 := hypCoshInv_nonneg z₁ (g₁ • z₂)
  have hg₁ : 0 < (g₁.det : ℝ) := by simpa [g₁, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₁
  have hxyA : hypCoshInv z₁ (g₁ • z₂) * hypCoshInv z₂ (g₂ • z₁) ≤ 2 * (C₀ * (Real.sqrt (1 + u₁ ^ 2))⁻¹) := by
    rw [show hypCoshInv z₂ (g₂ • z₁) = hypCoshInv (g₁ • z₂) ((g₁ * g₂) • z₁) by rw [mul_smul, hypCoshInv_smul hg₁]]
    have hle := hC₀ u₁; rw [← hmul_diag] at hle; exact (hypCoshInv_mul_le z₁ (g₁ • z₂) _).trans (by linarith)
  have hsqrt_pow : Real.sqrt (2 * (C₀ * (Real.sqrt (1 + u₁ ^ 2))⁻¹)) ^ 3 = Real.sqrt (2 * C₀) ^ 3 * (1 + u₁ ^ 2) ^ (-(3 : ℝ) / 4) := by
    have h1u : (0 : ℝ) < 1 + u₁ ^ 2 := by positivity
    rw [← mul_assoc, Real.sqrt_mul (by positivity), mul_pow]; congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le, ← Real.rpow_mul h1u.le, ← Real.rpow_natCast _ 3, ← Real.rpow_mul h1u.le]
    congr 1; norm_num
  calc hypPairMajorant k g₁ g₂ (z₁, z₂)
      = (hypCoshInv z₁ (g₁ • z₂) * hypCoshInv z₂ (g₂ • z₁)) ^ k := by rw [hypPairMajorant, mul_pow]
    _ ≤ (hypCoshInv z₁ (g₁ • z₂) * hypCoshInv z₂ (g₂ • z₁)) ^ 3 := pow_le_pow_of_le_one (mul_nonneg hx0 (hypCoshInv_nonneg _ _))
        ((mul_le_of_le_one_right hx0 (hypCoshInv_le_one _ _)).trans (hypCoshInv_le_one _ _)) hk
    _ ≤ Real.sqrt (2 * (C₀ * (Real.sqrt (1 + u₁ ^ 2))⁻¹)) ^ 3 * ((hypCoshInv z₁ (g₁ • z₂) ^ 3 + hypCoshInv z₂ (g₂ • z₁) ^ 3) / 2) :=
        pair_cube_bound_hyp1d hx0 (hypCoshInv_nonneg _ _) hxyA
    _ = _ := by rw [hsqrt_pow, hypCoshInv_comm z₂ (g₂ • z₁)]
private lemma measurable_hypPairKernel1D_hyp1d (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2 := by
  have hmap : Measurable (fun p : ℝ × ℝ × ℝ ↦ (uhpUTEquiv (p.1, 0), uhpUTEquiv p.2)) :=
    (uhpUTEquiv.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
      (uhpUTEquiv.measurable.comp measurable_snd)
  have hm0 := (continuous_bergmanPairDiag1D k (diag1_hyp1d r₁ hr₁) (diag1_hyp1d r₂ hr₂)).measurable.comp hmap
  dsimp only [Function.comp_def] at hm0
  simpa only [hypPairKernel1D, hr₁, hr₂, ne_eq, not_false_eq_true, and_self, ↓reduceDIte] using hm0
private lemma uhp_ut_cube_hyp1d (z : UpperHalfPlane) :
    Integrable (fun q : ℝ × ℝ ↦ hypCoshInv z (uhpUTEquiv q) ^ 3) volume ∧ ∫ q : ℝ × ℝ, hypCoshInv z (uhpUTEquiv q) ^ 3 = 8 * Real.pi := by
  have hi := (measurePreserving_uhpUTEquiv.integrable_comp_emb uhpUTEquiv.measurableEmbedding
    (g := fun w : UpperHalfPlane ↦ hypCoshInv z w ^ 3)).mpr (integrable_hypCoshInv_cube z)
  have heq := (measurePreserving_uhpUTEquiv.integral_comp uhpUTEquiv.measurableEmbedding
    (fun w : UpperHalfPlane ↦ hypCoshInv z w ^ 3)).trans (integral_hypCoshInv_cube z)
  rw [Measure.volume_eq_prod]; exact ⟨hi, heq⟩
private lemma integrable_weighted_hypPairKernel1D_hyp1d {k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ * r₂ ≠ 1) {w : ℝ → ℝ} (hw0 : ∀ u, 0 ≤ w u)
    (hw_meas : Measurable w) (hw_int : Integrable (fun u : ℝ ↦ w u * (1 + u ^ 2) ^ (-(3 : ℝ) / 4)) volume) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ (w p.1 : ℂ) * hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2) volume := by
  let g₁ := diag1_hyp1d r₁ hr₁.ne'; let g₂ := diag1_hyp1d r₂ hr₂.ne'
  have hg₁ : 0 < (g₁.det : ℝ) := by simpa [g₁, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₁
  have hg₂ : 0 < (g₂.det : ℝ) := by simpa [g₂, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₂
  obtain ⟨C, _, hC⟩ := hypPairMajorant_diag_bound_hyp1d hk hr₁ hr₂ hr
  have hf_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ (w p.1 : ℂ) * hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2) :=
    (Complex.continuous_ofReal.measurable.comp (hw_meas.comp measurable_fst)).mul (measurable_hypPairKernel1D_hyp1d k hr₁.ne' hr₂.ne')
  have hbound : ∀ (u₁ : ℝ) (q : ℝ × ℝ), ‖(w u₁ : ℂ) * hypPairKernel1D k r₁ r₂ u₁ q.1 q.2‖ ≤ (w u₁ * C * (1 + u₁ ^ 2) ^ (-(3 : ℝ) / 4)) *
      ((hypCoshInv (g₁⁻¹ • uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) ^ 3 + hypCoshInv (g₂ • uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) ^ 3) / 2) :=
    fun u₁ q ↦ by
      rw [show hypCoshInv (g₁⁻¹ • uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) = hypCoshInv (uhpUTEquiv (u₁, 0)) (g₁ • uhpUTEquiv q) from by
          rw [← hypCoshInv_smul hg₁ (g₁⁻¹ • uhpUTEquiv (u₁, 0)) (uhpUTEquiv q), smul_inv_smul],
        show hypPairKernel1D k r₁ r₂ u₁ q.1 q.2 = bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) from by
          rw [hypPairKernel1D, dite_eq_left ⟨hr₁.ne', hr₂.ne'⟩], norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw0 u₁), norm_bergmanPairDiag1D k hg₁ hg₂ (uhpUTEquiv (u₁, 0)) (uhpUTEquiv q)]
      exact (mul_le_mul_of_nonneg_left (hC u₁ q.1 q.2) (hw0 u₁)).trans_eq (by ring)
  have hint_q : ∀ u₁ : ℝ, Integrable (fun q : ℝ × ℝ ↦ (w u₁ : ℂ) * hypPairKernel1D k r₁ r₂ u₁ q.1 q.2) volume :=
    fun u₁ ↦ ((((uhp_ut_cube_hyp1d _).1.add (uhp_ut_cube_hyp1d _).1).div_const 2).const_mul _).mono'
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall (hbound u₁))
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hf_meas.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hint_q, ?_⟩
  refine (hw_int.const_mul (C * (8 * Real.pi))).mono'
    hf_meas.aestronglyMeasurable.norm.integral_prod_right' (Filter.Eventually.of_forall fun u₁ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun q ↦ norm_nonneg _)]
  calc ∫ q : ℝ × ℝ, ‖(w u₁ : ℂ) * hypPairKernel1D k r₁ r₂ u₁ q.1 q.2‖
      ≤ ∫ q : ℝ × ℝ, (w u₁ * C * (1 + u₁ ^ 2) ^ (-(3 : ℝ) / 4)) *
          ((hypCoshInv (g₁⁻¹ • uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) ^ 3 + hypCoshInv (g₂ • uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) ^ 3) / 2) :=
        integral_mono (hint_q u₁).norm ((((uhp_ut_cube_hyp1d _).1.add (uhp_ut_cube_hyp1d _).1).div_const 2).const_mul _) (hbound u₁)
    _ = (C * (8 * Real.pi)) * (w u₁ * (1 + u₁ ^ 2) ^ (-(3 : ℝ) / 4)) := by
        rw [integral_const_mul, integral_div, integral_add (uhp_ut_cube_hyp1d _).1 (uhp_ut_cube_hyp1d _).1, (uhp_ut_cube_hyp1d _).2, (uhp_ut_cube_hyp1d _).2]; ring

theorem integrable_hypPairKernel1D {k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ * r₂ ≠ 1) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2) volume := by
  have hint : Integrable (fun u : ℝ ↦ (1 : ℝ) * (1 + u ^ 2) ^ (-(3 : ℝ) / 4)) volume := by
    convert (integrable_rpow_neg_one_add_norm_sq (μ := volume) (E := ℝ) (by simp; norm_num : (Module.finrank ℝ ℝ : ℝ) < 3 / 2)).const_mul (1 : ℝ) using 2
    simp [Real.norm_eq_abs, sq_abs]; norm_num
  simpa using integrable_weighted_hypPairKernel1D_hyp1d hk hr₁ hr₂ hr (fun _ ↦ zero_le_one) measurable_const hint
theorem integrable_log1_mul_hypPairKernel1D {k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ * r₂ ≠ 1) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ (Real.log (1 + p.1 ^ 2) : ℂ) * hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2) volume := by
  have hw0 : ∀ u : ℝ, 0 ≤ Real.log (1 + u ^ 2) := fun u ↦ Real.log_nonneg (by linarith [sq_nonneg u])
  have hw_meas : Measurable fun u : ℝ ↦ Real.log (1 + u ^ 2) := Real.measurable_log.comp (measurable_const.add (measurable_id.pow_const 2))
  refine integrable_weighted_hypPairKernel1D_hyp1d hk hr₁ hr₂ hr hw0 hw_meas ?_
  refine ((integrable_rpow_neg_one_add_norm_sq (μ := volume) (E := ℝ) (by simp; norm_num : (Module.finrank ℝ ℝ : ℝ) < 5 / 4)).const_mul 8).mono'
    (hw_meas.mul ((measurable_const.add (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  have h1u : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hlog_le : Real.log (1 + u ^ 2) ≤ 8 * (1 + u ^ 2) ^ ((1 : ℝ) / 8) := by
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1u ((1 : ℝ) / 8)); rw [Real.log_rpow h1u] at hsub; linarith
  rw [Real.norm_of_nonneg (mul_nonneg (hw0 u) (Real.rpow_nonneg h1u.le _))]
  calc Real.log (1 + u ^ 2) * (1 + u ^ 2) ^ (-(3 : ℝ) / 4) ≤ (8 * (1 + u ^ 2) ^ ((1 : ℝ) / 8)) * (1 + u ^ 2) ^ (-(3 : ℝ) / 4) := by gcongr
    _ = 8 * (1 + ‖u‖ ^ 2) ^ (-(5 / 4 : ℝ) / 2) := by rw [mul_assoc, ← Real.rpow_add h1u, Real.norm_eq_abs, sq_abs]; norm_num

private def swapNeg_hyp1d : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ where
  toFun p := (p.2.1, p.1, -p.2.2)
  invFun p := (p.2.1, p.1, -p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd.neg)
  measurable_invFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd.neg)
private lemma measurePreserving_swapNeg_hyp1d : MeasurePreserving swapNeg_hyp1d volume volume := by
  refine ⟨swapNeg_hyp1d.measurable, ?_⟩; ext s hs
  rw [swapNeg_hyp1d.map_apply, ← lintegral_indicator_one (swapNeg_hyp1d.measurable hs), ← lintegral_indicator_one hs]
  have hm_s : Measurable (s.indicator (1 : ℝ × ℝ × ℝ → ENNReal)) := measurable_const.indicator hs
  have hm_swap : Measurable fun p : ℝ × ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ × ℝ → ENNReal) (swapNeg_hyp1d p) := hm_s.comp swapNeg_hyp1d.measurable
  have hm_in : Measurable fun q : ℝ × ℝ ↦ ∫⁻ c : ℝ, s.indicator (1 : ℝ × ℝ × ℝ → ENNReal) (q.2, q.1, c) ∂volume :=
    (hm_s.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  have hrow : ∀ a : ℝ, ∫⁻ q : ℝ × ℝ, s.indicator 1 (swapNeg_hyp1d (a, q)) ∂(volume.prod volume) =
      ∫⁻ b : ℝ, ∫⁻ c : ℝ, s.indicator 1 (b, a, c) ∂volume ∂volume := fun a ↦ by
    rw [lintegral_prod (fun q : ℝ × ℝ ↦ s.indicator 1 (swapNeg_hyp1d (a, q))) (hm_swap.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    simp_rw [swapNeg_hyp1d, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      fun b ↦ (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun c ↦ s.indicator (1 : ℝ × ℝ × ℝ → ENNReal) (b, a, c))]
  rw [show (swapNeg_hyp1d ⁻¹' s).indicator (1 : ℝ × ℝ × ℝ → ENNReal) = fun p ↦ s.indicator 1 (swapNeg_hyp1d p) from rfl,
    Measure.volume_eq_prod, lintegral_prod _ hm_swap.aemeasurable]
  simp_rw [Measure.volume_eq_prod, hrow]
  rw [← lintegral_prod (fun q : ℝ × ℝ ↦ ∫⁻ c : ℝ, s.indicator 1 (q.2, q.1, c)) hm_in.aemeasurable,
    lintegral_prod_symm _ hm_in.aemeasurable, lintegral_prod _ hm_s.aemeasurable]
  congr 1; ext b; rw [lintegral_prod (fun q : ℝ × ℝ ↦ s.indicator 1 (b, q)) (hm_s.comp (measurable_const.prodMk measurable_id)).aemeasurable]

/-- Joint `L¹`-integrability of `log(1 + u₂²) * hypPairKernel1D k r₁ r₂` for `k ≥ 3`. -/
theorem integrable_log2_mul_hypPairKernel1D {k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ * r₂ ≠ 1) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ (Real.log (1 + p.2.1 ^ 2) : ℂ) * hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2) volume := by
  let g₁ := diag1_hyp1d r₁ hr₁.ne'; let g₂ := diag1_hyp1d r₂ hr₂.ne'
  have hg₁ : 0 < (g₁.det : ℝ) := by simpa [g₁, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₁
  have hg₂ : 0 < (g₂.det : ℝ) := by simpa [g₂, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₂
  have hmaj_symm : ∀ u₁ u₂ d : ℝ, hypPairMajorant k g₁ g₂ (uhpUTEquiv (u₁, 0), uhpUTEquiv (u₂, d)) =
      hypPairMajorant k g₂ g₁ (uhpUTEquiv (u₂, 0), uhpUTEquiv (u₁, -d)) := fun u₁ u₂ d ↦ by
    let h := diag1_hyp1d (Real.exp (-d)) (Real.exp_pos (-d)).ne'
    have hh : 0 < (h.det : ℝ) := by simp [h, TauCeti.det_diagGL, Fin.prod_univ_two, Real.exp_pos]
    have h1 : h • uhpUTEquiv (u₁, 0) = uhpUTEquiv (u₁, -d) := by rw [diag1_uhpUTEquiv_hyp1d, zero_add]
    have h2 : h • uhpUTEquiv (u₂, d) = uhpUTEquiv (u₂, 0) := by rw [diag1_uhpUTEquiv_hyp1d, add_neg_cancel]
    rw [hypPairMajorant, hypPairMajorant, ← hypCoshInv_smul hh (uhpUTEquiv (u₁, 0)) (g₁ • uhpUTEquiv (u₂, d)),
      ← hypCoshInv_smul hh (uhpUTEquiv (u₂, d)) (g₂ • uhpUTEquiv (u₁, 0)),
      show h • (g₁ • uhpUTEquiv (u₂, d)) = g₁ • uhpUTEquiv (u₂, 0) from by rw [← mul_smul, diagGL_comm_hyp1d, mul_smul, h2],
      show h • (g₂ • uhpUTEquiv (u₁, 0)) = g₂ • uhpUTEquiv (u₁, -d) from by rw [← mul_smul, diagGL_comm_hyp1d, mul_smul, h1],
      h1, h2, mul_comm]
  have hdom : Integrable (fun p : ℝ × ℝ × ℝ ↦
      ‖(Real.log (1 + (swapNeg_hyp1d p).1 ^ 2) : ℂ) * hypPairKernel1D k r₂ r₁ (swapNeg_hyp1d p).1 (swapNeg_hyp1d p).2.1 (swapNeg_hyp1d p).2.2‖) volume :=
    (measurePreserving_swapNeg_hyp1d.integrable_comp_emb swapNeg_hyp1d.measurableEmbedding
      (g := fun p : ℝ × ℝ × ℝ ↦ ‖(Real.log (1 + p.1 ^ 2) : ℂ) * hypPairKernel1D k r₂ r₁ p.1 p.2.1 p.2.2‖)).mpr
      (integrable_log1_mul_hypPairKernel1D hk hr₂ hr₁ (by rwa [mul_comm])).norm
  refine hdom.mono' ((Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp (measurable_const.add (measurable_snd.fst.pow_const 2)))).mul
    (measurable_hypPairKernel1D_hyp1d k hr₁.ne' hr₂.ne')).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg p.2.1])),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg (swapNeg_hyp1d p).1]))]
  simp only [swapNeg_hyp1d, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hypPairKernel1D, hr₁.ne', hr₂.ne', ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
  rw [norm_bergmanPairDiag1D k hg₁ hg₂, norm_bergmanPairDiag1D k hg₂ hg₁, hmaj_symm p.1 p.2.1 p.2.2]

/-- The triple integral of `hypPairKernel1D k r₁ r₂` vanishes identically for `k ≥ 3`, `r₁, r₂ > 0`, `r₁ * r₂ ≠ 1`. -/
theorem integral_hypPairKernel1D_eq_zero {k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ * r₂ ≠ 1) :
    ∫ p : ℝ × ℝ × ℝ, hypPairKernel1D k r₁ r₂ p.1 p.2.1 p.2.2 = 0 := by
  let g₁ := diag1_hyp1d r₁ hr₁.ne'; let g₂ := diag1_hyp1d r₂ hr₂.ne'
  have hg₁ : 0 < (g₁.det : ℝ) := by simpa [g₁, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₁
  have hg₂ : 0 < (g₂.det : ℝ) := by simpa [g₂, TauCeti.det_diagGL, Fin.prod_univ_two] using hr₂
  have hc_ne : ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith : (k : ℝ) - 1 ≠ 0))
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hinner : ∀ u₁ : ℝ, ∫ q : ℝ × ℝ, hypPairKernel1D k r₁ r₂ u₁ q.1 q.2 =
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)⁻¹ * (((r₁ * r₂ : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) * hypKernel1D k (r₁ * r₂) u₁ := fun u₁ ↦ by
    have hdiag := bergmanDiag1D_diag_eq_hypKernel1D (k := k) (a := r₁ * r₂) (b := 1) (by simpa using mul_pos hr₁ hr₂) u₁ 0
    simp only [one_pos, ↓reduceIte, div_one, one_mul, show (Units.mk0 (1 : ℝ) one_ne_zero : ℝˣ) = 1 from Units.ext rfl] at hdiag
    rw [show ∫ q : ℝ × ℝ, hypPairKernel1D k r₁ r₂ u₁ q.1 q.2 = ∫ w : UpperHalfPlane, bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, 0)) w from by
        simp_rw [show ∀ q : ℝ × ℝ, hypPairKernel1D k r₁ r₂ u₁ q.1 q.2 = bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, 0)) (uhpUTEquiv q) from
          fun q ↦ by rw [hypPairKernel1D, dite_eq_left ⟨hr₁.ne', hr₂.ne'⟩]]
        rw [Measure.volume_eq_prod]
        exact measurePreserving_uhpUTEquiv.integral_comp uhpUTEquiv.measurableEmbedding (fun w ↦ bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, 0)) w),
      show ∫ w : UpperHalfPlane, bergmanPairDiag1D k g₁ g₂ (uhpUTEquiv (u₁, 0)) w =
        ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)⁻¹) * bergmanDiag1D k (g₁ * g₂) (uhpUTEquiv (u₁, 0)) from by
        rw [← bergmanPairDiag1D_collapse hk g₁ g₂ hg₁ hg₂ (uhpUTEquiv (u₁, 0)), ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul],
      show g₁ * g₂ = diag1_hyp1d (r₁ * r₂) (mul_pos hr₁ hr₂).ne' from by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [g₁, g₂, TauCeti.diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two],
      hdiag, mul_assoc]
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using integrable_hypPairKernel1D hk hr₁ hr₂ hr)]
  simp_rw [hinner]; rw [integral_const_mul, integral_hypKernel1D_eq_zero (by omega) (mul_pos hr₁ hr₂) hr, mul_zero]

end Lib.HilbertGalois