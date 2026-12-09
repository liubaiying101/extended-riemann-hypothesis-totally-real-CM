module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelPolyProps
import Mathlib.Algebra.Order.Star.Real

/-!
# Exact `O(2, 2)` majorant identity, compact box lower bound, and derivative bound

* `kernelPolyOnC_normSq_eq`: exact algebraic identity
  `‖Q_X(z)‖² = (y₁ y₂ A)² + y₁² (A x₂ + B₁)² + y₂² (A x₁ + B₂)² + (A x₁ x₂ + B₁ x₁ + B₂ x₂ + C)²
    + 2 y₁ y₂ (B₁ B₂ - A C)`.
* `kernelPolyOnC_ne_zero`: `Q_X(z) ≠ 0` on `halfSpaceSet K_d` whenever `0 < q_lat(X)`.
* `kernelBox_poly_lower_bound`: on any box `kernelBox d R δ` (`0 < δ`), there is `c > 0` with
  `c * (kernelNormSq d X + m) ≤ ‖Q_X(z)‖²` for all `X ∈ kernelFiber d 𝔫 ψ m`.
* `norm_kernelTermDeriv_le`: for `z ∈ halfSpaceSet K_d` with `δ ≤ Im z_w` (`0 < δ`) and `0 < q_lat X`,
  `‖kernelTermDeriv d k 𝔫 ψ X z‖ ≤ (2 * Real.sqrt 2 * k / δ) * ‖kernelTermOnC d k 𝔫 ψ X z‖`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Exact `O(2, 2)` majorant identity for `‖kernelPolyOnC d N f' X z‖²`. -/
theorem kernelPolyOnC_normSq_eq {d N f' N₁' : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (hN : f' * N₁' = N) (X : KernelVec d) (z : InfinitePlace (realQuadField d) → ℂ) :
    let w₁ := realQuadPosPlace d
    let w₂ := realQuadNegPlace d
    let M := kernelMatrix d N f' X
    let A : ℝ := realEmb w₁ (M 0 0)
    let B₁ : ℝ := realEmb w₁ (M 0 1)
    let B₂ : ℝ := realEmb w₁ (M 1 0)
    let C : ℝ := realEmb w₁ (M 1 1)
    let x₁ : ℝ := (z w₁).re
    let y₁ : ℝ := (z w₁).im
    let x₂ : ℝ := (z w₂).re
    let y₂ : ℝ := (z w₂).im
    ‖kernelPolyOnC d N f' X z‖ ^ 2 =
      (y₁ * y₂ * A) ^ 2 + y₁ ^ 2 * (A * x₂ + B₁) ^ 2 + y₂ ^ 2 * (A * x₁ + B₂) ^ 2 +
        (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 +
        2 * y₁ * y₂ * ((f' : ℝ) ^ 2 * (d : ℝ) * (kernelQuadLat d N₁' X : ℝ)) := by
  have hdet := congrArg (realEmb (realQuadPosPlace d)) (kernelMatrix_det hd hd8 hN X)
  rw [Matrix.det_fin_two] at hdet
  simp only [map_sub, map_mul, map_neg, map_pow, map_natCast, map_intCast] at hdet
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp only [kernelPolyOnC]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im]
  linear_combination -2 * (z (realQuadPosPlace d)).im * (z (realQuadNegPlace d)).im * hdet

/-- Nonvanishing of `kernelPolyOnC` on `halfSpaceSet (realQuadField d)` whenever `0 < q_lat(X)`. -/
theorem kernelPolyOnC_ne_zero {d N f' N₁' : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (hN : f' * N₁' = N) (hf' : f' ≠ 0) {X : KernelVec d} (hpos : 0 < kernelQuadLat d N₁' X)
    {z : InfinitePlace (realQuadField d) → ℂ} (hz : z ∈ halfSpaceSet (realQuadField d)) :
    kernelPolyOnC d N f' X z ≠ 0 := by
  have hy₁ : 0 < (z (realQuadPosPlace d)).im := hz (realQuadPosPlace d)
  have hy₂ : 0 < (z (realQuadNegPlace d)).im := hz (realQuadNegPlace d)
  have hf'pos : (0 : ℝ) < f' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf')
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hqpos : (0 : ℝ) < kernelQuadLat d N₁' X := Int.cast_pos.mpr hpos
  have hnorm : 0 < ‖kernelPolyOnC d N f' X z‖ ^ 2 := by
    rw [kernelPolyOnC_normSq_eq hd hd8 hN X z]
    positivity
  intro h0
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
  exact lt_irrefl 0 hnorm

/-- Uniform quadratic lower bound on any compact box `kernelBox d R δ` (`0 < δ`):
there exists `c > 0` such that `c * (kernelNormSq d X + m) ≤ ‖Q_X(z)‖²` for all `m : ℕ`,
`X ∈ kernelFiber d 𝔫 ψ m`, and `z ∈ kernelBox d R δ`. -/
theorem kernelBox_poly_lower_bound {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {R δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) (X : kernelFiber d 𝔫 ψ m),
        ∀ z ∈ kernelBox d R δ,
          c * (kernelNormSq d X.1 + (m : ℝ)) ≤
            ‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖ ^ 2 := by
  set N := Ideal.absNorm 𝔫.1
  set f' := kernelModulus 𝔫 ψ
  set N₁' := kernelCofactor 𝔫 ψ
  obtain ⟨hN, hf', -, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hN0 : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hf'_pos : (0 : ℝ) < f' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf')
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  let KB : ℝ := 2 * (δ ^ 2)⁻¹ + 2 * R ^ 2 * (δ ^ 4)⁻¹
  let K : ℝ :=
    (((N : ℝ) * f' * d) ^ 2)⁻¹ * (δ ^ 4)⁻¹ +
      2 * ((f' : ℝ) ^ 2 * d)⁻¹ * KB +
      (4 + 4 * R ^ 4 * (δ ^ 4)⁻¹ + 8 * R ^ 2 * KB) +
      (2 * δ ^ 2 * (f' : ℝ) ^ 2 * (d : ℝ) ^ 2)⁻¹
  have hKB_nn : 0 ≤ KB := by positivity
  have hK_pos : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.mpr hK_pos, fun m X z hz ↦ ?_⟩
  let w₁ := realQuadPosPlace d
  let w₂ := realQuadNegPlace d
  let M := kernelMatrix d N f' X.1
  let A : ℝ := realEmb w₁ (M 0 0)
  let B₁ : ℝ := realEmb w₁ (M 0 1)
  let B₂ : ℝ := realEmb w₁ (M 1 0)
  let C : ℝ := realEmb w₁ (M 1 1)
  let x₁ : ℝ := (z w₁).re
  let y₁ : ℝ := (z w₁).im
  let x₂ : ℝ := (z w₂).re
  let y₂ : ℝ := (z w₂).im
  set S : ℝ := ‖kernelPolyOnC d N f' X.1 z‖ ^ 2
  obtain ⟨hx₁, hy₁, _⟩ := hz w₁
  obtain ⟨hx₂, hy₂, _⟩ := hz w₂
  have hy₁_nn : 0 ≤ y₁ := hδ.le.trans hy₁
  have hy₂_nn : 0 ≤ y₂ := hδ.le.trans hy₂
  have hq : (kernelQuadLat d N₁' X.1 : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast X.2
  have hS_eq : S = (y₁ * y₂ * A) ^ 2 + y₁ ^ 2 * (A * x₂ + B₁) ^ 2 +
      y₂ ^ 2 * (A * x₁ + B₂) ^ 2 + (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 +
      2 * y₁ * y₂ * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ))) := by
    dsimp only [S, A, B₁, B₂, C, M, x₁, y₁, x₂, y₂, w₁, w₂]
    rw [kernelPolyOnC_normSq_eq hd hd8 hN X.1 z, hq]
  have h1n : 0 ≤ (y₁ * y₂ * A) ^ 2 := sq_nonneg _
  have h2n : 0 ≤ y₁ ^ 2 * (A * x₂ + B₁) ^ 2 := by positivity
  have h3n : 0 ≤ y₂ ^ 2 * (A * x₁ + B₂) ^ 2 := by positivity
  have h4n : 0 ≤ (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 := sq_nonneg _
  have h5n : 0 ≤ 2 * y₁ * y₂ * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ))) := by positivity
  have hT₁ : (y₁ * y₂ * A) ^ 2 ≤ S := by linarith
  have hT₂ : y₁ ^ 2 * (A * x₂ + B₁) ^ 2 ≤ S := by linarith
  have hT₃ : y₂ ^ 2 * (A * x₁ + B₂) ^ 2 ≤ S := by linarith
  have hT₄ : (A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C) ^ 2 ≤ S := by linarith
  have hT₅ : 2 * y₁ * y₂ * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ))) ≤ S := by linarith
  have hx₁_sq : x₁ ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x₁]; exact pow_le_pow_left₀ (abs_nonneg _) hx₁ 2
  have hx₂_sq : x₂ ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x₂]; exact pow_le_pow_left₀ (abs_nonneg _) hx₂ 2
  have hA_sq : A ^ 2 ≤ (δ ^ 4)⁻¹ * S := by
    have h1 : δ ^ 4 * A ^ 2 ≤ (y₁ * y₂ * A) ^ 2 := by
      have : δ ^ 4 ≤ y₁ ^ 2 * y₂ ^ 2 := by
        nlinarith [pow_le_pow_left₀ hδ.le hy₁ 2, pow_le_pow_left₀ hδ.le hy₂ 2]
      calc δ ^ 4 * A ^ 2 ≤ y₁ ^ 2 * y₂ ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg A)
        _ = (y₁ * y₂ * A) ^ 2 := by ring
    exact (le_inv_mul_iff₀ (pow_pos hδ 4)).mpr (h1.trans hT₁)
  have hB_bound : ∀ u v t : ℝ, δ ≤ t → |v| ≤ R → t ^ 2 * (A * v + u) ^ 2 ≤ S →
      u ^ 2 ≤ KB * S := fun u v t ht hv htu ↦ by
    have hv_sq : v ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hAvu : (A * v + u) ^ 2 ≤ (δ ^ 2)⁻¹ * S :=
      (le_inv_mul_iff₀ (pow_pos hδ 2)).mpr
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le ht 2) (sq_nonneg _)).trans htu)
    have hAv : (A * v) ^ 2 ≤ R ^ 2 * (δ ^ 4)⁻¹ * S := by
      calc (A * v) ^ 2 = A ^ 2 * v ^ 2 := by ring
        _ ≤ ((δ ^ 4)⁻¹ * S) * R ^ 2 := mul_le_mul hA_sq hv_sq (sq_nonneg _) (by positivity)
        _ = R ^ 2 * (δ ^ 4)⁻¹ * S := by ring
    have hu : u ^ 2 ≤ 2 * (A * v + u) ^ 2 + 2 * (A * v) ^ 2 := by
      nlinarith [sq_nonneg (A * v + u + A * v)]
    calc u ^ 2 ≤ 2 * ((δ ^ 2)⁻¹ * S) + 2 * (R ^ 2 * (δ ^ 4)⁻¹ * S) := by linarith
      _ = KB * S := by simp only [KB]; ring
  have hB₁_sq : B₁ ^ 2 ≤ KB * S := hB_bound B₁ x₂ y₁ hy₁ hx₂ hT₂
  have hB₂_sq : B₂ ^ 2 ≤ KB * S := hB_bound B₂ x₁ y₂ hy₂ hx₁ hT₃
  have hC_sq : C ^ 2 ≤ (4 + 4 * R ^ 4 * (δ ^ 4)⁻¹ + 8 * R ^ 2 * KB) * S := by
    set t₁ := A * x₁ * x₂ + B₁ * x₁ + B₂ * x₂ + C
    have hquad : C ^ 2 ≤ 4 * (t₁ ^ 2 + (A * x₁ * x₂) ^ 2 + (B₁ * x₁) ^ 2 + (B₂ * x₂) ^ 2) := by
      have hC_eq' : C = t₁ - A * x₁ * x₂ - B₁ * x₁ - B₂ * x₂ := by simp only [t₁]; ring
      rw [hC_eq']
      nlinarith [sq_nonneg (t₁ + A * x₁ * x₂), sq_nonneg (t₁ + B₁ * x₁), sq_nonneg (t₁ + B₂ * x₂),
        sq_nonneg (A * x₁ * x₂ - B₁ * x₁), sq_nonneg (A * x₁ * x₂ - B₂ * x₂),
        sq_nonneg (B₁ * x₁ - B₂ * x₂)]
    have hAx : (A * x₁ * x₂) ^ 2 ≤ R ^ 4 * (δ ^ 4)⁻¹ * S := by
      have hx12 : x₁ ^ 2 * x₂ ^ 2 ≤ R ^ 4 := by
        calc x₁ ^ 2 * x₂ ^ 2 ≤ R ^ 2 * R ^ 2 := mul_le_mul hx₁_sq hx₂_sq (sq_nonneg _) (sq_nonneg _)
          _ = R ^ 4 := by ring
      calc (A * x₁ * x₂) ^ 2 = A ^ 2 * (x₁ ^ 2 * x₂ ^ 2) := by ring
        _ ≤ ((δ ^ 4)⁻¹ * S) * R ^ 4 := mul_le_mul hA_sq hx12 (by positivity) (by positivity)
        _ = R ^ 4 * (δ ^ 4)⁻¹ * S := by ring
    have hB₁x : (B₁ * x₁) ^ 2 ≤ R ^ 2 * KB * S := by
      calc (B₁ * x₁) ^ 2 = B₁ ^ 2 * x₁ ^ 2 := by ring
        _ ≤ (KB * S) * R ^ 2 := mul_le_mul hB₁_sq hx₁_sq (sq_nonneg _) (by positivity)
        _ = R ^ 2 * KB * S := by ring
    have hB₂x : (B₂ * x₂) ^ 2 ≤ R ^ 2 * KB * S := by
      calc (B₂ * x₂) ^ 2 = B₂ ^ 2 * x₂ ^ 2 := by ring
        _ ≤ (KB * S) * R ^ 2 := mul_le_mul hB₂_sq hx₂_sq (sq_nonneg _) (by positivity)
        _ = R ^ 2 * KB * S := by ring
    linarith
  have hm_le : (m : ℝ) ≤ (2 * δ ^ 2 * (f' : ℝ) ^ 2 * (d : ℝ) ^ 2)⁻¹ * S := by
    refine (le_inv_mul_iff₀ (by positivity)).mpr ?_
    have hy12 : δ ^ 2 ≤ y₁ * y₂ := by nlinarith
    have hfac_nn : 0 ≤ 2 * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ))) := by positivity
    calc 2 * δ ^ 2 * (f' : ℝ) ^ 2 * (d : ℝ) ^ 2 * (m : ℝ)
        = δ ^ 2 * (2 * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ)))) := by ring
      _ ≤ (y₁ * y₂) * (2 * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_right hy12 hfac_nn
      _ = 2 * y₁ * y₂ * ((f' : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * (m : ℝ))) := by ring
      _ ≤ S := hT₅
  have hA_eq : A = (N : ℝ) * f' * d * (X.1.a : ℝ) := by simp [A, M, kernelMatrix]
  have hB₁_eq : B₁ = (f' : ℝ) * Real.sqrt d * realEmb w₁ (X.1.y : realQuadField d) := by
    dsimp only [B₁, M, w₁]
    simp only [kernelMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, map_natCast]
    rw [(realEmb_pos_neg_sqrt hd).1]
  have hB₂_eq : B₂ = -(f' : ℝ) * Real.sqrt d * realEmb w₂ (X.1.y : realQuadField d) := by
    dsimp only [B₂, M, w₁, w₂]
    simp only [kernelMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, map_mul, map_neg, map_natCast]
    rw [(realEmb_pos_neg_sqrt hd).1, realEmb_negPlace_eq_posPlace_conj hd]
    ring
  have hC_eq : C = (X.1.c : ℝ) := by simp [C, M, kernelMatrix]
  have ha_sq : (X.1.a : ℝ) ^ 2 ≤ (((N : ℝ) * f' * d) ^ 2)⁻¹ * (δ ^ 4)⁻¹ * S := by
    rw [mul_assoc]
    refine (le_inv_mul_iff₀ (by positivity)).mpr ?_
    calc ((N : ℝ) * f' * d) ^ 2 * (X.1.a : ℝ) ^ 2 = A ^ 2 := by rw [hA_eq]; ring
      _ ≤ (δ ^ 4)⁻¹ * S := hA_sq
  have hy₁_emb : (realEmb w₁ (X.1.y : realQuadField d)) ^ 2 ≤ ((f' : ℝ) ^ 2 * d)⁻¹ * KB * S := by
    rw [mul_assoc]
    refine (le_inv_mul_iff₀ (by positivity)).mpr ?_
    calc (f' : ℝ) ^ 2 * d * (realEmb w₁ (X.1.y : realQuadField d)) ^ 2 = B₁ ^ 2 := by
          rw [hB₁_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      _ ≤ KB * S := hB₁_sq
  have hy₂_emb : (realEmb w₂ (X.1.y : realQuadField d)) ^ 2 ≤ ((f' : ℝ) ^ 2 * d)⁻¹ * KB * S := by
    rw [mul_assoc]
    refine (le_inv_mul_iff₀ (by positivity)).mpr ?_
    calc (f' : ℝ) ^ 2 * d * (realEmb w₂ (X.1.y : realQuadField d)) ^ 2 = B₂ ^ 2 := by
          rw [hB₂_eq]; ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      _ ≤ KB * S := hB₂_sq
  have hc_sq : (X.1.c : ℝ) ^ 2 ≤ (4 + 4 * R ^ 4 * (δ ^ 4)⁻¹ + 8 * R ^ 2 * KB) * S := by
    rwa [← hC_eq]
  have hsum : kernelNormSq d X.1 + (m : ℝ) ≤ K * S := by
    dsimp only [kernelNormSq, w₁, w₂] at ha_sq hy₁_emb hy₂_emb hc_sq ⊢
    have hK_eq : K * S =
        (((N : ℝ) * f' * d) ^ 2)⁻¹ * (δ ^ 4)⁻¹ * S +
        ((f' : ℝ) ^ 2 * d)⁻¹ * KB * S + ((f' : ℝ) ^ 2 * d)⁻¹ * KB * S +
        (4 + 4 * R ^ 4 * (δ ^ 4)⁻¹ + 8 * R ^ 2 * KB) * S +
        (2 * δ ^ 2 * (f' : ℝ) ^ 2 * (d : ℝ) ^ 2)⁻¹ * S := by
      simp only [K]; ring
    linarith
  calc K⁻¹ * (kernelNormSq d X.1 + (m : ℝ))
      ≤ K⁻¹ * (K * S) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)
    _ = S := by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Derivative-to-term norm bound: whenever `0 < δ ≤ Im z_w` for all `w` and `0 < q_lat(X)`,
`‖kernelTermDeriv d k 𝔫 ψ X z‖ ≤ (2 * √2 * k / δ) * ‖kernelTermOnC d k 𝔫 ψ X z‖`. -/
theorem norm_kernelTermDeriv_le {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {X : KernelVec d} (hpos : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X)
    {δ : ℝ} (hδ : 0 < δ) {z : InfinitePlace (realQuadField d) → ℂ}
    (hz : ∀ w : InfinitePlace (realQuadField d), δ ≤ (z w).im) :
    ‖kernelTermDeriv d k 𝔫 ψ X z‖ ≤
      (2 * Real.sqrt 2 * (k : ℝ) / δ) * ‖kernelTermOnC d k 𝔫 ψ X z‖ := by
  have hd : d.Prime := Fact.out
  set N := Ideal.absNorm 𝔫.1
  set f' := kernelModulus 𝔫 ψ
  set N₁' := kernelCofactor 𝔫 ψ
  obtain ⟨hN, hf', -, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hz_hs : z ∈ halfSpaceSet (realQuadField d) := fun w ↦ lt_of_lt_of_le hδ (hz w)
  have hQ_ne : kernelPolyOnC d N f' X z ≠ 0 :=
    kernelPolyOnC_ne_zero hd hd8 hN hf' hpos hz_hs
  have hQ_norm_pos : 0 < ‖kernelPolyOnC d N f' X z‖ := norm_pos_iff.mpr hQ_ne
  let w₁ := realQuadPosPlace d
  let w₂ := realQuadNegPlace d
  let M := kernelMatrix d N f' X
  let A : ℝ := realEmb w₁ (M 0 0)
  let B₁ : ℝ := realEmb w₁ (M 0 1)
  let B₂ : ℝ := realEmb w₁ (M 1 0)
  let u₁ : ℂ := (A : ℂ) * z w₁ + (B₂ : ℂ)
  let u₂ : ℂ := (A : ℂ) * z w₂ + (B₁ : ℂ)
  let L : (InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ :=
    u₂ • ContinuousLinearMap.proj (R := ℂ) w₁ + u₁ • ContinuousLinearMap.proj (R := ℂ) w₂
  have hderiv : kernelTermDeriv d k 𝔫 ψ X z =
      (-(k : ℂ) * kernelWeight d 𝔫 ψ X * (kernelPolyOnC d N f' X z) ^ (-(k : ℤ) - 1)) • L := rfl
  have hpow : (kernelPolyOnC d N f' X z) ^ (-(k : ℤ) - 1) =
      (kernelPolyOnC d N f' X z) ^ (-(k : ℤ)) * (kernelPolyOnC d N f' X z)⁻¹ :=
    zpow_sub_one₀ hQ_ne (-(k : ℤ))
  have hscalar : ‖-(k : ℂ) * kernelWeight d 𝔫 ψ X * (kernelPolyOnC d N f' X z) ^ (-(k : ℤ) - 1)‖ =
      (k : ℝ) * ‖kernelTermOnC d k 𝔫 ψ X z‖ * ‖kernelPolyOnC d N f' X z‖⁻¹ := by
    rw [hpow]
    simp only [kernelTermOnC, norm_mul, norm_neg, Complex.norm_natCast, norm_inv]
    ring
  have hproj : ∀ w : InfinitePlace (realQuadField d),
      ‖ContinuousLinearMap.proj (R := ℂ) w‖ ≤ 1 := fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun (v : InfinitePlace (realQuadField d) → ℂ) ↦ by
      simpa using norm_le_pi_norm v w
  have hL : ‖L‖ ≤ ‖u₂‖ + ‖u₁‖ := by
    calc ‖L‖ ≤ ‖u₂ • ContinuousLinearMap.proj (R := ℂ) w₁‖ +
          ‖u₁ • ContinuousLinearMap.proj (R := ℂ) w₂‖ := norm_add_le _ _
      _ = ‖u₂‖ * ‖ContinuousLinearMap.proj (R := ℂ) w₁‖ +
          ‖u₁‖ * ‖ContinuousLinearMap.proj (R := ℂ) w₂‖ := by simp only [norm_smul]
      _ ≤ ‖u₂‖ * 1 + ‖u₁‖ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hproj w₁) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hproj w₂) (norm_nonneg _))
      _ = ‖u₂‖ + ‖u₁‖ := by ring
  have hy₁ : δ ≤ (z w₁).im := hz w₁
  have hy₂ : δ ≤ (z w₂).im := hz w₂
  have hy₁p : 0 ≤ (z w₁).im := hδ.le.trans hy₁
  have hy₂p : 0 ≤ (z w₂).im := hδ.le.trans hy₂
  have hQ_sq := kernelPolyOnC_normSq_eq hd hd8 hN X z
  have hq_nn : 0 ≤ (f' : ℝ) ^ 2 * (d : ℝ) * (kernelQuadLat d N₁' X : ℝ) := by
    have hqpos : (0 : ℝ) < kernelQuadLat d N₁' X := Int.cast_pos.mpr hpos
    positivity
  have hT₄_nn : 0 ≤ (A * (z w₁).re * (z w₂).re + B₁ * (z w₁).re + B₂ * (z w₂).re +
      realEmb w₁ (M 1 1)) ^ 2 := sq_nonneg _
  have hT₅_nn : 0 ≤ 2 * (z w₁).im * (z w₂).im *
      ((f' : ℝ) ^ 2 * (d : ℝ) * (kernelQuadLat d N₁' X : ℝ)) := by positivity
  have hT₁ : ((z w₁).im * (z w₂).im * A) ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 := by
    nlinarith [hQ_sq, hT₄_nn, hT₅_nn, mul_nonneg (sq_nonneg (z w₁).im) (sq_nonneg (A * (z w₂).re + B₁)),
      mul_nonneg (sq_nonneg (z w₂).im) (sq_nonneg (A * (z w₁).re + B₂))]
  have hT₂ : (z w₁).im ^ 2 * (A * (z w₂).re + B₁) ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 := by
    nlinarith [hQ_sq, hT₄_nn, hT₅_nn, sq_nonneg ((z w₁).im * (z w₂).im * A),
      mul_nonneg (sq_nonneg (z w₂).im) (sq_nonneg (A * (z w₁).re + B₂))]
  have hT₃ : (z w₂).im ^ 2 * (A * (z w₁).re + B₂) ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 := by
    nlinarith [hQ_sq, hT₄_nn, hT₅_nn, sq_nonneg ((z w₁).im * (z w₂).im * A),
      mul_nonneg (sq_nonneg (z w₁).im) (sq_nonneg (A * (z w₂).re + B₁))]
  have hu_bound : ∀ (a t s : ℝ) (u : ℂ), δ ≤ t →
      u.re = a ∧ u.im = A * s → t ^ 2 * a ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 →
      (t * s * A) ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 →
      ‖u‖ ≤ Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ := by
    intro a t s u ht ⟨hur, hui⟩ hta hts
    have ht_sq : δ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hδ.le ht 2
    have h1 : δ ^ 2 * a ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right ht_sq (sq_nonneg a)).trans hta
    have h2 : δ ^ 2 * (A * s) ^ 2 ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 := by
      have hle : δ ^ 2 * (A * s) ^ 2 ≤ (t * s * A) ^ 2 := by
        calc δ ^ 2 * (A * s) ^ 2 = δ ^ 2 * (s ^ 2 * A ^ 2) := by ring
          _ ≤ t ^ 2 * (s ^ 2 * A ^ 2) := mul_le_mul_of_nonneg_right ht_sq (by positivity)
          _ = (t * s * A) ^ 2 := by ring
      exact hle.trans hts
    have hnorm_sq : ‖u‖ ^ 2 = a ^ 2 + (A * s) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hur, hui]; ring
    have hsq_le : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ) ^ 2 := by
      have hmul : δ ^ 2 * ‖u‖ ^ 2 ≤ 2 * ‖kernelPolyOnC d N f' X z‖ ^ 2 := by
        calc δ ^ 2 * ‖u‖ ^ 2 = δ ^ 2 * a ^ 2 + δ ^ 2 * (A * s) ^ 2 := by rw [hnorm_sq]; ring
          _ ≤ ‖kernelPolyOnC d N f' X z‖ ^ 2 + ‖kernelPolyOnC d N f' X z‖ ^ 2 := add_le_add h1 h2
          _ = 2 * ‖kernelPolyOnC d N f' X z‖ ^ 2 := by ring
      have hdiv : ‖u‖ ^ 2 ≤ 2 * ‖kernelPolyOnC d N f' X z‖ ^ 2 / δ ^ 2 :=
        (le_div_iff₀' (pow_pos hδ 2)).mpr hmul
      calc ‖u‖ ^ 2 ≤ 2 * ‖kernelPolyOnC d N f' X z‖ ^ 2 / δ ^ 2 := hdiv
        _ = (Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hu₂ : ‖u₂‖ ≤ Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ :=
    hu_bound (A * (z w₂).re + B₁) (z w₁).im (z w₂).im u₂ hy₁
      ⟨by simp [u₂], by simp [u₂]⟩ hT₂ hT₁
  have hu₁ : ‖u₁‖ ≤ Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ :=
    hu_bound (A * (z w₁).re + B₂) (z w₂).im (z w₁).im u₁ hy₂
      ⟨by simp [u₁], by simp [u₁]⟩ hT₃ (by simpa [mul_comm (z w₂).im (z w₁).im] using hT₁)
  calc ‖kernelTermDeriv d k 𝔫 ψ X z‖
      = (k : ℝ) * ‖kernelTermOnC d k 𝔫 ψ X z‖ * ‖kernelPolyOnC d N f' X z‖⁻¹ * ‖L‖ := by
        rw [hderiv, norm_smul, hscalar]
    _ ≤ (k : ℝ) * ‖kernelTermOnC d k 𝔫 ψ X z‖ * ‖kernelPolyOnC d N f' X z‖⁻¹ *
          (2 * Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖L‖ ≤ ‖u₂‖ + ‖u₁‖ := hL
          _ ≤ Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ +
              Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ := add_le_add hu₂ hu₁
          _ = 2 * Real.sqrt 2 * ‖kernelPolyOnC d N f' X z‖ / δ := by ring
    _ = (2 * Real.sqrt 2 * (k : ℝ) / δ) * ‖kernelTermOnC d k 𝔫 ψ X z‖ := by
        field_simp [hQ_norm_pos.ne']

end Lib.HilbertGalois.Rational
