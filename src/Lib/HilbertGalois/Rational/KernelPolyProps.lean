module

public import Lib.HilbertGalois.Rational.KernelLatticeDefs
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Algebraic properties of `kernelMatrix` and `kernelPoly`

* `kernelMatrix_det`: `det (kernelMatrix d N f' X) = -(f')² d · q_lat(X)` (when `f' · N₁' = N`).
* `kernelMatrix_injective`: `kernelMatrix d N f'` is injective when `d, N, f' ≠ 0`.
* `kernelPoly_ne_zero`: `Q_X(z) ≠ 0` on all of `ℍ²` whenever `0 < q_lat(X)`.
* `kernelPoly_neg`: `Q_{-X}(z) = -Q_X(z)`.
* `kernelPolyMatrix_slash`: `denom(γ₁, z₁) · denom(γ₂, z₂) · Q_M(γ • z) = Q_{γᵀ M γ^σ}(z)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix NumberField

namespace Lib.HilbertGalois.Rational

/-- Determinant identity `det M(X) = -(f')² d · q_lat(X)` when `f' · N₁' = N`. -/
theorem kernelMatrix_det {d N f' N₁' : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hN : f' * N₁' = N) (X : KernelVec d) :
    (kernelMatrix d N f' X).det =
      -(((f' : realQuadField d) ^ 2 * (d : realQuadField d)) *
        (kernelQuadLat d N₁' X : realQuadField d)) := by
  have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
  have hmul : (X.y : realQuadField d) * quadGalAut d (X.y : realQuadField d) =
      (realQuadNorm d X.y : realQuadField d) := by
    have h := congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d))
      (realQuadConj_mul_self hd hd8 X.y)
    simpa [realQuadConj] using h
  have hN' : (N : realQuadField d) = (f' : realQuadField d) * (N₁' : realQuadField d) := by
    exact_mod_cast hN.symm
  simp only [kernelMatrix, kernelQuadLat, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  rw [hN']
  linear_combination (f' : realQuadField d) ^ 2 * (X.y : realQuadField d) *
    quadGalAut d (X.y : realQuadField d) * hsq +
    (f' : realQuadField d) ^ 2 * (d : realQuadField d) * hmul

/-- `kernelMatrix d N f'` is injective when `d, N, f'` are nonzero. -/
theorem kernelMatrix_injective {d N f' : ℕ} (hd : d ≠ 0) (hN : N ≠ 0) (hf' : f' ≠ 0) :
    Function.Injective (kernelMatrix d N f') := by
  intro X₁ X₂ h
  have hd0 : (d : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hN0 : (N : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hf'0 : (f' : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hf'
  have hsqrt0 : realQuadSqrtMem d ≠ 0 := fun h0 ↦ by
    have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
    rw [h0, zero_pow two_ne_zero] at hsq
    exact hd0 hsq.symm
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M 0 1) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M 1 1) h
  simp only [kernelMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h11
  have ha : X₁.a = X₂.a :=
    Int.cast_injective (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hN0 hf'0) hd0) h00)
  have hy : X₁.y = X₂.y := Subtype.ext (mul_left_cancel₀ (mul_ne_zero hf'0 hsqrt0) h01)
  have hc : X₁.c = X₂.c := Int.cast_injective h11
  exact KernelVec.ext ha hy hc

/-- Nonvanishing on `ℍ²`: if `q_lat(X) > 0` (and `f' · N₁' = N`, `f' ≠ 0`), then `Q_X(z) ≠ 0`. -/
theorem kernelPoly_ne_zero {d N f' N₁' : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (hN : f' * N₁' = N) (hf' : f' ≠ 0) {X : KernelVec d} (hpos : 0 < kernelQuadLat d N₁' X)
    (z : HilbertHalfSpace (realQuadField d)) :
    kernelPoly d N f' X z ≠ 0 := by
  intro hz
  let M := kernelMatrix d N f' X
  let w₁ := realQuadPosPlace d
  let w₂ := realQuadNegPlace d
  let A : ℝ := realEmb w₁ (M 0 0)
  let B₁ : ℝ := realEmb w₁ (M 0 1)
  let B₂ : ℝ := realEmb w₁ (M 1 0)
  let C : ℝ := realEmb w₁ (M 1 1)
  let z₁ : ℂ := (z w₁ : ℂ)
  let z₂ : ℂ := (z w₂ : ℂ)
  have hz_eq : (A : ℂ) * z₁ * z₂ + (B₁ : ℂ) * z₁ + (B₂ : ℂ) * z₂ + (C : ℂ) = 0 := hz
  let Δ : ℝ := (f' : ℝ) ^ 2 * (d : ℝ) * (kernelQuadLat d N₁' X : ℝ)
  have hΔ_pos : 0 < Δ := by
    have hf'pos : (0 : ℝ) < f' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf')
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
    have hqpos : (0 : ℝ) < kernelQuadLat d N₁' X := Int.cast_pos.mpr hpos
    positivity
  have hdet : A * C - B₁ * B₂ = -Δ := by
    have h := congrArg (realEmb w₁) (kernelMatrix_det hd hd8 hN X)
    rw [Matrix.det_fin_two] at h
    simpa [A, B₁, B₂, C, M, Δ] using h
  have hy₁ : 0 < z₁.im := (z w₁).im_pos
  have hy₂ : 0 < z₂.im := (z w₂).im_pos
  by_cases hA : A = 0
  · rw [hA, zero_mul, zero_sub, neg_inj] at hdet
    have hB : 0 < B₁ * B₂ := by linarith
    have him : B₁ * z₁.im + B₂ * z₂.im = 0 := by
      have h := congrArg Complex.im hz_eq
      simp only [hA, Complex.ofReal_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero, Complex.zero_im] at h
      exact h
    have him2 : B₁ ^ 2 * z₁.im + B₁ * B₂ * z₂.im = 0 := by linear_combination B₁ * him
    have hpos2 : 0 < B₁ ^ 2 * z₁.im + B₁ * B₂ * z₂.im := by positivity
    linarith
  · let u₁ : ℂ := (A : ℂ) * z₁ + (B₂ : ℂ)
    let u₂ : ℂ := (A : ℂ) * z₂ + (B₁ : ℂ)
    have hu_prod : u₁ * u₂ = (Δ : ℂ) := by
      have hΔ' : (B₁ : ℂ) * (B₂ : ℂ) - (A : ℂ) * (C : ℂ) = (Δ : ℂ) := by
        exact_mod_cast (by linarith [hdet] : B₁ * B₂ - A * C = Δ)
      linear_combination (A : ℂ) * hz_eq + hΔ'
    have hu1_im : u₁.im = A * z₁.im := by simp [u₁]
    have hu2_im : u₂.im = A * z₂.im := by simp [u₂]
    have hre : u₁.re * u₂.re - u₁.im * u₂.im = Δ := by
      simpa [Complex.mul_re] using congrArg Complex.re hu_prod
    have him : u₁.re * u₂.im + u₁.im * u₂.re = 0 := by
      simpa [Complex.mul_im] using congrArg Complex.im hu_prod
    have hsq_eq : u₁.im * u₂.im * (u₂.re ^ 2 + u₂.im ^ 2) + Δ * u₂.im ^ 2 = 0 := by
      linear_combination u₂.re * u₂.im * him - u₂.im ^ 2 * hre
    have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
    have hu_im_pos : 0 < u₁.im * u₂.im := by
      rw [hu1_im, hu2_im, show A * z₁.im * (A * z₂.im) = A ^ 2 * (z₁.im * z₂.im) by ring]
      positivity
    have hu2_im_pos : 0 < u₂.im ^ 2 := by
      rw [hu2_im, mul_pow]
      positivity
    have hpos3 : 0 < u₁.im * u₂.im * (u₂.re ^ 2 + u₂.im ^ 2) + Δ * u₂.im ^ 2 := by positivity
    linarith

/-- Oddness of `kernelPoly`: `Q_{-X}(z) = -Q_X(z)`. -/
theorem kernelPoly_neg {d N f' : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (X : KernelVec d) (z : HilbertHalfSpace (realQuadField d)) :
    kernelPoly d N f' (-X) z = -kernelPoly d N f' X z := by
  have hM : kernelMatrix d N f' (-X) = -kernelMatrix d N f' X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kernelMatrix]
  rw [kernelPoly, hM]
  simp only [kernelPoly, kernelPolyMatrix, Matrix.neg_apply, map_neg, Complex.ofReal_neg]
  ring

/-- Möbius transformation law for `kernelPolyMatrix`:
`denom(γ₁, z₁) · denom(γ₂, z₂) · Q_M(γ • z) = Q_{γᵀ M γ^σ}(z)` for `γ ∈ GL₂⁺(K_d)`. -/
theorem kernelPolyMatrix_mobius {d : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)]
    (M : Matrix (Fin 2) (Fin 2) (realQuadField d)) {γ : GL (Fin 2) (realQuadField d)}
    (hγ : γ ∈ GL2Plus (realQuadField d)) (z : HilbertHalfSpace (realQuadField d)) :
    (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) : ℂ) *
      (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) : ℂ) *
      kernelPolyMatrix d M (γ • z) =
    kernelPolyMatrix d
      ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ * M *
        (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) z := by
  have hdet₁ : 0 < ((toGLReal (realQuadPosPlace d) γ).det : ℝ) :=
    toGLReal_det_pos hγ (realQuadPosPlace d)
  have hdet₂ : 0 < ((toGLReal (realQuadNegPlace d) γ).det : ℝ) :=
    toGLReal_det_pos hγ (realQuadNegPlace d)
  have hden₁ : UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ)
      (z (realQuadPosPlace d)) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hden₂ : UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ)
      (z (realQuadNegPlace d)) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hz₁ : (((γ • z) (realQuadPosPlace d) : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.num (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) /
        UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) := by
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet₁]
  have hz₂ : (((γ • z) (realQuadNegPlace d) : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.num (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) /
        UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) := by
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet₂]
  have hto : ∀ (w : InfinitePlace (realQuadField d)) (i j : Fin 2),
      (toGLReal w γ) i j = realEmb w ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j) :=
    fun _ _ _ ↦ rfl
  have hsig : ∀ i j : Fin 2,
      (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j =
        quadGalAut d ((γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) i j) :=
    fun _ _ ↦ rfl
  have hconj : ∀ x : realQuadField d,
      realEmb (realQuadPosPlace d) (quadGalAut d x) = realEmb (realQuadNegPlace d) x := fun x ↦
    (realEmb_negPlace_eq_posPlace_conj hd x).symm
  dsimp only [kernelPolyMatrix]
  rw [hz₁, hz₂]
  field_simp [hden₁, hden₂]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hto, Matrix.mul_apply,
    Matrix.transpose_apply, hsig, Fin.sum_univ_two, Fin.isValue, map_add, map_mul,
    Complex.ofReal_add, Complex.ofReal_mul, hconj]
  ring

end Lib.HilbertGalois.Rational
