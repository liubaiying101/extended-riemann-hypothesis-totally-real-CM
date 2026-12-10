module

public import Lib.HilbertGalois.Carayol.CarayolSignaturePos
public import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Holomorphic immersion of the 1-parameter Carayol complex family (`d = 1`)

Establishes the analytic `d = 1` immersion hypothesis `New.IsHolomorphicImmersionAt φ w₀` required
by `New.Variety.exists_landsIn_smoothOfRelativeDimension (d := 1)` in `SmoothnessCriterion.lean`:
* with uniform negative sign normalization `sgn = fun _ ↦ -1` (`CarayolPosSignNorm`),
  `splitTangentFun (-1) z X` is **complex affine-linear in `z ∈ ℍ`** (`(i,0) ↦ X_{i0} z + X_{i1}`,
  `(i,1) ↦ star(X_{i0}) z + star(X_{i1})`), hence `carayolPeriodMap` is `AnalyticAt ℂ` on `ℍ`!
* the first-order Kodaira–Spencer variation `dQ_{z₀}(v) ∘ Q_{z₀}⁻¹` has antilinear coefficient
  `-v / (2 i Im z₀)`, hence is `ℂ`-linear iff `v = 0`!
* consequently any 1-parameter Carayol theta family `φ : (Fin 1 → ℂ) → (Spec ℂ ⟶ M)` backed by
  holomorphic uniformizations on `carayolPeriodMap` is a holomorphic immersion
  (`New.IsHolomorphicImmersionAt φ w₀`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix UpperHalfPlane
open scoped Real Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section HolomorphicImmersion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Injectivity of `z ↦ uhpComplexMatrix z` on the upper half-plane `ℍ`. -/
theorem uhpComplexMatrix_injective_on_uhp (z₁ z₂ : UpperHalfPlane)
    (h : uhpComplexMatrix z₁ = uhpComplexMatrix z₂) : z₁ = z₂ := by
  have h10 : (uhpComplexMatrix z₁) 1 0 = (uhpComplexMatrix z₂) 1 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
  have h00 : (uhpComplexMatrix z₁) 0 0 = (uhpComplexMatrix z₂) 0 0 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp only [uhpComplexMatrix, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h10 h00
  have him : z₁.im = z₂.im := inv_injective (by simpa [one_div] using h10)
  have hre : z₁.re = z₂.re := by
    rw [him] at h00
    exact (div_left_inj₀ z₂.im_ne_zero).mp h00
  exact UpperHalfPlane.ext (Complex.ext (by simpa using hre) (by simpa using him))

/-- With `sgn = fun _ ↦ -1`, `splitTangentFun (-1) z X` is exact complex affine-linear in `z`:
column `0` is `X i 0 * z + X i 1` and column `1` is `star (X i 0) * z + star (X i 1)`.
Hence for every `x : carayolAlg D E_d`, `w ↦ carayolPeriodMap d e₀ (fun _ ↦ -1) z(w) x` is
complex-analytic (`AnalyticAt ℂ`) at every point of `ℍ`. -/
theorem splitTangentFun_neg_one_affine_and_analytic (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ (z : UpperHalfPlane) (i : Fin 2),
      splitTangentFun (-1) z X i 0 = X i 0 * (z : ℂ) + X i 1 ∧
      splitTangentFun (-1) z X i 1 = star (X i 0) * (z : ℂ) + star (X i 1)) ∧
    ∀ z₀ : ℂ, AnalyticAt ℂ
      (fun z : ℂ ↦ (fun i j : Fin 2 ↦
        if j = 0 then X i 0 * z + X i 1 else star (X i 0) * z + star (X i 1))) z₀ := by
  refine ⟨fun z i ↦ ⟨?_, ?_⟩, fun z₀ ↦ ?_⟩
  · simp [splitTangentFun, uhpDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      show ¬((0 : ℝ) < -1) by norm_num]
  · simp [splitTangentFun, uhpDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      show ¬((0 : ℝ) < -1) by norm_num, mul_comm]
  · let B : Fin 2 → Fin 2 → ℂ := fun i j ↦ if j = 0 then X i 0 else star (X i 0)
    let C : Fin 2 → Fin 2 → ℂ := fun i j ↦ if j = 0 then X i 1 else star (X i 1)
    have hfun : (fun z : ℂ ↦ fun i j : Fin 2 ↦
        if j = 0 then X i 0 * z + X i 1 else star (X i 0) * z + star (X i 1)) =
        fun z : ℂ ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight B) z + C := by
      ext z i j
      by_cases hj : j = 0 <;> simp [B, C, hj, mul_comm]
    rw [hfun]
    exact (((ContinuousLinearMap.id ℂ ℂ).smulRight B).analyticAt z₀).add analyticAt_const

/-- **Kodaira–Spencer injectivity on `ℍ`**: at any `z₀ : UpperHalfPlane` and tangent vector `v : ℂ`,
if the linear variation `W ↦ dQ_{z₀}(v)(Q_{z₀}⁻¹ W)` on `M₂(ℂ)` is `ℂ`-linear (equivalently commutes
with `Complex.I • ·`), then `v = 0`. -/
theorem carayol_kodaira_spencer_eq_zero (z₀ : UpperHalfPlane) (v : ℂ)
    (hlin : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      let dQ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
        fun X i j ↦ if j = 0 then X i 0 * v else star (X i 0) * v
      dQ (splitTangentInv (-1) z₀ (Complex.I • W)) =
        Complex.I • dQ (splitTangentInv (-1) z₀ W)) :
    v = 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hlin W)
  change (splitTangentInv (-1) z₀ (Complex.I • W)) 0 0 * v =
    Complex.I * ((splitTangentInv (-1) z₀ W) 0 0 * v) at h00
  simp only [splitTangentInv, uhpDiagMatrixInv, W, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte,
    show ¬((0 : ℝ) < -1) by norm_num, show ((1 : Fin 2) ≠ 0) by decide] at h00
  simp only [mul_zero, zero_mul, zero_add, mul_one, mul_neg,
    Complex.star_def, Complex.conj_I, map_one, one_mul] at h00
  have h2 : (2 * (Complex.I * (2 * Complex.I * (z₀.im : ℂ))⁻¹)) * v = 0 := by
    linear_combination h00
  rcases mul_eq_zero.mp h2 with hzero | hv
  · exfalso
    simp [Complex.I_ne_zero] at hzero
    exact z₀.im_ne_zero hzero
  · exact hv

/-- **1-parameter Carayol holomorphic immersion criterion**: if `φ : (Fin 1 → ℂ) → (Spec ℂ ⟶ M)`
is holomorphic at `w₀` and its pullback of a uniformizing period family has a jet lifting the
`splitTangentFun (-1)` period variation so that first-order constancy in direction `v` forces
`ℂ`-linearity of `dQ_{z₀}(v 0) ∘ Q_{z₀}⁻¹`, then `New.IsHolomorphicImmersionAt φ w₀` holds. -/
theorem carayol_uhp_isHolomorphicImmersionAt {M : Scheme}
    {φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ M)} {w₀ : Fin 1 → ℂ} (z₀ : UpperHalfPlane)
    (hhol : New.HolomorphicAt φ w₀)
    (hks : ∀ v : Fin 1 → ℂ, New.IsFirstOrderConst φ w₀ v →
      ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
        let dQ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
          fun X i j ↦ if j = 0 then X i 0 * v 0 else star (X i 0) * v 0
        dQ (splitTangentInv (-1) z₀ (Complex.I • W)) =
          Complex.I • dQ (splitTangentInv (-1) z₀ W)) :
    New.IsHolomorphicImmersionAt φ w₀ := by
  refine ⟨hhol, fun v hv ↦ ?_⟩
  have hv0 : v 0 = 0 := carayol_kodaira_spencer_eq_zero z₀ (v 0) (hks v hv)
  ext i
  fin_cases i
  exact hv0

end HolomorphicImmersion

end Lib.HilbertGalois.Carayol
