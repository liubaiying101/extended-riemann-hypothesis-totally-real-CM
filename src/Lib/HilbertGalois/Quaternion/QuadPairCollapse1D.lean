module

public import Lib.HilbertGalois.Quaternion.GL2RealHypCoords
import Lib.HilbertGalois.Quaternion.QuadTwistedBergman
import Lib.Speed

/-!
# Archimedean pair collapse in trace-integrand normalisation

For a real place `τ` of `F` with the two places `w, σ w` of `F₀ = F(√d)` above it, the `σ`-twisted
diagonal Bergman integrand at the pair is

`bergmanPairDiag1D k g₁ g₂ z w =
   B(z, g₁ w) · B(w, g₂ z) · conj(j(g₁, w)) · conj(j(g₂, z)) · Im(z)^k · Im(w)^k`,

with `j(g, z) = det(g)^{k/2} (c z + d)^{-k}` (real power `k/2`, as in `automorphyFactor`).

* `bergmanPairDiag1D_collapse`: `(k-1)/(4π) · ∫ bergmanPairDiag1D k g₁ g₂ z w dw =
  bergmanDiag1D k (g₁ g₂) z`. Exactly one factor `(k-1)/(4π)` is consumed, for every `k ≥ 3`.
* `integrable_bergmanPairDiag1D`: the pair integrand is integrable in `w`.

Both are derived from `bergman_reproducing_pair_collapse`, which is stated for the conjugate
integrand with the integer power `⌊k/2⌋` of the determinants.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped ComplexConjugate

namespace Lib.HilbertGalois

/-- `σ`-twisted diagonal Bergman integrand at a pair of real places. -/
def bergmanPairDiag1D (k : ℕ) (g₁ g₂ : GL (Fin 2) ℝ) (z w : UpperHalfPlane) : ℂ :=
  bergmanFactor1D k z (g₁ • w) * bergmanFactor1D k w (g₂ • z) *
    conj ((((g₁.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ))) *
    conj ((((g₂.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ))) *
    ((z.im : ℝ) ^ k : ℂ) * ((w.im : ℝ) ^ k : ℂ)

/-- The holomorphic integrand of `bergman_reproducing_pair_collapse`. -/
private def pairHol (k : ℕ) (g₁ g₂ : GL (Fin 2) ℝ) (z w : UpperHalfPlane) : ℂ :=
  ((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ)) *
    ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ)) *
    bergmanFactor1D k (g₁ • w) z * bergmanFactor1D k (g₂ • z) w * (((w.im : ℝ) ^ k : ℝ) : ℂ)

/-- The constant relating the two normalisations. -/
private def pairConst (k : ℕ) (g₁ g₂ : GL (Fin 2) ℝ) (z : UpperHalfPlane) : ℂ :=
  ((((g₁.det : ℝ) ^ ((k : ℝ) / 2) * (g₂.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((z.im : ℝ) ^ k : ℂ)) /
    (((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2))

private lemma conj_ofReal_zpow (x : ℝ) (n : ℤ) : conj ((x : ℂ) ^ n) = (x : ℂ) ^ n := by
  rw [map_zpow₀, Complex.conj_ofReal]

private lemma bergmanPairDiag1D_eq (k : ℕ) {g₁ g₂ : GL (Fin 2) ℝ} (hg₁ : 0 < (g₁.det : ℝ))
    (hg₂ : 0 < (g₂.det : ℝ)) (z w : UpperHalfPlane) :
    bergmanPairDiag1D k g₁ g₂ z w = pairConst k g₁ g₂ z * conj (pairHol k g₁ g₂ z w) := by
  have h1 : (((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2)) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg₁.ne')
  have h2 : (((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2)) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg₂.ne')
  simp only [bergmanPairDiag1D, pairConst, pairHol, map_mul, conj_ofReal_zpow, Complex.conj_ofReal,
    bergmanFactor1D_conj_symm]
  push_cast
  field_simp

/-- **Pair collapse in trace-integrand normalisation.** Integrating out the `σ`-partner variable
turns the twisted pair integrand into the diagonal Bergman integrand of `g₁ g₂`, consuming exactly
one factor `(k - 1) / (4π)`. -/
theorem bergmanPairDiag1D_collapse {k : ℕ} (hk : 3 ≤ k) (g₁ g₂ : GL (Fin 2) ℝ)
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) (z : UpperHalfPlane) :
    ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) *
        ∫ w : UpperHalfPlane, bergmanPairDiag1D k g₁ g₂ z w ∂(volume : Measure UpperHalfPlane) =
      bergmanDiag1D k (g₁ * g₂) z := by
  have hL := bergman_reproducing_pair_collapse hk g₁ g₂ hg₁ hg₂ z
  have hc : conj ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) = (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_sub, map_mul, map_one, map_ofNat, Complex.conj_ofReal]
  have h1 : (((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2)) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg₁.ne')
  have h2 : (((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2)) ≠ 0 :=
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg₂.ne')
  have hdet : ((g₁ * g₂).det : ℝ) = (g₁.det : ℝ) * (g₂.det : ℝ) := by
    rw [map_mul, Units.val_mul]
  simp_rw [bergmanPairDiag1D_eq k hg₁ hg₂ z]
  rw [integral_const_mul, integral_conj, ← mul_assoc, mul_comm _ (pairConst k g₁ g₂ z), mul_assoc,
    ← hc, ← map_mul]
  have hL' : ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) * ∫ w : UpperHalfPlane, pairHol k g₁ g₂ z w =
      (((g₁ * g₂).det : ℝ) : ℂ) ^ ((k : ℤ) / 2) *
        (UpperHalfPlane.denom (g₁ * g₂) z) ^ (-(k : ℤ)) *
        bergmanFactor1D k ((g₁ * g₂) • z) z := hL
  rw [hL', bergmanDiag1D, pairConst, hdet, Real.mul_rpow hg₁.le hg₂.le]
  simp only [map_mul, conj_ofReal_zpow, Complex.conj_ofReal, bergmanFactor1D_conj_symm,
    Complex.ofReal_mul, mul_zpow]
  field_simp

/-- The twisted pair integrand is integrable in the partner variable. -/
theorem integrable_bergmanPairDiag1D {k : ℕ} (hk : 3 ≤ k) (g₁ g₂ : GL (Fin 2) ℝ)
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) (z : UpperHalfPlane) :
    Integrable (fun w : UpperHalfPlane ↦ bergmanPairDiag1D k g₁ g₂ z w) volume := by
  have hL : ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) * ∫ w : UpperHalfPlane, pairHol k g₁ g₂ z w =
      (((g₁ * g₂).det : ℝ) : ℂ) ^ ((k : ℤ) / 2) *
        (UpperHalfPlane.denom (g₁ * g₂) z) ^ (-(k : ℤ)) *
        bergmanFactor1D k ((g₁ * g₂) • z) z := bergman_reproducing_pair_collapse hk g₁ g₂ hg₁ hg₂ z
  have hdetpos : 0 < ((g₁ * g₂).det : ℝ) := by
    rw [map_mul, Units.val_mul]; exact mul_pos hg₁ hg₂
  have hrhs : (((g₁ * g₂).det : ℝ) : ℂ) ^ ((k : ℤ) / 2) *
      (UpperHalfPlane.denom (g₁ * g₂) z) ^ (-(k : ℤ)) * bergmanFactor1D k ((g₁ * g₂) • z) z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hdetpos.ne'))
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ z)))
      (zpow_ne_zero _ (div_ne_zero (sub_conj_ne_zero _ _)
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)))
  have hHol : Integrable (fun w : UpperHalfPlane ↦ pairHol k g₁ g₂ z w) volume := by
    by_contra hni
    rw [integral_undef hni, mul_zero] at hL
    exact hrhs hL.symm
  have hconj : Integrable (fun w : UpperHalfPlane ↦ conj (pairHol k g₁ g₂ z w)) volume :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hHol
  exact (hconj.const_mul (pairConst k g₁ g₂ z)).congr
    (ae_of_all _ fun w ↦ (bergmanPairDiag1D_eq k hg₁ hg₂ z w).symm)

end Lib.HilbertGalois
