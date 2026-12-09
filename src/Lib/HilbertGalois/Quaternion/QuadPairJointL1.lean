module

public import Lib.HilbertGalois.Quaternion.QuadPairCollapse1D
public import Lib.HilbertGalois.Quaternion.QuadPairJointL1Base
import Mathlib.Tactic.Lemma

/-!
# Joint integrability and Fubini for the twisted pair integrand (`k ≥ 3`)

* `norm_bergmanPairDiag1D`: `‖bergmanPairDiag1D k g₁ g₂ z w‖ = a(z, g₁ w)^k a(w, g₂ z)^k`.
* `integrable_bergmanPairDiag1D_prod`: the twisted pair integrand is integrable on `ℍ × ℍ` when
  `g₁ g₂` is elliptic, for every `k ≥ 3`.
* `integral_bergmanPairDiag1D_prod`: integrating over `ℍ × ℍ` gives the integral of the diagonal
  Bergman integrand of `g₁ g₂`, consuming one factor `(k - 1) / (4π)`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped ComplexConjugate

namespace Lib.HilbertGalois

private lemma pair_alg_aux (Bz Bw D1 N1 D2 N2 Zr Wr Zk Wk : ℝ) (hZ : Zr * Zr = Zk)
    (hW : Wr * Wr = Wk) :
    Bz * Bw * (D1 * N1) * (D2 * N2) * Zk * Wk =
      (Bz * Zr * (D1 * Wr * N1)) * (Bw * Wr * (D2 * Zr * N2)) := by
  subst hZ hW; ring

private lemma rpow_half_mul_self_aux (k : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ((k : ℝ) / 2) * x ^ ((k : ℝ) / 2) = x ^ k := by
  rw [← Real.rpow_add hx, add_halves, Real.rpow_natCast]

/-- The norm of the twisted pair integrand is the invariant majorant. -/
theorem norm_bergmanPairDiag1D (k : ℕ) {g₁ g₂ : GL (Fin 2) ℝ} (hg₁ : 0 < (g₁.det : ℝ))
    (hg₂ : 0 < (g₂.det : ℝ)) (z w : UpperHalfPlane) :
    ‖bergmanPairDiag1D k g₁ g₂ z w‖ = hypPairMajorant k g₁ g₂ (z, w) := by
  have hn1 : ‖conj ((((g₁.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ)))‖ =
      (g₁.det : ℝ) ^ ((k : ℝ) / 2) * ‖UpperHalfPlane.denom g₁ w‖ ^ (-(k : ℤ)) := by
    rw [Complex.norm_conj, norm_mul, Complex.norm_real, norm_zpow,
      Real.norm_of_nonneg (Real.rpow_nonneg hg₁.le _)]
  have hn2 : ‖conj ((((g₂.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ)))‖ =
      (g₂.det : ℝ) ^ ((k : ℝ) / 2) * ‖UpperHalfPlane.denom g₂ z‖ ^ (-(k : ℤ)) := by
    rw [Complex.norm_conj, norm_mul, Complex.norm_real, norm_zpow,
      Real.norm_of_nonneg (Real.rpow_nonneg hg₂.le _)]
  have hnz : ‖((z.im : ℝ) ^ k : ℂ)‖ = z.im ^ k := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
  have hnw : ‖((w.im : ℝ) ^ k : ℂ)‖ = w.im ^ k := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg w.im_pos.le]
  rw [bergmanPairDiag1D, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hn1, hn2, hnz, hnw,
    hypPairMajorant, hypCoshInv_pow, hypCoshInv_pow, im_smul_rpow_half k hg₁ w,
    im_smul_rpow_half k hg₂ z]
  exact pair_alg_aux _ _ _ _ _ _ _ _ _ _ (rpow_half_mul_self_aux k z.im_pos)
    (rpow_half_mul_self_aux k w.im_pos)

theorem continuous_bergmanPairDiag1D (k : ℕ) (g₁ g₂ : GL (Fin 2) ℝ) :
    Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦ bergmanPairDiag1D k g₁ g₂ q.1 q.2 := by
  have hz : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦ (q.1 : ℂ) :=
    UpperHalfPlane.continuous_coe.comp continuous_fst
  have hw : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦ (q.2 : ℂ) :=
    UpperHalfPlane.continuous_coe.comp continuous_snd
  have hgw : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      ((g₁ • q.2 : UpperHalfPlane) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp ((continuous_const_smul g₁).comp continuous_snd)
  have hgz : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      ((g₂ • q.1 : UpperHalfPlane) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp ((continuous_const_smul g₂).comp continuous_fst)
  have hb1 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      bergmanFactor1D k q.1 (g₁ • q.2) :=
    Continuous.zpow₀ ((hz.sub (Complex.continuous_conj.comp hgw)).div_const _) _
      fun q ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero _ _)
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hb2 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      bergmanFactor1D k q.2 (g₂ • q.1) :=
    Continuous.zpow₀ ((hw.sub (Complex.continuous_conj.comp hgz)).div_const _) _
      fun q ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero _ _)
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hd1 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      (UpperHalfPlane.denom g₁ q.2) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul hw).add continuous_const) _
      fun q ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have hd2 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦
      (UpperHalfPlane.denom g₂ q.1) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul hz).add continuous_const) _
      fun q ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have hi1 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦ ((q.1.im : ℝ) ^ k : ℂ) :=
    (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp continuous_fst)).pow k
  have hi2 : Continuous fun q : UpperHalfPlane × UpperHalfPlane ↦ ((q.2.im : ℝ) ^ k : ℂ) :=
    (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp continuous_snd)).pow k
  unfold bergmanPairDiag1D
  exact ((((hb1.mul hb2).mul (Complex.continuous_conj.comp (continuous_const.mul hd1))).mul
    (Complex.continuous_conj.comp (continuous_const.mul hd2))).mul hi1).mul hi2

/-- **Joint integrability of the twisted pair integrand** on `ℍ × ℍ` for every `k ≥ 3`, when
`g₁ g₂` is elliptic (in the form `a(z, g₁ g₂ z) ≤ C a(z, p)²`). -/
theorem integrable_bergmanPairDiag1D_prod {k : ℕ} (hk : 3 ≤ k) (g₁ g₂ : GL (Fin 2) ℝ)
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) {p : UpperHalfPlane} {C : ℝ} (hC : 0 ≤ C)
    (hell : ∀ z : UpperHalfPlane, hypCoshInv z ((g₁ * g₂) • z) ≤ C * hypCoshInv z p ^ 2) :
    Integrable (fun q : UpperHalfPlane × UpperHalfPlane ↦ bergmanPairDiag1D k g₁ g₂ q.1 q.2)
      (volume.prod volume) :=
  (integrable_hypPairMajorant hk g₁ g₂ hg₁ hC hell).mono'
    (continuous_bergmanPairDiag1D k g₁ g₂).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ (norm_bergmanPairDiag1D k hg₁ hg₂ q.1 q.2).le)

/-- **Fubini + pair collapse**: the integral of the twisted pair integrand over `ℍ × ℍ` is the
integral of the diagonal Bergman integrand of `g₁ g₂`, up to one factor `(k - 1) / (4π)`. -/
theorem integral_bergmanPairDiag1D_prod {k : ℕ} (hk : 3 ≤ k) (g₁ g₂ : GL (Fin 2) ℝ)
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ))
    (hint : Integrable (fun q : UpperHalfPlane × UpperHalfPlane ↦
      bergmanPairDiag1D k g₁ g₂ q.1 q.2) (volume.prod volume)) :
    ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) *
        ∫ q : UpperHalfPlane × UpperHalfPlane, bergmanPairDiag1D k g₁ g₂ q.1 q.2
          ∂(volume.prod volume) =
      ∫ z : UpperHalfPlane, bergmanDiag1D k (g₁ * g₂) z := by
  rw [integral_prod _ hint, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    bergmanPairDiag1D_collapse hk g₁ g₂ hg₁ hg₂ z)

end Lib.HilbertGalois
