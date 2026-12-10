module

public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Petersson.ProperAction
import Lib.Speed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Elliptic archimedean evaluation, stabilizer finiteness, and `2^g` orientation bijection

Round-6 shared helper skeleton:
* `ellOrientSign`: archimedean orientation sign `±1` of an elliptic matrix at place `τ`.
* `integral_bergmanDiagArch_elliptic`: `L¹`-integrability and product evaluation
  `∏_τ ellOrbital1D k (ellOrientSign γ τ * ellAngle γ τ)` of `bergmanDiagArch k γ`.
* `finite_projGamma_elliptic_stabilizer`: finite projective stabilizer in `projGamma P 𝔫 c`.
* `finite_elliptic_orbits_support`: only finitely many elliptic `projGamma P 𝔫 c`-orbits have
  nonzero test-function value `φ(g_c⁻¹ γ g_c)`.
* `sum_elliptic_orbits_eq_gl2EllOrbitalTerm`: `T_γ`-equivariant double-coset bijection summing
  the `2^g` orientations over `c ∈ NarrowClassGroup F` to `gl2EllOrbitalTerm k 𝔫 φ c'`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Orientation sign `±1` of a totally imaginary elliptic matrix `γ ∈ GL₂(F)` at real place `τ`. -/
def ellOrientSign (γ : GL (Fin 2) F) (τ : InfinitePlace F) : ℝ :=
  if 0 < realEmb τ (γ.1 1 0) then 1 else -1

omit [NumberField F] in
lemma ell_det_pos {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) (τ : InfinitePlace F) :
    0 < realEmb τ (γ.det : F) := by
  nlinarith [hγ τ, sq_nonneg (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))]

lemma ell_one_zero_ne_zero {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) (τ : InfinitePlace F) :
    (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := fun h0 ↦ by
  set M := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ)
  have htr : M 0 0 + M 1 1 = realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) := by
    simp [M, toGLReal, Matrix.trace_fin_two]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = realEmb τ (γ.det : F) := by
    simp [M, toGLReal, Matrix.det_fin_two]
  have hsq : (M 0 0 - M 1 1) ^ 2 = (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))) ^ 2 -
      4 * realEmb τ (γ.det : F) := by rw [← htr, ← hdet, h0]; ring
  linarith [hγ τ, sq_nonneg (M 0 0 - M 1 1)]

private lemma gl2Real_conj_one_zero_sign {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    (τ : InfinitePlace F) (h : GL (Fin 2) ℝ) :
    0 < (h.det : ℝ) * (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
      ((h * toGLReal τ γ * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
  set M := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ)
  have hc0 : M 1 0 ≠ 0 := ell_one_zero_ne_zero hγ τ
  have hTD : (M 0 0 + M 1 1) ^ 2 < 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    simpa [M, toGLReal, Matrix.trace_fin_two, Matrix.det_fin_two] using hγ τ
  have huv : h.1 1 0 ≠ 0 ∨ h.1 1 1 ≠ 0 := by
    by_contra! h0
    exact h.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0.1, h0.2]; ring)
  have hpos_q : 0 < (2 * M 1 0 * h.1 1 1 + (M 0 0 - M 1 1) * h.1 1 0) ^ 2 +
      (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * (h.1 1 0) ^ 2 := by
    by_cases hu : h.1 1 0 = 0
    · rw [hu]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) (huv.resolve_left (not_not.mpr hu)))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) (sq_pos_of_ne_zero hu))
  have hinv : (h⁻¹ : GL (Fin 2) ℝ).1 = (h.det : ℝ)⁻¹ • h.1.adjugate := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_eq_inv]
  have hid : (h.det : ℝ) * M 1 0 *
      ((h * toGLReal τ γ * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      ((2 * M 1 0 * h.1 1 1 + (M 0 0 - M 1 1) * h.1 1 0) ^ 2 +
        (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * (h.1 1 0) ^ 2) / 4 := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, hinv, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [M]
    have hd : (h.1).det ≠ 0 := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using Units.ne_zero h.det
    simp only [Matrix.GeneralLinearGroup.val_det_apply]
    field_simp [hd]; ring
  rw [hid]; linarith

lemma ellOrientSign_conj {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    (s : GL (Fin 2) F) (τ : InfinitePlace F) :
    ellOrientSign (s⁻¹ * γ * s) τ = (if 0 < realEmb τ (s.det : F) then 1 else -1) * ellOrientSign γ τ := by
  have hsign := gl2Real_conj_one_zero_sign hγ τ (toGLReal τ s⁻¹)
  have hdet_eq : ((toGLReal τ s⁻¹).det : ℝ) = (realEmb τ (s.det : F))⁻¹ := by
    simp [toGLReal, map_inv, RingHom.map_det]
  have hc_eq : ((toGLReal τ s⁻¹ * toGLReal τ γ * (toGLReal τ s⁻¹)⁻¹ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0 = realEmb τ ((s⁻¹ * γ * s : GL (Fin 2) F).1 1 0) := by
    simp [← map_inv, ← map_mul, toGLReal]
  have hγ10 : (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = realEmb τ (γ.1 1 0) := rfl
  have hc0 : realEmb τ (γ.1 1 0) ≠ 0 := by
    simpa [toGLReal] using ell_one_zero_ne_zero hγ τ
  have hs0 : realEmb τ (s.det : F) ≠ 0 := (map_ne_zero (realEmb τ)).mpr s.det.ne_zero
  rw [hdet_eq, hc_eq, hγ10] at hsign
  have hiff : 0 < realEmb τ ((s⁻¹ * γ * s : GL (Fin 2) F).1 1 0) ↔
      0 < (realEmb τ (s.det : F))⁻¹ * realEmb τ (γ.1 1 0) :=
    ⟨fun hc ↦ pos_of_mul_pos_left hsign hc.le, fun hab ↦ pos_of_mul_pos_right hsign hab.le⟩
  dsimp only [ellOrientSign]
  by_cases ha : 0 < realEmb τ (s.det : F) <;> by_cases hb : 0 < realEmb τ (γ.1 1 0)
  · have hc' : 0 < realEmb τ ((s⁻¹ * γ * s : GL (Fin 2) F).1 1 0) :=
      hiff.mpr (mul_pos (inv_pos.mpr ha) hb)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc' h), ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hb h), one_mul]
  · have hlt := lt_of_le_of_ne (not_lt.mp hb) hc0
    have hc' : ¬ 0 < realEmb τ ((s⁻¹ * γ * s : GL (Fin 2) F).1 1 0) :=
      hiff.not.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr ha) hlt).not_gt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc'), ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb), one_mul]
  · have hlt := lt_of_le_of_ne (not_lt.mp ha) hs0
    have hc' : ¬ 0 < realEmb τ ((s⁻¹ * γ * s : GL (Fin 2) F).1 1 0) :=
      hiff.not.mpr (mul_neg_of_neg_of_pos (inv_lt_zero.mpr hlt) hb).not_gt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc'), ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
      ite_eq_left_iff.mpr (fun h ↦ absurd hb h), mul_one]
  · have hlt1 := lt_of_le_of_ne (not_lt.mp ha) hs0
    have hlt2 := lt_of_le_of_ne (not_lt.mp hb) hc0
    have hc' : 0 < realEmb τ ((s⁻¹ * γ * s : GL (Fin 2) F).1 1 0) :=
      hiff.mpr (mul_pos_of_neg_of_neg (inv_lt_zero.mpr hlt1) hlt2)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc' h), ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb), neg_mul_neg, one_mul]

def ellFixedPoint (γ : GL (Fin 2) F) (hγ : IsTotallyImaginaryElliptic γ) :
    HilbertHalfSpace F := fun τ ↦
  let M := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ)
  UpperHalfPlane.mk ⟨(M 0 0 - M 1 1) / (2 * M 1 0),
    Real.sqrt (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) / (2 * |M 1 0|)⟩ <| by
    have hTD : (M 0 0 + M 1 1) ^ 2 < 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
      simpa [M, toGLReal, Matrix.trace_fin_two, Matrix.det_fin_two] using hγ τ
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (mul_pos two_pos (abs_pos.mpr (ell_one_zero_ne_zero hγ τ)))

private lemma uhp_smul_eq_iff {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ)) (z : UpperHalfPlane) :
    M • z = z ↔ (M.1 1 0 : ℂ) * (z : ℂ) ^ 2 + ((M.1 1 1 - M.1 0 0 : ℝ) : ℂ) * (z : ℂ) - M.1 0 1 = 0 := by
  have hdz : UpperHalfPlane.denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
  rw [← UpperHalfPlane.coe_inj, UpperHalfPlane.coe_smul_of_det_pos hM, div_eq_iff hdz]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.ofReal_sub]
  constructor <;> intro h <;> linear_combination -h

lemma ellFixedPoint_smul {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) :
    γ • ellFixedPoint γ hγ = ellFixedPoint γ hγ := by
  funext τ; apply UpperHalfPlane.ext
  have hdet : 0 < ((toGLReal τ γ).det : ℝ) := toGLReal_det_pos (isTotallyImaginaryElliptic_mem_GL2Plus hγ) τ
  rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_inj, uhp_smul_eq_iff hdet]
  set M := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ); have hc := ell_one_zero_ne_zero hγ τ
  have hTD : (M 0 0 + M 1 1) ^ 2 < 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    simpa [M, toGLReal, Matrix.trace_fin_two, Matrix.det_fin_two] using hγ τ
  have hdisc : 0 ≤ 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2 := by linarith
  dsimp only [M] at hdisc
  apply Complex.ext
  · simp only [ellFixedPoint, UpperHalfPlane.coe_mk, Complex.zero_re, Complex.sub_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [sq, Complex.mul_re, ← sq, ← sq]
    simp only [div_pow, mul_pow, Real.sq_sqrt hdisc, sq_abs]
    dsimp only [M]; field_simp [hc]; ring
  · simp only [ellFixedPoint, UpperHalfPlane.coe_mk, Complex.zero_im, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    dsimp only [M]; rw [sq, Complex.mul_im]; field_simp [hc, abs_ne_zero.mpr hc]; ring

lemma ellFixedPoint_unique {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    {z : HilbertHalfSpace F} (hz : γ • z = z) : z = ellFixedPoint γ hγ := by
  funext τ
  have hdet : 0 < ((toGLReal τ γ).det : ℝ) := toGLReal_det_pos (isTotallyImaginaryElliptic_mem_GL2Plus hγ) τ
  have hzτ : toGLReal τ γ • z τ = z τ := congrFun hz τ
  have hz0τ : toGLReal τ γ • ellFixedPoint γ hγ τ = ellFixedPoint γ hγ τ :=
    congrFun (ellFixedPoint_smul hγ) τ
  rw [uhp_smul_eq_iff hdet] at hzτ hz0τ
  set M := (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ)
  have hsub : ((M 1 0 : ℂ) * ((z τ : ℂ) + (ellFixedPoint γ hγ τ : ℂ)) + ((M 1 1 - M 0 0 : ℝ) : ℂ)) *
      ((z τ : ℂ) - (ellFixedPoint γ hγ τ : ℂ)) = 0 := by linear_combination hzτ - hz0τ
  have hne : (M 1 0 : ℂ) * ((z τ : ℂ) + (ellFixedPoint γ hγ τ : ℂ)) + ((M 1 1 - M 0 0 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, UpperHalfPlane.coe_im] at him
    exact absurd (mul_eq_zero.mp him) (not_or.mpr ⟨ell_one_zero_ne_zero hγ τ,
      (add_pos (z τ).im_pos (ellFixedPoint γ hγ τ).im_pos).ne'⟩)
  exact UpperHalfPlane.coe_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne))

private lemma automorphy_factor_1D_mul (k : ℕ) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) (z : UpperHalfPlane) :
    ((((g₁ * g₂).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom (g₁ * g₂) z) ^ (-(k : ℤ)) =
      (((((g₁.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g₁ ((g₂ • z : UpperHalfPlane) : ℂ)) ^ (-(k : ℤ))) *
        ((((g₂.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ)))) := by
  have hdz : UpperHalfPlane.denom g₂ z ≠ 0 := UpperHalfPlane.denom_ne_zero g₂ z
  have hden : UpperHalfPlane.denom (g₁ * g₂) z =
      UpperHalfPlane.denom g₁ ((g₂ • z : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom g₂ z := by
    rw [UpperHalfPlane.denom, UpperHalfPlane.denom, UpperHalfPlane.denom,
      UpperHalfPlane.coe_smul_of_det_pos hg₂]
    field_simp [hdz]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hden, mul_zpow]
  have hdet : (((g₁ * g₂).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) =
      (g₁.det : ℝ) ^ ((k : ℝ) / 2) * (g₂.det : ℝ) ^ ((k : ℝ) / 2) := by
    rw [map_mul, Units.val_mul, Real.mul_rpow hg₁.le hg₂.le]
  rw [hdet, Complex.ofReal_mul]; ring

/-- Archimedean evaluation of `bergmanDiagArch k γ` on `ℍ^F` for totally imaginary elliptic `γ`. -/
theorem integral_bergmanDiagArch_elliptic {k : ℕ} (hk : 3 ≤ k)
    {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) :
    Integrable (bergmanDiagArch k γ) volume ∧
      ∫ z : HilbertHalfSpace F, bergmanDiagArch k γ z ∂volume =
        ∏ τ : InfinitePlace F, ellOrbital1D k (ellOrientSign γ τ * ellAngle γ τ) := by
  let J1 (g : GL (Fin 2) ℝ) (z : UpperHalfPlane) : ℂ :=
    ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g z) ^ (-(k : ℤ)))
  let f1D (τ : InfinitePlace F) (z : UpperHalfPlane) : ℂ :=
    ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
      bergmanFactor1D k z (toGLReal τ γ • z) * conj (J1 (toGLReal τ γ) z) * ((z.im : ℝ) ^ k : ℂ)
  have hdet_pos : ∀ τ, 0 < ((toGLReal τ γ).det : ℝ) := toGLReal_det_pos (isTotallyImaginaryElliptic_mem_GL2Plus hγ)
  have hdet_eq : ∀ τ, ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : F) := fun τ ↦ by simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_eq τ ▸ hdet_pos τ
  have hdet_prod : detNormFactor (k : ℤ) γ =
      ∏ τ : InfinitePlace F, ((((toGLReal τ γ).det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [detNormFactor, Int.cast_natCast, abs_of_pos hnorm_pos, ← prod_realEmb_eq_norm]
    simp_rw [← hdet_eq]; rw [prod_rpow_eq _ _ (fun τ _ ↦ (hdet_pos τ).le) _, Complex.ofReal_prod]
  have hfac : ∀ z : HilbertHalfSpace F, bergmanDiagArch k γ z = ∏ τ : InfinitePlace F, f1D τ (z τ) := fun z ↦ by
    simp only [bergmanDiagArch, bergmanKernel, automorphyFactor, prodIm, hdet_prod,
      HilbertModularForms.smul_apply, map_mul, map_prod, Complex.ofReal_prod,
      Finset.prod_mul_distrib, Finset.prod_pow, f1D, J1]
    rw [show ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) ^ Fintype.card (InfinitePlace F) =
        ∏ _τ : InfinitePlace F, ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) by
      rw [Finset.prod_const, Finset.card_univ]; congr 1; push_cast; rfl]
  have h1D : ∀ τ : InfinitePlace F, Integrable (f1D τ) volume ∧
      ∫ z : UpperHalfPlane, f1D τ z ∂volume = ellOrbital1D k (ellOrientSign γ τ * ellAngle γ τ) := by
    intro τ
    obtain ⟨hsin, h, s, hdet_h, hs_or, hconj⟩ := exists_conj_rotGL2_of_isTotallyImaginaryElliptic hγ τ
    let r : ℝ := Real.sqrt (realEmb τ (γ.det : F))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (ell_det_pos hγ τ)
    have hs_eq : s = ellOrientSign γ τ := by
      have hsign := gl2Real_conj_one_zero_sign hγ τ h
      have hsin_pos : 0 < Real.sin (ellAngle γ τ) := by
        have hnn : 0 ≤ Real.sin (ellAngle γ τ) := by rw [ellAngle, Real.sin_arccos]; exact Real.sqrt_nonneg _
        exact lt_of_le_of_ne hnn hsin.symm
      have h10 : ((h * toGLReal τ γ * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
          r * (s * Real.sin (ellAngle γ τ)) := by
        rw [hconj]
        simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, rotGL2,
          Matrix.GeneralLinearGroup.val_mk'', Units.val_mk0]
        rcases hs_or with rfl | rfl <;> simp [Real.sin_neg, r]
      rw [h10] at hsign
      dsimp only [ellOrientSign]
      change _ = if 0 < (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 then 1 else -1
      by_cases h10p : 0 < (toGLReal τ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h10p h]
        rcases hs_or with rfl | rfl; · rfl
        exfalso; have := mul_pos (mul_pos hdet_h h10p) (mul_pos hr_pos hsin_pos); linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10p]
        rcases hs_or with rfl | rfl; swap; · rfl
        exfalso; have h10n := lt_of_le_of_ne (not_lt.mp h10p) (ell_one_zero_ne_zero hγ τ)
        have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdet_h h10n) (mul_pos hr_pos hsin_pos); linarith
    let R : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 r hr_pos.ne') *
      rotGL2 (s * ellAngle γ τ)
    have hR_det : 0 < (R.det : ℝ) := by
      simp [R, rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]; positivity
    have hM_mul : h * toGLReal τ γ = R * h := by dsimp only [R]; rw [← hconj]; group
    have hR_smul : ∀ u : UpperHalfPlane, R • u = rotGL2 (s * ellAngle γ τ) • u := fun u ↦ by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hR_det, UpperHalfPlane.coe_smul_of_det_pos (by
        simp [rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq] : 0 < ((rotGL2 (s * ellAngle γ τ)).det : ℝ))]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, R, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul, Units.val_mk0]
      have hdz : UpperHalfPlane.denom (rotGL2 (s * ellAngle γ τ)) u ≠ 0 := UpperHalfPlane.denom_ne_zero _ u
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', hdz]
    have hJR : ∀ u : UpperHalfPlane,
        J1 R u = (UpperHalfPlane.denom (rotGL2 (s * ellAngle γ τ)) u) ^ (-(k : ℤ)) := fun u ↦ by
      have hrdet : (R.det : ℝ) = r ^ 2 := by
        simp [R, rotGL2, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
      have hden : UpperHalfPlane.denom R u = (r : ℂ) * UpperHalfPlane.denom (rotGL2 (s * ellAngle γ τ)) u := by
        simp [R, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_mul]; ring
      have hrpow : (((R.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (r : ℂ) ^ k := by
        rw [hrdet, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat,
          mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast, Complex.ofReal_pow]
      dsimp only [J1]; rw [hrpow, hden, mul_zpow, zpow_neg, zpow_natCast, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr_pos.ne')), one_mul, zpow_neg, zpow_natCast]
    have hJh : ∀ z : UpperHalfPlane,
        J1 h z * conj (J1 h z) * ((z.im : ℝ) ^ k : ℂ) = (((h • z).im : ℝ) ^ k : ℂ) := fun z ↦ by
      have him : (h • z).im = (h.det : ℝ) * z.im / Complex.normSq (UpperHalfPlane.denom h z) := by
        rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_h]
      have hJ : J1 h z * conj (J1 h z) =
          (((h.det : ℝ) ^ k / (Complex.normSq (UpperHalfPlane.denom h z)) ^ k : ℝ) : ℂ) := by
        dsimp only [J1]; rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
          ← Real.rpow_add hdet_h, add_halves, Real.rpow_natCast, map_zpow₀, zpow_neg, zpow_natCast,
          zpow_neg, zpow_natCast, ← mul_inv, ← mul_pow, Complex.mul_conj]
        push_cast; rw [div_eq_mul_inv]
      rw [hJ, show ((z.im : ℝ) : ℂ) ^ k = ((z.im ^ k : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, him, ← Complex.ofReal_pow]; congr 1; ring
    have hf1D_eq : ∀ z : UpperHalfPlane, f1D τ z =
        ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
          (bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle γ τ) • (h • z)) *
            conj ((UpperHalfPlane.denom (rotGL2 (s * ellAngle γ τ)) ((h • z : UpperHalfPlane) : ℂ)) ^ (-(k : ℤ))) *
            (((h • z).im : ℝ) ^ k : ℂ)) := fun z ↦ by
      have hsm := bergmanFactor1D_smul k hdet_h z (toGLReal τ γ • z)
      have hhm : h • (toGLReal τ γ • z) = rotGL2 (s * ellAngle γ τ) • (h • z) := by
        rw [← mul_smul, hM_mul, mul_smul, hR_smul]
      have hJ_coc : J1 h (toGLReal τ γ • z) * J1 (toGLReal τ γ) z = J1 R (h • z) * J1 h z := by
        rw [← automorphy_factor_1D_mul k hdet_h (hdet_pos τ) z, hM_mul, automorphy_factor_1D_mul k hR_det hdet_h z]
      dsimp only [f1D]; rw [← hsm, hhm]
      calc ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
            (bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle γ τ) • (h • z)) *
              J1 h z * conj (J1 h (toGLReal τ γ • z))) *
            conj (J1 (toGLReal τ γ) z) * ((z.im : ℝ) ^ k : ℂ)
          = ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
              bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle γ τ) • (h • z)) *
              conj (J1 h (toGLReal τ γ • z) * J1 (toGLReal τ γ) z) * (J1 h z * ((z.im : ℝ) ^ k : ℂ)) := by
            simp only [map_mul]; ring
        _ = ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
              bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle γ τ) • (h • z)) *
              conj (J1 R (h • z) * J1 h z) * (J1 h z * ((z.im : ℝ) ^ k : ℂ)) := by rw [hJ_coc]
        _ = ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
              (bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle γ τ) • (h • z)) *
                conj (J1 R (h • z)) * (J1 h z * conj (J1 h z) * ((z.im : ℝ) ^ k : ℂ))) := by
            simp only [map_mul]; ring
        _ = _ := by rw [hJR (h • z), hJh z]
    have hsin_s : Real.sin (s * ellAngle γ τ) ≠ 0 := by rcases hs_or with rfl | rfl <;> simpa [Real.sin_neg] using hsin
    have hint_comp := ((measurePreserving_smul h volume).integrable_comp_emb
      (measurableEmbedding_const_smul h)).mpr (integrable_ellOrbital1D_integrand hk hsin_s)
    have hf1D_fun : f1D τ = fun z ↦ ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) *
        (bergmanFactor1D k (h • z) (rotGL2 (s * ellAngle γ τ) • (h • z)) *
          conj ((UpperHalfPlane.denom (rotGL2 (s * ellAngle γ τ)) ((h • z : UpperHalfPlane) : ℂ)) ^ (-(k : ℤ))) *
          (((h • z).im : ℝ) ^ k : ℂ)) := funext hf1D_eq
    refine ⟨hf1D_fun ▸ hint_comp.const_mul _, ?_⟩
    rw [hf1D_fun, integral_const_mul,
      (measurePreserving_smul h volume).integral_comp (measurableEmbedding_const_smul h)
        (fun z : UpperHalfPlane ↦ bergmanFactor1D k z (rotGL2 (s * ellAngle γ τ) • z) *
          conj ((UpperHalfPlane.denom (rotGL2 (s * ellAngle γ τ)) z) ^ (-(k : ℤ))) * ((z.im : ℝ) ^ k : ℂ)),
      ← hs_eq]; rfl
  have hprod_int : Integrable (fun z : HilbertHalfSpace F ↦ ∏ τ : InfinitePlace F, f1D τ (z τ)) volume :=
    Integrable.fintype_prod fun τ ↦ (h1D τ).1
  have hfun : bergmanDiagArch k γ = fun z : HilbertHalfSpace F ↦ ∏ τ : InfinitePlace F, f1D τ (z τ) := funext hfac
  refine ⟨hfun ▸ hprod_int, ?_⟩
  rw [hfun, integral_fintype_prod_volume_eq_prod (f := f1D)]
  exact Finset.prod_congr rfl fun τ _ ↦ (h1D τ).2

open scoped Pointwise in
/-- Every totally imaginary elliptic element has finite projective stabilizer in `projGamma P 𝔫 c`. -/
theorem finite_projGamma_elliptic_stabilizer (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (y : GL2PlusQuot 𝔫) (hy : IsTotallyImaginaryElliptic y.out.1) :
    Finite (MulAction.stabilizer (projGamma P 𝔫 c) y) := by
  let z₀ := ellFixedPoint y.out.1 hy
  have hfix : ∀ s ∈ MulAction.stabilizer (projGamma P 𝔫 c) y, s • z₀ = z₀ := fun s hs ↦ by
    induction s using QuotientGroup.induction_on with
    | H δ =>
      have hy_eq : (QuotientGroup.mk δ : projGamma P 𝔫 c) • y = y := hs
      rw [← QuotientGroup.out_eq' y] at hy_eq
      have hy_eq' : QuotientGroup.mk (⟨δ.1 * y.out.1 * δ.1⁻¹, by
          rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
          exact mem_GL2Plus_iff.mp y.out.2⟩ : GL2Plus F) = QuotientGroup.mk y.out := hy_eq
      obtain ⟨⟨a, ha⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hy_eq'.symm)
      have hconj_eq : δ.1 * y.out.1 * δ.1⁻¹ = y.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
        have h1 : y.out.1⁻¹ * (δ.1 * y.out.1 * δ.1⁻¹) = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
        rw [← h1, mul_inv_cancel_left]
      have hcent : Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ Subgroup.center (GL (Fin 2) F) :=
        Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
          simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
      exact ellFixedPoint_unique hy <| by
        calc y.out.1 • (δ.1 • z₀)
            = (y.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) a) • (δ.1 • z₀) := by
              rw [mul_smul, smul_eq_self_of_mem_center hcent]
          _ = (δ.1 * y.out.1 * δ.1⁻¹) • (δ.1 • z₀) := by rw [hconj_eq]
          _ = δ.1 • (y.out.1 • z₀) := by simp [mul_smul]
          _ = δ.1 • z₀ := by rw [ellFixedPoint_smul]
  let Γ := PGammaAt (K1 𝔫) (componentRep P c)
  let _ : TopologicalSpace Γ := ⊥; have _ : DiscreteTopology Γ := ⟨rfl⟩
  have _ : ProperSMul Γ (HilbertHalfSpace F) :=
    properSMul_PGammaAt_of_isCompact (isCompact_level1 F 𝔫.1) (componentRep P c)
  have h_fin : ({q : Γ | (q • ({z₀} : Set (HilbertHalfSpace F)) ∩ {z₀}).Nonempty}).Finite :=
    (ProperSMul.isCompact_setOfPred_inter_nonempty isCompact_singleton isCompact_singleton).finite_of_discrete
  have _ : Finite {q : Γ | (q • ({z₀} : Set (HilbertHalfSpace F)) ∩ {z₀}).Nonempty} := h_fin.to_subtype
  let e := projGammaEquivPGammaAt P 𝔫 c
  refine Finite.of_injective
    (fun s : MulAction.stabilizer (projGamma P 𝔫 c) y ↦
      (⟨e s.1, z₀, ⟨z₀, rfl, (projGammaEquivPGammaAt_smul P 𝔫 c s.1 z₀).trans (hfix s.1 s.2)⟩, rfl⟩ :
        {q : Γ | (q • ({z₀} : Set (HilbertHalfSpace F)) ∩ {z₀}).Nonempty}))
    fun s₁ s₂ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))


end Lib.HilbertGalois
