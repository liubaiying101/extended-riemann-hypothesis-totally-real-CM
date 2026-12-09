module

public import Lib.HilbertGalois.Quaternion.GL2CharProj
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Lib.HilbertGalois.Quaternion.BergmanKernel1D
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.BergmanPoincareCusp
import Lib.HilbertGalois.Quaternion.GL2EllipticUnfolding
import Lib.HilbertGalois.Quaternion.GL2HyperbolicVanishing
import Lib.HilbertGalois.Quaternion.GL2MixedVanishing
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Petersson.Integrability
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Twisted Bergman trace formula for totally real quadratic extensions `F₀ = F(√d) / F` (`[F : ℚ] ≥ 2`)

Establishes the `U_{v₀}²` central/parabolic vanishing criterion
(`SupportedOnTrUnitDetPos`), the 1D Bergman reproducing pair collapse (`{w, σ w} → τ`), and the
ordinary `GL₂/F` Bergman trace formula for `SupportedOnTrUnitDetPos` test functions.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Support predicate `v₀(tr g) = 0 ∧ 2 ≤ v₀(det g)` (satisfied by `U_{v₀}^n` for all `n ≥ 2` and
any convolution away from `v₀`), killing all central and parabolic orbits for ALL primes `ℓ`. -/
def SupportedOnTrUnitDetPos {K : Type} [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 K)) (φ : GL (Fin 2) (New.𝔸f K) → ℂ) : Prop :=
  ∀ g : GL (Fin 2) (New.𝔸f K), φ g ≠ 0 →
    2 ≤ detOrdAt v₀ g ∧
    Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.𝔸f K)) 0 0 v₀ +
      (g : Matrix (Fin 2) (Fin 2) (New.𝔸f K)) 1 1 v₀) = 1

/-- Twisted convolution operator `quadSigmaAction F d ∘ gl2ConvOp (K1 (quadExtLevel F d 𝔫)) φ₀`. -/
def quadTwistedConvLin (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀) :
    AdelicFn (quadExtField F d) →ₗ[ℂ] AdelicFn (quadExtField F d) :=
  (quadSigmaAction F d).comp (gl2ConvLin (K1 (quadExtLevel F d 𝔫)) hφ₀)

/-- **1D Bergman reproducing pair collapse**: integrating out the `σ`-conjugate variable `w`
collapses the twisted Bergman kernel pair `{w, σ w}` to the ordinary 1D Bergman kernel of
`δ = g₁ * g₂`. -/
theorem bergman_reproducing_pair_collapse {k : ℕ} (hk : 3 ≤ k)
    (g₁ g₂ : GL (Fin 2) ℝ) (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ))
    (z : UpperHalfPlane) :
    ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) *
      ∫ w : UpperHalfPlane,
        ((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ)) *
        ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ)) *
        bergmanFactor1D k (g₁ • w) z * bergmanFactor1D k (g₂ • z) w *
        (((w.im : ℝ) ^ k : ℝ) : ℂ) ∂(volume : Measure UpperHalfPlane) =
      (((g₁ * g₂).det : ℝ) : ℂ) ^ ((k : ℤ) / 2) *
        (UpperHalfPlane.denom (g₁ * g₂) z) ^ (-(k : ℤ)) *
        bergmanFactor1D k ((g₁ * g₂) • z) z := by
  let φ : UpperHalfPlane → ℂ := fun w ↦ (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ)) * bergmanFactor1D k (g₁ • w) z
  let C : ℂ := ((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) *
    (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ))
  let a₁ : ℂ := (g₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 0; let b₁ : ℂ := (g₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let c₁ : ℂ := (g₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 0; let d₁ : ℂ := (g₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  let lin : ℂ → ℂ := fun w ↦ (a₁ * w + b₁ - conj (z : ℂ) * (c₁ * w + d₁)) / (2 * Complex.I)
  have hlin_prod (w : ℂ) (hw : 0 < w.im) :
      (c₁ * w + d₁) * ((((g₁ • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) - conj (z : ℂ)) / (2 * Complex.I)) = lin w := by
    have hdz : c₁ * w + d₁ ≠ 0 := by simpa [UpperHalfPlane.denom, c₁, d₁] using UpperHalfPlane.denom_ne_zero g₁ ⟨w, hw⟩
    rw [show ((g₁ • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = (a₁ * w + b₁) / (c₁ * w + d₁) from
      by rw [UpperHalfPlane.coe_smul_of_det_pos hg₁]; rfl]
    dsimp only [lin]; field_simp [hdz, Complex.I_ne_zero]
  have hhol : DifferentiableOn ℂ (fun w : ℂ ↦ φ (UpperHalfPlane.ofComplex w)) {w : ℂ | 0 < w.im} := by
    have hdiff : Differentiable ℂ lin :=
      ((((differentiable_const a₁).mul differentiable_id).add (differentiable_const b₁)).sub
        ((differentiable_const _).mul (((differentiable_const c₁).mul differentiable_id).add
          (differentiable_const d₁)))).div_const _
    refine (hdiff.differentiableOn.zpow (m := -(k : ℤ)) (Or.inl fun w (hw : 0 < w.im) ↦ ?_)).congr fun w (hw : 0 < w.im) ↦ ?_
    · have hdz : c₁ * w + d₁ ≠ 0 := by simpa [UpperHalfPlane.denom, c₁, d₁] using UpperHalfPlane.denom_ne_zero g₁ ⟨w, hw⟩
      rw [← hlin_prod w hw]
      exact mul_ne_zero hdz (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      change (c₁ * w + d₁) ^ (-(k : ℤ)) * _ ^ (-(k : ℤ)) = _; rw [← mul_zpow, hlin_prod w hw]
  have hbdd : ∀ w : UpperHalfPlane,
      (w.im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ (g₁.det : ℝ) ^ (-((k : ℝ) / 2)) * (z.im) ^ (-((k : ℝ) / 2)) := fun w ↦ by
    have hsq : ‖UpperHalfPlane.denom g₁ w‖ ^ 2 = (g₁.det : ℝ) * w.im / (g₁ • w).im := by
      rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg₁, Complex.normSq_eq_norm_sq,
        div_div_cancel₀ (mul_pos hg₁ w.im_pos).ne']
    have hdn_pow : ‖UpperHalfPlane.denom g₁ w‖ ^ (-(k : ℤ)) =
        (g₁.det : ℝ) ^ (-((k : ℝ) / 2)) * (g₁ • w).im ^ ((k : ℝ) / 2) * w.im ^ (-((k : ℝ) / 2)) := by
      rw [← Real.rpow_intCast ‖UpperHalfPlane.denom g₁ w‖ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast,
        show -(k : ℝ) = 2 * (-((k : ℝ) / 2)) by ring,
        Real.rpow_mul (norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero g₁ w)).le, Real.rpow_two, hsq,
        Real.div_rpow (mul_pos hg₁ w.im_pos).le (g₁ • w).im_pos.le, Real.mul_rpow hg₁.le w.im_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg (g₁ • w).im_pos.le, neg_neg]; ring
    have hnorm_sq : 4 * (g₁ • w).im * z.im ≤ ‖((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)‖ ^ 2 := by
      have h1 : (((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)).im ^ 2 ≤ ‖((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)).re]
      rw [show (((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)).im = (g₁ • w).im + z.im by simp [UpperHalfPlane.coe_im]] at h1
      nlinarith [sq_nonneg ((g₁ • w).im - z.im)]
    have hbf_le : (g₁ • w).im ^ ((k : ℝ) / 2) * ‖bergmanFactor1D k (g₁ • w) z‖ ≤ z.im ^ (-((k : ℝ) / 2)) := by
      have hbf_norm : ‖bergmanFactor1D k (g₁ • w) z‖ =
          (‖((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)‖ ^ 2 / 4) ^ (-((k : ℝ) / 2)) := by
        simp only [bergmanFactor1D, norm_zpow, norm_div, norm_mul, norm_ofNat, Complex.norm_I, mul_one]
        rw [← Real.rpow_intCast _ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast,
          show -(k : ℝ) = 2 * (-((k : ℝ) / 2)) by ring, Real.rpow_mul (by positivity),
          Real.rpow_two, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hrpow_le : (‖((g₁ • w : UpperHalfPlane) : ℂ) - conj (z : ℂ)‖ ^ 2 / 4) ^ (-((k : ℝ) / 2)) ≤
          (g₁ • w).im ^ (-((k : ℝ) / 2)) * z.im ^ (-((k : ℝ) / 2)) := by
        rw [← Real.mul_rpow (g₁ • w).im_pos.le z.im_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos (g₁ • w).im_pos z.im_pos) (by linarith) (neg_nonpos.mpr (by positivity))
      rw [hbf_norm]
      calc (g₁ • w).im ^ ((k : ℝ) / 2) * _ ≤ (g₁ • w).im ^ ((k : ℝ) / 2) *
            ((g₁ • w).im ^ (-((k : ℝ) / 2)) * z.im ^ (-((k : ℝ) / 2))) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = z.im ^ (-((k : ℝ) / 2)) := by rw [← mul_assoc, ← Real.rpow_add (g₁ • w).im_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [show ‖φ w‖ = ‖UpperHalfPlane.denom g₁ w‖ ^ (-(k : ℤ)) * ‖bergmanFactor1D k (g₁ • w) z‖ by simp only [φ, norm_mul, norm_zpow], hdn_pow,
      show w.im ^ ((k : ℝ) / 2) * ((g₁.det : ℝ) ^ (-((k : ℝ) / 2)) * (g₁ • w).im ^ ((k : ℝ) / 2) *
          w.im ^ (-((k : ℝ) / 2)) * ‖bergmanFactor1D k (g₁ • w) z‖) =
        (w.im ^ ((k : ℝ) / 2) * w.im ^ (-((k : ℝ) / 2))) * ((g₁.det : ℝ) ^ (-((k : ℝ) / 2)) *
          ((g₁ • w).im ^ ((k : ℝ) / 2) * ‖bergmanFactor1D k (g₁ • w) z‖)) by ring,
      show w.im ^ ((k : ℝ) / 2) * w.im ^ (-((k : ℝ) / 2)) = 1 by rw [← Real.rpow_add w.im_pos, add_neg_cancel, Real.rpow_zero], one_mul]
    exact mul_le_mul_of_nonneg_left hbf_le (by positivity)
  have hint_eq : (∫ w : UpperHalfPlane,
        ((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ)) *
        ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ)) *
        bergmanFactor1D k (g₁ • w) z * bergmanFactor1D k (g₂ • z) w *
        (((w.im : ℝ) ^ k : ℝ) : ℂ) ∂(volume : Measure UpperHalfPlane)) =
      C * ∫ w : UpperHalfPlane, bergmanFactor1D k (g₂ • z) w * φ w * ((w.im : ℝ) ^ k : ℂ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [C, φ]; push_cast; ring)
  rw [hint_eq, show ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ)) * (C * ∫ w : UpperHalfPlane,
        bergmanFactor1D k (g₂ • z) w * φ w * ((w.im : ℝ) ^ k : ℂ)) =
      C * ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) * ∫ w : UpperHalfPlane,
        bergmanFactor1D k (g₂ • z) w * φ w * ((w.im : ℝ) ^ k : ℂ)) by ring,
    bergman_reproducing_1D k hk hhol hbdd (g₂ • z)]
  have hden_mul : UpperHalfPlane.denom (g₁ * g₂) z =
      UpperHalfPlane.denom g₁ ((g₂ • z : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom g₂ z := by
    rw [UpperHalfPlane.denom, UpperHalfPlane.coe_smul_of_det_pos hg₂]
    have hdz : UpperHalfPlane.denom g₂ z ≠ 0 := UpperHalfPlane.denom_ne_zero g₂ z
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at hdz ⊢
    push_cast at hdz ⊢; field_simp [hdz]; ring
  simp only [C, φ]
  rw [show ((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) *
      (UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ)) *
      ((UpperHalfPlane.denom g₁ ((g₂ • z : UpperHalfPlane) : ℂ)) ^ (-(k : ℤ)) * bergmanFactor1D k (g₁ • (g₂ • z)) z) =
    (((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2)) *
      ((UpperHalfPlane.denom g₁ ((g₂ • z : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom g₂ z) ^ (-(k : ℤ))) *
      bergmanFactor1D k ((g₁ * g₂) • z) z by rw [mul_zpow, mul_smul]; ring,
    show ((g₁.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) * ((g₂.det : ℝ) : ℂ) ^ ((k : ℤ) / 2) =
      (((g₁ * g₂).det : ℝ) : ℂ) ^ ((k : ℤ) / 2) by rw [← mul_zpow, ← Complex.ofReal_mul, ← Units.val_mul, ← map_mul],
    hden_mul]

/-- **Trace-unit positive-det obstruction**: `v₀(tr γ) = 0 ∧ 1 ≤ v₀(det γ)` kills all central and
parabolic elements in `GL₂(K)` for ALL primes (including `ℓ = 2`). -/
theorem not_central_or_parabolic_of_tr_unit_det_pos {K : Type} [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) K)
    (hdet : 1 ≤ detOrdAt v₀ (diagEmb γ))
    (htr : Valued.v (algebraMap K (New.LocField v₀)
      (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) K))) = 1) :
    (¬ ∃ c : Kˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c) ∧
    (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) K)) ^ 2 ≠ 4 * (γ.det : K) := by
  have hneq : (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) K)) ^ 2 ≠ 4 * (γ.det : K) := by
    intro heq
    have hval := congrArg (fun x : K ↦ Valued.v (algebraMap K (New.LocField v₀) x)) heq
    rw [map_pow, map_pow, htr, one_pow, map_mul, map_mul] at hval
    have h2 : Valued.v (2 : New.LocField v₀) ≤ 1 := by
      rw [show (2 : New.LocField v₀) = 1 + 1 by norm_num]; exact (Valuation.map_add_le_max' _ _ _).trans (by simp)
    have h4 : Valued.v (algebraMap K (New.LocField v₀) 4) ≤ 1 := by
      rw [map_ofNat, show (4 : New.LocField v₀) = 2 + 2 by norm_num]; exact (Valuation.map_add_le_max' _ _ _).trans (max_le h2 h2)
    have hdet_eq : ((diagEmb γ).det : New.𝔸f K) v₀ = algebraMap K (New.LocField v₀) (γ.det : K) := by
      change (((algebraMap K (New.𝔸f K)).mapMatrix (γ : Matrix (Fin 2) (Fin 2) K)).det) v₀ = _; rw [← RingHom.map_det]; rfl
    have hlog : WithZero.log (Valued.v (algebraMap K (New.LocField v₀) (γ.det : K))) < 0 := by
      rw [detOrdAt, adicOrd_def, hdet_eq] at hdet; omega
    have hdet_lt : Valued.v (algebraMap K (New.LocField v₀) (γ.det : K)) < 1 := by
      rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr ((RingHom.injective (algebraMap K (New.LocField v₀))).ne γ.det.ne_zero)),
        ← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr hlog
    exact ((mul_le_mul_of_nonneg_right h4 zero_le).trans_lt (by simpa only [one_mul] using hdet_lt)).ne' hval
  refine ⟨?_, hneq⟩; rintro ⟨c, rfl⟩; apply hneq
  simp [Matrix.trace, Matrix.scalar]; ring

omit [Algebra F New.Ω] in
private lemma eq_zero_of_isCentralOrParabolic_trUnit (v₀ : HeightOneSpectrum (𝓞 F))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (htr : SupportedOnTrUnitDetPos v₀ φ)
    {γ : GL (Fin 2) F} (hγ : IsCentralOrParabolic γ) (h : GL (Fin 2) (New.𝔸f F)) :
    φ (h⁻¹ * diagEmb γ * h) = 0 := by
  by_contra hne
  obtain ⟨hdet, htr_v⟩ := htr _ hne
  have hdet' : 1 ≤ detOrdAt v₀ (diagEmb γ) := by rw [← detOrdAt_conj v₀ h (diagEmb γ)]; omega
  have htr_eq : ((h⁻¹ * diagEmb γ * h : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 0 0 v₀ +
      ((h⁻¹ * diagEmb γ * h : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 1 1 v₀ =
      algebraMap F (New.LocField v₀) (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) := by
    have hconj_tr : Matrix.trace ((h⁻¹ * diagEmb γ * h : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) =
        Matrix.trace ((diagEmb γ : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) := by
      change Matrix.trace (h.inv * (diagEmb γ).1 * h.1) = Matrix.trace (diagEmb γ).1
      rw [Matrix.trace_mul_comm (h.inv * (diagEmb γ).1) h.1, ← mul_assoc, h.val_inv, one_mul]
    rw [show ((h⁻¹ * diagEmb γ * h : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 0 0 v₀ +
        ((h⁻¹ * diagEmb γ * h : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) 1 1 v₀ =
        (Matrix.trace ((h⁻¹ * diagEmb γ * h : GL (Fin 2) (New.𝔸f F)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F))) v₀ by
      simp [Matrix.trace, Fin.sum_univ_two], hconj_tr]
    simp only [Matrix.trace, Fin.sum_univ_two, FiniteAdeleRing.add_apply, map_add]; rfl
  rw [htr_eq] at htr_v
  obtain ⟨μ, hμ⟩ := hγ; rw [Matrix.charpoly_fin_two] at hμ
  have h0 := congrArg (Polynomial.eval 0) hμ; have h1 := congrArg (Polynomial.eval 1) hμ
  simp at h0 h1
  have htr2 : (γ : Matrix (Fin 2) (Fin 2) F).trace = 2 * μ := by linear_combination -h1 + h0
  exact (not_central_or_parabolic_of_tr_unit_det_pos v₀ γ hdet' htr_v).2
    (by rw [htr2, Matrix.GeneralLinearGroup.val_det_apply, h0]; ring)

omit [Algebra F New.Ω] in
private lemma tendsto_truncated_bergman_trace_no_odd [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) :
    Filter.Tendsto (fun T : ℝ ↦ ∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
        bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c))
      Filter.atTop (nhds (LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫))
        ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)))) := by
  classical
  let Tφ0 : Module.End ℂ (CuspForms (k : ℤ) (K1 𝔫)) :=
    (gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)
  let W := CuspForms (F := F) (k : ℤ) (K1 𝔫)
  let : NormedAddCommGroup W := (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore (peterssonInnerCore (F := F) (k : ℤ) 𝔫).toCore
  let Tφ : Module.End ℂ W := Tφ0
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  have hker (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
      bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) =
        ∑ i, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) := by
    let g : W := ⟨poincareAdelicAdj P k 𝔫 φ c z, poincareAdelicAdj_mem_cuspForms P hk 𝔫 hZ hφ c z⟩
    let ev : W →ₗ[ℂ] ℂ := ⟨⟨fun f ↦ f.1 z (componentRep P c), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hg_expand : g.1 z (componentRep P c) = ∑ i, inner ℂ (b i) g * (b i).1 z (componentRep P c) := by
      simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul] using congrArg ev (b.sum_repr' g).symm
    have hcomp : bergmanPoincareKernel P k 𝔫 φ c c z z =
        ∑ i, (Tφ (b i)).1 z (componentRep P c) * conj ((b i).1 z (componentRep P c)) := by
      rw [show bergmanPoincareKernel P k 𝔫 φ c c z z = conj (g.1 z (componentRep P c)) from
          by simpa [g] using congrArg conj (poincareAdelicAdj_component P hk 𝔫 hZ hφ c c z z).symm, hg_expand, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : inner ℂ g (b i) = (Tφ (b i)).1 z (componentRep P c) := peterssonInner_poincareAdelicAdj P hk 𝔫 hZ hφ c z (b i).2
      rw [map_mul, ← inner_conj_symm, hinner, starRingEnd_self_apply]
    rw [hcomp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [peterssonIntegrand, prodIm, zpow_natCast, Complex.ofReal_pow]; ring
  have hint (c : NarrowClassGroup F) (i : Fin (Module.finrank ℂ W)) :
      Integrable (fun z ↦ peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)) (hilbertQuotMeasure P 𝔫 c) :=
    integrable_peterssonIntegrand_quotMeasureAt
      (isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
      (isCompact_level1 F 𝔫.1) (b i).2 (Tφ (b i)).2 (componentRep P c)
  have htend (c : NarrowClassGroup F) (i : Fin (Module.finrank ℂ W)) :
      Filter.Tendsto (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T,
          peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) ∂(hilbertQuotMeasure P 𝔫 c))
        Filter.atTop (nhds (∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) ∂(hilbertQuotMeasure P 𝔫 c))) := by
    let f_int := fun z ↦ peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c)
    rw [show (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T, f_int z ∂(hilbertQuotMeasure P 𝔫 c)) =
        fun T : ℝ ↦ ∫ z, (siegelTruncSet P c T).indicator f_int z ∂(hilbertQuotMeasure P 𝔫 c) from
      funext fun T ↦ (integral_indicator (measurableSet_siegelTruncSet P c T)).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f_int z‖)
      (Filter.Eventually.of_forall fun T ↦ (hint c i).aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P c T))
      (Filter.Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ by by_cases hz : z ∈ siegelTruncSet P c T <;> simp [hz])
      (hint c i).norm (ae_of_all _ fun z ↦ ?_)
    obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P c z
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ (Set.indicator_of_mem (hT₀ T hT) f_int).symm⟩)
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have h_lim_eq : (∑ c : NarrowClassGroup F, ∑ i,
        ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) ∂(hilbertQuotMeasure P 𝔫 c)) =
      LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫)) Tφ0 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ i : Fin (Module.finrank ℂ W), (∑ c : NarrowClassGroup F,
        ∫ z, peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) ∂(hilbertQuotMeasure P 𝔫 c)) =
        inner ℂ (b i) (Tφ (b i)) from fun i ↦ (peterssonInner_eq_sum_narrowClass P (k : ℤ) 𝔫 (b i) (Tφ (b i))).symm]
    have htr : LinearMap.trace ℂ W Tφ = ∑ i, inner ℂ (b i) (Tφ (b i)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis Tφ, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    convert htr.symm
  rw [show (fun T : ℝ ↦ ∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
        bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) =
      fun T : ℝ ↦ ∑ c : NarrowClassGroup F, ∑ i, ∫ z in siegelTruncSet P c T,
        peterssonIntegrand (k : ℤ) (b i).1 (Tφ (b i)).1 z (componentRep P c) ∂(hilbertQuotMeasure P 𝔫 c) from
    funext fun T ↦ by rw [tsum_fintype]; exact Finset.sum_congr rfl fun c _ ↦ by simp_rw [hker c]; exact integral_finsetSum Finset.univ fun i _ ↦ (hint c i).integrableOn]
  exact h_lim_eq ▸ tendsto_finsetSum _ fun c _ ↦ tendsto_finsetSum _ fun i _ ↦ htend c i

omit [Algebra F New.Ω] in
private lemma tendsto_truncated_bergman_eq_ellipticSum_trUnit [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (htr : SupportedOnTrUnitDetPos v₀ φ) :
    Filter.Tendsto (fun T : ℝ ↦ ∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
        bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c))
      Filter.atTop (nhds (∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c')) := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hsplit (c : NarrowClassGroup F) (z : HilbertHalfSpace F) :
      bergmanPoincareKernel P k 𝔫 φ c c z z =
        bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z +
          bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z +
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z := by
    let term : GL2PlusQuot 𝔫 → ℂ := fun γ ↦
      φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
        bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z)
    have hnorm := summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z
    have hsum_on (pred : GL (Fin 2) F → Prop) :
        Summable (fun γ : GL2PlusQuot 𝔫 ↦ if pred γ.out.1 then term γ else 0) :=
      Summable.of_norm_bounded hnorm fun γ ↦ by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    have hpt (γ : GL2PlusQuot 𝔫) : term γ = (if IsHyperbolicGL2 γ.out.1 then term γ else 0) +
        (if IsMixedOrIrredHyp γ.out.1 then term γ else 0) +
        (if IsTotallyImaginaryElliptic γ.out.1 then term γ else 0) := by
      rcases gl2Plus_trichotomy γ.out.2 with hcp | hhyp | hell
      · simp [term, eq_zero_of_isCentralOrParabolic_trUnit F v₀ htr hcp (componentRep P c)]
      · have hne : ¬ IsTotallyImaginaryElliptic γ.out.1 := fun he ↦ absurd (he hhyp.choose) (not_lt.mpr hhyp.choose_spec.le)
        by_cases hgl2 : IsHyperbolicGL2 γ.out.1
        · simp [hgl2, show ¬ IsMixedOrIrredHyp γ.out.1 from fun hm ↦ hm.2 hgl2, hne]
        · have hmix : IsMixedOrIrredHyp γ.out.1 := ⟨hhyp, hgl2⟩; simp [hgl2, hmix, hne]
      · obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
        have hnh : ¬ ∃ τ : InfinitePlace F, IsHyperbolicAtPlace γ.out.1 τ := fun ⟨τ, hτ⟩ ↦ absurd (hell τ) (not_lt.mpr hτ.le)
        have hng : ¬ IsHyperbolicGL2 γ.out.1 := fun ⟨_, μ₁, μ₂, hne, hcp⟩ ↦ hnh ⟨τ₀, by
          rw [Matrix.charpoly_fin_two, show (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) =
            Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) by simp only [map_add, map_mul]; ring] at hcp
          have h0 := congrArg (Polynomial.eval 0) hcp; have h1 := congrArg (fun p : Polynomial F ↦ p.coeff 1) hcp
          simp at h0 h1
          have htr' : Matrix.trace (γ.out.1 : Matrix (Fin 2) (Fin 2) F) = μ₁ + μ₂ := by linear_combination -h1
          have hdet' : (γ.out.1.det : F) = μ₁ * μ₂ := by change (γ.out.1 : Matrix (Fin 2) (Fin 2) F).det = _; linear_combination h0
          change 4 * realEmb τ₀ (γ.out.1.det : F) < (realEmb τ₀ (Matrix.trace (γ.out.1 : Matrix (Fin 2) (Fin 2) F))) ^ 2
          rw [htr', hdet', map_add, map_mul]
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne ((realEmb τ₀).injective h))]⟩
        simp [hng, show ¬ IsMixedOrIrredHyp γ.out.1 from fun hm ↦ hnh hm.1, hell]
    change (∑' γ : GL2PlusQuot 𝔫, term γ) = _
    rw [tsum_congr hpt, ((hsum_on IsHyperbolicGL2).add (hsum_on IsMixedOrIrredHyp)).tsum_add (hsum_on IsTotallyImaginaryElliptic),
      (hsum_on IsHyperbolicGL2).tsum_add (hsum_on IsMixedOrIrredHyp)]; rfl
  have hfun : (fun T : ℝ ↦ ∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
        bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) =
      fun T : ℝ ↦ (∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∑' c : NarrowClassGroup F, ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) := by
    ext T
    have hint_c (c : NarrowClassGroup F) :
        ∫ z in siegelTruncSet P c T, bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c) =
        (∫ z in siegelTruncSet P c T, bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∫ z in siegelTruncSet P c T, bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) +
        (∫ z in siegelTruncSet P c T, bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c)) := by
      have h1 := integrableOn_bergmanPoincareKernelOn_siegelTruncSet P hk 𝔫 hφ IsHyperbolicGL2 c T
      have h2 := integrableOn_bergmanPoincareKernelOn_siegelTruncSet P hk 𝔫 hφ IsMixedOrIrredHyp c T
      have h3 := integrableOn_bergmanPoincareKernelOn_siegelTruncSet P hk 𝔫 hφ IsTotallyImaginaryElliptic c T
      have h12 : IntegrableOn (fun z ↦ bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) +
          bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)) (siegelTruncSet P c T) (hilbertQuotMeasure P 𝔫 c) := h1.add h2
      simp_rw [show ∀ z, bergmanPoincareKernel P k 𝔫 φ c c z z * ((prodIm z) ^ k : ℂ) =
          (bergmanPoincareKernelOn P k 𝔫 φ IsHyperbolicGL2 c z * ((prodIm z) ^ k : ℂ) +
            bergmanPoincareKernelOn P k 𝔫 φ IsMixedOrIrredHyp c z * ((prodIm z) ^ k : ℂ)) +
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ) from fun z ↦ by rw [hsplit c z]; ring]
      rw [integral_add h12 h3, integral_add h1 h2]
    simp_rw [hint_c]; rw [Summable.tsum_add (Summable.of_finite.add Summable.of_finite) Summable.of_finite, Summable.tsum_add Summable.of_finite Summable.of_finite]
  rw [hfun]; simpa using ((tendsto_truncated_bergman_hyperbolic_zero P hg hk 𝔫 hZ hφ).add (tendsto_truncated_bergman_mixed_zero P hk 𝔫 hZ hφ)).add (tendsto_truncated_bergman_elliptic P hk 𝔫 hZ hφ)

/-- **Ordinary `GL₂/F` Bergman trace formula for `SupportedOnTrUnitDetPos` test functions**:
extends `gl2_bergman_trace_eq_ellipticSum` to any `φ` with `v₀(tr) = 0` and `2 ≤ v₀(det)`. -/
theorem gl2_bergman_trace_eq_ellipticSum_of_trUnit [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) (New.𝔸f F) → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (htr : SupportedOnTrUnitDetPos v₀ φ) :
    LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫))
      ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hφ hf)) =
    ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' := by
  let _ := ‹Algebra F New.Ω›; let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  exact tendsto_nhds_unique (tendsto_truncated_bergman_trace_no_odd F P hk 𝔫 hZ hφ) (tendsto_truncated_bergman_eq_ellipticSum_trUnit F P hg hk 𝔫 hZ v₀ hφ htr)

end Lib.HilbertGalois
