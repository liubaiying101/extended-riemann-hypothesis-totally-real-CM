module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaBoundary
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Lib.TateThesis.AdelePoisson
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Multivariate Lattice Poisson Summation and Base Congruence Theta Definitions

Proves:
1. Multivariate Gaussian Poisson summation on fractional ideals (`fractionalIdeal_gaussian_poisson`)
   and exact `S`-inversion (`rmClassicalTheta_inv_poisson`, `rmClassicalThetaNull_inv_poisson`).
2. Base definitions and helper lemmas for the congruence theta modular law:
   `rmThetaAb`, `IsThetaCongruence`, `isThetaCongruence_mem_GL2Plus`, and
   `polDegree_mul_inv_e_P_le`.
-/

@[expose] public section

noncomputable section

open Complex Function GaussianFourier GroundTheory.Global MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical ContDiff FourierTransform Matrix nonZeroDivisors NumberField Real SchwartzMap

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section LatticePoisson

private lemma norm_iteratedFDeriv_cexp_le (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖ ≤ Real.exp z.re := by
  rw [← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) (𝕜' := ℂ)
    ((Complex.contDiff_exp.of_le le_top).contDiffAt (x := z)), Function.comp_apply]
  refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦
    (iteratedFDeriv ℂ n Complex.exp z).le_opNorm m).trans ?_
  have hid := congrFun (iteratedDeriv_cexp_const_mul n (1 : ℂ)) z
  simp only [one_mul, one_pow] at hid
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hid, Complex.norm_exp]

private lemma one_add_pow_mul_exp_neg_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N * Real.exp (-δ * r ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 / (4 * δ)) := by
  have h1 : (1 + r) ^ N ≤ Real.exp ((N : ℝ) * r) :=
    (pow_le_pow_left₀ (by positivity) ((add_comm 1 r).le.trans (Real.add_one_le_exp r)) N).trans_eq
      (Real.exp_natCast_mul N r).symm
  calc (1 + r) ^ N * Real.exp (-δ * r ^ 2)
      ≤ Real.exp ((N : ℝ) * r - δ * r ^ 2) :=
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
    _ ≤ Real.exp ((N : ℝ) ^ 2 / (4 * δ)) := Real.exp_le_exp.mpr <| by
        rw [le_div_iff₀ (by positivity)]; linear_combination sq_nonneg ((N : ℝ) - 2 * δ * r)

private def complexGaussianSchwartz (A : InfinitePlace F → ℂ) (hA : ∀ w, 0 < (A w).re) :
    𝓢(mixedSpace F, ℂ) :=
  let projR (w : {w : InfinitePlace F // IsReal w}) : mixedSpace F →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj w : ({w // IsReal w} → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ ({w // IsReal w} → ℝ) ({w // IsComplex w} → ℂ)))
  let q : mixedSpace F → ℂ := fun x ↦ -Real.pi * ∑ w : {w // IsReal w}, A w.1 * (projR w x) ^ 2
  have hq_tg : q.HasTemperateGrowth := (HasTemperateGrowth.const (-Real.pi : ℂ)).mul
    (HasTemperateGrowth.sum fun w _ ↦ (HasTemperateGrowth.const (A w.1)).mul
      ((projR w).hasTemperateGrowth.pow 2))
  have hqs : ContDiff ℝ ∞ q := by
    change ContDiff ℝ ∞ (fun x ↦ -Real.pi * ∑ w : {w // IsReal w}, A w.1 * (projR w x) ^ 2); fun_prop
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (A w).re
  have hδ : 0 < Real.pi * δ₀ := mul_pos Real.pi_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hA w)
  have hq_re (x : mixedSpace F) : (q x).re ≤ -(Real.pi * δ₀) * ‖x‖ ^ 2 := by
    have : IsEmpty {w : InfinitePlace F // IsComplex w} :=
      ⟨fun w ↦ (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w.1)) w.2⟩
    have hx_le : ‖x‖ ^ 2 ≤ ∑ w : {w // IsReal w}, (x.1 w) ^ 2 := by
      have h2 : ‖x.2‖ = 0 := Subsingleton.elim x.2 0 ▸ norm_zero
      rw [show ‖x‖ = ‖x.1‖ by simp [Prod.norm_def, h2]]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
        fun w ↦ Real.abs_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)))
        2).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hre : (q x).re = -Real.pi * ∑ w : {w // IsReal w}, (A w.1).re * (x.1 w) ^ 2 := by
      simp [q, projR, Complex.mul_re, Complex.re_sum, ← Complex.ofReal_pow]
    have hsum : δ₀ * ∑ w : {w // IsReal w}, (x.1 w) ^ 2 ≤ ∑ w : {w // IsReal w}, (A w.1).re * (x.1 w) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ w.1)) (sq_nonneg _)
    rw [hre]; nlinarith [Real.pi_pos]
  { toFun := fun x ↦ Complex.exp (q x)
    smooth' := Complex.contDiff_exp.comp hqs
    decay' k n := by
      obtain ⟨j, C, _, hb⟩ := hq_tg.norm_iteratedFDeriv_le_uniform n
      refine ⟨((n.factorial : ℝ) * max C 1 ^ n) *
          Real.exp (((k + j * n : ℕ) : ℝ) ^ 2 / (4 * (Real.pi * δ₀))), fun x ↦ ?_⟩
      set D := max C 1 * (1 + ‖x‖) ^ j
      have hcomp : ‖iteratedFDeriv ℝ n (Complex.exp ∘ q) x‖ ≤ (n.factorial : ℝ) * Real.exp (q x).re * D ^ n :=
        norm_iteratedFDeriv_comp_le Complex.contDiff_exp hqs (by exact_mod_cast le_top) x
          (fun i _ ↦ norm_iteratedFDeriv_cexp_le i (q x)) fun i hi1 hin ↦
          ((hb i hin x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
            (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
              (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))) (Nat.ne_of_gt hi1))
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ Complex.exp (q y)) x‖
          ≤ (1 + ‖x‖) ^ k * ((n.factorial : ℝ) * Real.exp (-(Real.pi * δ₀) * ‖x‖ ^ 2) * D ^ n) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
              (hcomp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (hq_re x)) (by positivity)) (by positivity))) (norm_nonneg _) (by positivity)
        _ = ((n.factorial : ℝ) * max C 1 ^ n) * ((1 + ‖x‖) ^ (k + j * n) * Real.exp (-(Real.pi * δ₀) * ‖x‖ ^ 2)) := by
            simp only [D, mul_pow, ← pow_mul, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le hδ (norm_nonneg x) (k + j * n)) (by positivity) }

private lemma mixedFourier_complexGaussianSchwartz (A : InfinitePlace F → ℂ)
    (hA : ∀ w, 0 < (A w).re) (ξ : F) :
    mixedFourier F (complexGaussianSchwartz A hA) (mixedEmbedding F ξ) =
      (∏ w : InfinitePlace F, (A w) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (-Real.pi * ∑ w : InfinitePlace F, (realEmb w ξ : ℂ) ^ 2 / A w) := by
  have : IsEmpty {w : InfinitePlace F // IsComplex w} :=
    ⟨fun w ↦ (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w.1)) w.2⟩
  rw [mixedFourier_apply, selfDualMeasure, show nrComplexPlaces F = 0 from Fintype.card_eq_zero, pow_zero, one_smul]
  have hint' : Integrable (fun p : ({w // IsReal w} → ℝ) × ({w // IsComplex w} → ℂ) ↦
      𝐞 (-mixedTraceForm F p (mixedEmbedding F ξ)) • (complexGaussianSchwartz A hA p))
      ((volume : Measure ({w // IsReal w} → ℝ)).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact ((complexGaussianSchwartz A hA).integrable.norm).mono'
      (((Real.continuous_fourierChar.comp ((-mixedTraceForm F).flip (mixedEmbedding F ξ)).continuous_of_finiteDimensional).smul
        (complexGaussianSchwartz A hA).continuous).aestronglyMeasurable) (ae_of_all _ fun p ↦ by simp [Circle.smul_def, Complex.norm_exp])
  have hpi : ∫ p : ({w // IsReal w} → ℝ) × ({w // IsComplex w} → ℂ),
      𝐞 (-mixedTraceForm F p (mixedEmbedding F ξ)) • (complexGaussianSchwartz A hA p) =
      ∫ x : {w // IsReal w} → ℝ, Complex.exp (-∑ w : {w // IsReal w}, (Real.pi * A w.1) * (x w : ℂ) ^ 2 +
        ∑ w : {w // IsReal w}, (-2 * Real.pi * Complex.I * (realEmb w.1 ξ : ℂ)) * (x w : ℂ)) := by
    rw [Measure.volume_eq_prod, integral_prod _ hint']; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [volume_pi, Measure.pi_of_empty, integral_dirac]; simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    change Complex.exp _ * Complex.exp _ = _; rw [← Complex.exp_add]; congr 1
    have htr (y₀ : {w // IsComplex w} → ℂ) : mixedTraceForm F (x, y₀) (mixedEmbedding F ξ) = ∑ w : {w // IsReal w}, x w * realEmb w.1 ξ := by
      rw [mixedTraceForm_apply', Finset.sum_eq_zero (s := Finset.univ)
          (f := fun w : {w // IsComplex w} ↦ 2 * (((x, y₀).2 w) * ((mixedEmbedding F ξ).2 w)).re)
          (fun w _ ↦ False.elim (IsEmpty.false w)), add_zero]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [mixedEmbedding_apply_isReal]; rfl
    rw [htr]; dsimp only; push_cast; rw [add_comm (-∑ w : {w // IsReal w}, _)]; congr 1
    · simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Function.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]; exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hpi, integral_cexp_neg_sum_mul_add (fun w ↦ by simpa [Complex.re_ofReal_mul] using mul_pos Real.pi_pos (hA w.1))]
  let eW : {w : InfinitePlace F // IsReal w} ≃ InfinitePlace F :=
    ⟨Subtype.val, fun w ↦ ⟨w, IsTotallyReal.isReal w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 1
  · refine Fintype.prod_equiv eW _ _ fun w ↦ ?_; dsimp [eW]
    rw [div_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_div,
      Complex.inv_cpow _ _ (by rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]; exact Or.inl (hA w.1).le), ← Complex.cpow_neg]
  · congr 1; rw [Finset.mul_sum]; refine Fintype.sum_equiv eW _ _ fun w ↦ ?_; dsimp [eW]
    have hAw : A w.1 ≠ 0 := fun h ↦ by have := hA w.1; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hAw]; rw [Complex.I_sq]; ring

/-- Multivariate Gaussian Poisson summation on a fractional ideal `J` of `F`. -/
theorem fractionalIdeal_gaussian_poisson (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    (ζ : HilbertHalfSpace F) (a : F) :
    (∑' z : (J : Submodule (𝓞 F) F), Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((z : F) + a) : ℂ) ^ 2 * (ζ w : ℂ))) =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
          Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))) := by
  let A : InfinitePlace F → ℂ := fun w ↦ -Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)
  have hA (w : InfinitePlace F) : 0 < (A w).re := by
    have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
    simpa [A, Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_im] using mul_pos hew (ζ w).im_pos
  have hP := idealLattice_poisson_summation F J (complexGaussianSchwartz A hA) (mixedEmbedding F a)
  have : IsEmpty {w : InfinitePlace F // IsComplex w} :=
    ⟨fun w ↦ (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w.1)) w.2⟩
  have hval (x : F) : complexGaussianSchwartz A hA (mixedEmbedding F x) = Complex.exp (Real.pi * Complex.I *
      ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * (realEmb w x : ℂ) ^ 2 * (ζ w : ℂ)) := by
    change Complex.exp (-Real.pi * _) = _; congr 1
    let eW : {w : InfinitePlace F // IsReal w} ≃ InfinitePlace F :=
      ⟨Subtype.val, fun w ↦ ⟨w, IsTotallyReal.isReal w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.mul_sum, Finset.mul_sum]; refine Fintype.sum_equiv eW _ _ fun w ↦ ?_; simp [eW, realEmb, A]; ring
  have hlhs : ∑' α : idealLattice F J, complexGaussianSchwartz A hA (α + mixedEmbedding F a) =
      ∑' z : (J : Submodule (𝓞 F) F), Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((z : F) + a) : ℂ) ^ 2 * (ζ w : ℂ)) := by
    rw [← (idealLatticeEquiv J).tsum_eq]; refine tsum_congr fun z ↦ ?_
    change complexGaussianSchwartz A hA (mixedEmbedding F (z : F) + mixedEmbedding F a) = _; rw [← map_add, hval]
  let Jdual := Units.mk0 (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F)) (FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero)
  have hrhs : ∑' β : idealLattice F Jdual, mixedFourier F (complexGaussianSchwartz A hA) β *
        (𝐞 (mixedTraceForm F β (mixedEmbedding F a)) : ℂ) =
      (∏ w : InfinitePlace F, (A w) ^ (-(1 / 2 : ℂ))) *
        ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))) := by
    rw [← (idealLatticeEquiv Jdual).tsum_eq, ← tsum_mul_left]; refine tsum_congr fun ξ ↦ ?_
    change mixedFourier F (complexGaussianSchwartz A hA) (mixedEmbedding F (ξ : F)) *
        (𝐞 (mixedTraceForm F (mixedEmbedding F (ξ : F)) (mixedEmbedding F a)) : ℂ) = _
    rw [mixedFourier_complexGaussianSchwartz, mixedTraceForm_mixedEmbedding, Real.fourierChar_apply, mul_assoc, ← Complex.exp_add]
    congr 2
    have htr : ((Algebra.trace ℚ F ((ξ : F) * a) : ℚ) : ℂ) = ∑ w : InfinitePlace F, (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ) := by
      rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [map_mul]
    rw [show (↑(2 * Real.pi * ((Algebra.trace ℚ F ((ξ : F) * a) : ℚ) : ℝ)) * Complex.I : ℂ) =
        Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ) by
      push_cast; rw [htr, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have he0 : ((n : ℂ) * (realEmb w e : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))).ne'
    have hζ0 : (ζ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (ζ w)
    rw [show A w = -Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ) from rfl]
    field_simp [he0, hζ0]; rw [Complex.I_sq]; ring
  rw [hlhs, show traceDualIdeal F J = Jdual from rfl, hrhs, Complex.real_smul, Complex.ofReal_inv] at hP
  exact hP.trans (by simp only [A, mul_assoc])

/-- Exact `S`-inversion formula (`τ ↦ -1/τ`) for `rmClassicalTheta` and `rmClassicalThetaNull`. -/
theorem rmClassicalTheta_inv_poisson {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : F) :
    (∑' x : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((x : F) + a) : ℂ) ^ 2 * (-1 / (τ w : ℂ)))) =
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (-1 / (τ w : ℂ))) ^ (-(1 / 2 : ℂ))) *
        ∑' ξ : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (τ w : ℂ) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))) := by
  let ζ : HilbertHalfSpace F := fun w ↦ ⟨-1 / (τ w : ℂ), by
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (τ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (τ w)))⟩
  have h := fractionalIdeal_gaussian_poisson (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) he hn ζ a
  simp only [Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, one_mul, ζ,
    div_neg, neg_div, one_div, inv_inv, neg_neg] at h
  let eqv : 𝓞 F ≃ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    Equiv.ofBijective (fun x ↦ ⟨(x : F), (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩⟩)
      ⟨fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦ (z : F)) hxy),
       fun ⟨_, hy⟩ ↦ by obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy; exact ⟨x, rfl⟩⟩
  rw [← eqv.tsum_eq] at h
  refine (tsum_congr fun x ↦ ?_).trans (h.trans ?_)
  · have hcoe : ((eqv x : ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) : F) = (x : F) := rfl
    rw [hcoe]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [neg_div, one_div]
  · congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by congr 1 <;> [ring; norm_num]

/-- Exact `S`-inversion formula (`τ ↦ -1/τ`) for `rmClassicalThetaNull`. -/
theorem rmClassicalThetaNull_inv_poisson {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) (a : F) :
    rmClassicalThetaNull e n a (fun w ↦ ⟨-1 / (τ w : ℂ), by
      simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
      exact div_pos (τ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (τ w)))⟩) =
      (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (-1 / (τ w : ℂ))) ^ (-(1 / 2 : ℂ))) *
        ∑' ξ : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (τ w : ℂ) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))) := by
  rw [rmClassicalThetaNull, rmClassicalTheta]
  exact (tsum_congr fun x ↦ by simp only [rmThetaTerm, Pi.zero_apply, mul_zero, add_zero, mul_assoc]).trans
    (rmClassicalTheta_inv_poisson he hn τ a)

/-- Simplifies the local Poisson inversion factor `(-i · c · (-1/z))^(-1/2)` to
`(√c)⁻¹ · (-i z)^(1/2)` for `c > 0` and `z ∈ ℍ`. -/
theorem neg_I_mul_pos_mul_neg_inv_cpow_neg_half {c : ℝ} (hc : 0 < c) (z : UpperHalfPlane) :
    (-Complex.I * (c : ℂ) * (-1 / (z : ℂ))) ^ (-(1 / 2 : ℂ)) =
      (Real.sqrt c : ℂ)⁻¹ * (-Complex.I * (z : ℂ)) ^ (1 / 2 : ℂ) := by
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have heq : -Complex.I * (c : ℂ) * (-1 / (z : ℂ)) = (c : ℂ) * (-Complex.I * (z : ℂ))⁻¹ := by
    field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hre : 0 < (-Complex.I * (z : ℂ)).re := by simp [UpperHalfPlane.coe_im, z.im_pos]
  rw [heq, Complex.ofReal_mul_cpow hc.le, Complex.inv_cpow _ _ (by
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]; exact Or.inl hre.le),
    Complex.cpow_neg, Complex.cpow_neg, inv_inv, Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]
  norm_num

end LatticePoisson

section ModularLawBase

/-- Shifted classical RM theta series `τ ↦ rmClassicalTheta e n τ a (realEmb · b)`. -/
def rmThetaAb (e : F) (n : ℕ) (a b : F) (τ : HilbertHalfSpace F) : ℂ :=
  rmClassicalTheta e n τ a fun w ↦ (realEmb w b : ℂ)

/-- Explicit principal congruence level for weight-`4` invariance of `rmLevelThetaCoord ^ 8`:
`det γ = v²` (`v ∈ (𝓞 F)ˣ`), `a - v, d - v ∈ M · 𝓞_F`, `b ∈ M · P⁻¹ 𝔡⁻¹`, `c ∈ M · P 𝔡`
where `M = 8 * (r * r * n) * polDegree P e`. -/
def IsThetaCongruence (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (γ : GL (Fin 2) F) : Prop :=
  let M : ℕ := 8 * (r * r * n) * polDegree P e
  ∃ v : (𝓞 F)ˣ, (γ.det : F) = (v : F) ^ 2 ∧
    (∃ a₀ d₀ : 𝓞 F, γ 0 0 = (v : F) + (M : F) * a₀ ∧ γ 1 1 = (v : F) + (M : F) * d₀) ∧
    γ 0 1 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F)) *
      ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) ∧
    γ 1 0 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F)) *
      ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)

theorem isThetaCongruence_mem_GL2Plus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F} {n r : ℕ}
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) : γ ∈ GL2Plus F := by
  obtain ⟨v, hdet, _⟩ := hγ
  rw [mem_GL2Plus_iff, hdet, NumberField.isTotallyPositive_iff]
  intro w _; rw [map_pow]; refine sq_pos_of_ne_zero (mt (map_eq_zero (realEmb w)).mp ?_)
  exact (map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective _ _)).mpr v.ne_zero

theorem polDegree_mul_inv_e_P_le (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) * (P : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hmem : ((polDegree P e : ℕ) : 𝓞 F) ∈ polIndexIdeal P e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, polDegree, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    simpa [nsmul_eq_mul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ polIndexIdeal P e))
  have hmem' : (polDegree P e : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [polIndexIdeal, Submodule.mem_comap, Algebra.linearMap_apply,
      FractionalIdeal.mem_coeToSubmodule, map_natCast] using hmem
  obtain ⟨u, hu, hu_eq⟩ := FractionalIdeal.mem_singleton_mul.mp hmem'
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) ≤ (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr (by rw [hu_eq, mul_comm e u, mul_assoc, mul_inv_cancel₀ he0, mul_one]; exact hu)
  calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) * (P : FractionalIdeal (𝓞 F)⁰ F)
      ≤ (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (P : FractionalIdeal (𝓞 F)⁰ F) := by gcongr
    _ = 1 := inv_mul_cancel₀ P.ne_zero

end ModularLawBase

end Lib.HilbertModularForms.Geometry.Engine
