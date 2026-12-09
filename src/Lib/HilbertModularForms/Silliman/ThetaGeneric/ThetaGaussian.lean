module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaGaussianAux
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaRealMixed
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesLimit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
import Lib.HilbertModularForms.Silliman.Theta.AdelicTestFn
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Multi-Parameter Schwartz Gaussian on `LatReal F m`

Constructs `thetaGaussian D z : 𝓢(LatReal F m, ℂ)` for `z : HilbertHalfSpace F` as a product of 1D
Gaussians times an enveloping spherical Gaussian, verifies
`thetaGaussian D z (toLat D x) = eF (Q_mat D.G x) z`, and computes
`𝓕 (thetaGaussian D (swapSL_F • z)) ξ = (∏ w, (z w) ^ m) * thetaGaussian D z ξ`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding TauCeti.GlobalNumberFields
open scoped Classical FourierTransform Matrix nonZeroDivisors NumberField Real
  RealInnerProductSpace SchwartzMap

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn boxIndicator boxIndicator_mem_TestFn
  muVec)

section GaussianFourier

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Swap matrix `S = !![0, -1; 1, 0]` in `SL₂(F)`. -/
def swapSL_F : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, -1; 1, 0], by simp⟩

lemma swapSL_F_smul (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    (((swapSL_F (F := F) : GL (Fin 2) F) • z) w : ℂ) = -(z w : ℂ)⁻¹ := by
  rw [Lib.HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul]
  have hent : ∀ i j : Fin 2,
      (toGLReal w (swapSL_F (F := F))).1 i j =
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    have h1 : (toGLReal w (swapSL_F (F := F))).1 i j = realEmb w (swapSL_F.1 i j) := rfl
    rw [h1]; fin_cases i <;> fin_cases j <;> simp [swapSL_F]
  have hdet' : ((toGLReal w (swapSL_F (F := F))).1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two, hent 0 0, hent 0 1, hent 1 0, hent 1 1]
    norm_num
  have hσ : UpperHalfPlane.σ (toGLReal w (swapSL_F (F := F))) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    simp [UpperHalfPlane.σ, hdet']
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, hσ]
  change ((↑((toGLReal w (swapSL_F (F := F))).1 0 0) * (z w : ℂ) +
      ↑((toGLReal w (swapSL_F (F := F))).1 0 1)) /
    (↑((toGLReal w (swapSL_F (F := F))).1 1 0) * (z w : ℂ) +
      ↑((toGLReal w (swapSL_F (F := F))).1 1 1))) = -(z w : ℂ)⁻¹
  rw [hent 0 0, hent 0 1, hent 1 0, hent 1 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
    Complex.ofReal_neg, Complex.ofReal_one, zero_mul, zero_add, one_mul, add_zero]
  rw [neg_div, one_div]

omit [NumberField.IsTotallyReal F] in
lemma min_im_pos (z : HilbertHalfSpace F) :
    0 < Finset.univ.inf' Finset.univ_nonempty (fun w : InfinitePlace F ↦ (z w).im) :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos

omit [NumberField.IsTotallyReal F] in
lemma min_im_le (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    Finset.univ.inf' Finset.univ_nonempty (fun v : InfinitePlace F ↦ (z v).im) ≤ (z w).im :=
  Finset.inf'_le (fun v : InfinitePlace F ↦ (z v).im) (Finset.mem_univ w)

omit [NumberField.IsTotallyReal F] in
lemma gaussStep_tg {m : ℕ} (q : InfinitePlace F × Fin (m + m)) {b : ℂ} (hb : 0 < b.re) :
    (fun u : LatReal F m ↦
      (SchwartzMap.gaussian (V := ℝ) hb : ℝ → ℂ) (EuclideanSpace.proj q u)).HasTemperateGrowth :=
  (SchwartzMap.gaussian (V := ℝ) hb).hasTemperateGrowth.comp
    (EuclideanSpace.proj q : LatReal F m →L[ℝ] ℝ).hasTemperateGrowth

def gaussStep {m : ℕ} (q : InfinitePlace F × Fin (m + m)) {b : ℂ} (hb : 0 < b.re) :
    𝓢(LatReal F m, ℂ) →L[ℂ] 𝓢(LatReal F m, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun u : LatReal F m ↦ (SchwartzMap.gaussian (V := ℝ) hb : ℝ → ℂ) (EuclideanSpace.proj q u))

omit [NumberField.IsTotallyReal F] in
lemma gaussStep_apply {m : ℕ} (q : InfinitePlace F × Fin (m + m)) {b : ℂ} (hb : 0 < b.re)
    (f : 𝓢(LatReal F m, ℂ)) (u : LatReal F m) :
    gaussStep q hb f u = (SchwartzMap.gaussian (V := ℝ) hb : ℝ → ℂ) (u q) * f u := by
  change SchwartzMap.smulLeftCLM ℂ
    (fun u : LatReal F m ↦ (SchwartzMap.gaussian (V := ℝ) hb : ℝ → ℂ) (EuclideanSpace.proj q u)) f u = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (gaussStep_tg q hb), smul_eq_mul]
  rfl

omit [NumberField.IsTotallyReal F] in
def thetaGaussianParam (z : HilbertHalfSpace F) (w : InfinitePlace F) : ℂ :=
  let δ₂ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun v : InfinitePlace F ↦ (z v).im) / 2;
  -(Real.pi * Complex.I * ((z w : ℂ) - (δ₂ : ℂ) * Complex.I))

omit [NumberField.IsTotallyReal F] in
lemma thetaGaussianParam_re_pos (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    0 < (thetaGaussianParam z w).re := by
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun v : InfinitePlace F ↦ (z v).im
  have hδ : 0 < δ := min_im_pos z
  have him : δ ≤ (z w).im := min_im_le z w
  have hre : (thetaGaussianParam z w).re = Real.pi * ((z w).im - δ / 2) := by
    simp only [thetaGaussianParam]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hsub : 0 < (z w).im - δ / 2 := by
    have : δ / 2 < δ := half_lt_self hδ
    linarith
  rw [hre]; exact mul_pos Real.pi_pos hsub

omit [NumberField.IsTotallyReal F] in
lemma thetaGaussianMin_re_pos (z : HilbertHalfSpace F) :
    0 < ((Real.pi * ((Finset.univ.inf' Finset.univ_nonempty fun v : InfinitePlace F ↦ (z v).im) / 2) : ℝ) : ℂ).re := by
  simp [Real.pi_pos, half_pos (min_im_pos z)]

/-- Multi-parameter Schwartz Gaussian on `LatReal F m` associated to `z ∈ ℍ^F`. -/
def thetaGaussian {m p : ℕ} (_ : ThetaLatticeData m p F) (z : HilbertHalfSpace F) :
    𝓢(LatReal F m, ℂ) :=
  (Finset.univ : Finset (InfinitePlace F × Fin (m + m))).toList.foldr
    (fun q f ↦ gaussStep q (thetaGaussianParam_re_pos z q.1) f)
    (SchwartzMap.gaussian (V := LatReal F m) (thetaGaussianMin_re_pos z))

omit [NumberField.IsTotallyReal F] in
lemma foldr_gaussStep_apply {m : ℕ} (l : List (InfinitePlace F × Fin (m + m)))
    (b : InfinitePlace F → ℂ) (hb : ∀ w, 0 < (b w).re) (f₀ : 𝓢(LatReal F m, ℂ))
    (u : LatReal F m) :
    (l.foldr (fun q f ↦ gaussStep q (hb q.1) f) f₀) u =
      (l.map (fun q ↦ (SchwartzMap.gaussian (V := ℝ) (hb q.1) : ℝ → ℂ) (u q))).prod * f₀ u := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, gaussStep_apply, ih, mul_assoc]

omit [NumberField.IsTotallyReal F] in
lemma list_map_prod_eq_finset_prod {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : α → ℂ) : (l.map f).prod = ∏ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr ha), ih hl']

omit [NumberField.IsTotallyReal F] in
theorem thetaGaussian_apply {m p : ℕ} (D : ThetaLatticeData m p F) (z : HilbertHalfSpace F)
    (u : LatReal F m) :
    thetaGaussian D z u = ∏ q : InfinitePlace F × Fin (m + m),
      Complex.exp (Real.pi * Complex.I * (u q : ℂ) ^ 2 * (z q.1 : ℂ)) := by
  have hnorm : (‖u‖ : ℂ) ^ 2 = ∑ q : InfinitePlace F × Fin (m + m), (u q : ℂ) ^ 2 := by
    have hr : ‖u‖ ^ 2 = ∑ q : InfinitePlace F × Fin (m + m), (u q) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [sq]
    simpa [Complex.ofReal_sum, Complex.ofReal_pow] using congrArg Complex.ofReal hr
  dsimp only [thetaGaussian]
  rw [foldr_gaussStep_apply _ _ (thetaGaussianParam_re_pos z)]
  have hlist : ((Finset.univ : Finset (InfinitePlace F × Fin (m + m))).toList.map
      (fun q ↦ (SchwartzMap.gaussian (V := ℝ) (thetaGaussianParam_re_pos z q.1) : ℝ → ℂ) (u q))).prod =
      ∏ q : InfinitePlace F × Fin (m + m),
        (SchwartzMap.gaussian (V := ℝ) (thetaGaussianParam_re_pos z q.1) : ℝ → ℂ) (u q) := by
    rw [list_map_prod_eq_finset_prod _ (Finset.nodup_toList _)]
    simp
  rw [hlist, SchwartzMap.gaussian_apply]
  simp only [SchwartzMap.gaussian_apply, thetaGaussianParam, Real.norm_eq_abs]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  rw [hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp only [Complex.ofReal_mul]
  ring_nf
  simp [Complex.I_sq]

omit [NumberField.IsTotallyReal F] in
theorem thetaGaussian_even {m p : ℕ} (D : ThetaLatticeData m p F) (z : HilbertHalfSpace F)
    (u : LatReal F m) :
    thetaGaussian D z (-u) = thetaGaussian D z u := by
  simp only [thetaGaussian_apply, PiLp.neg_apply, Complex.ofReal_neg, neg_sq]

theorem thetaGaussian_toLat {m p : ℕ} (D : ThetaLatticeData m p F) (z : HilbertHalfSpace F)
    (x : Fin (m + m) → F) :
    thetaGaussian D z (toLat D x) = eF (Q_mat D.G x) z := by
  rw [thetaGaussian_apply, Fintype.prod_prod_type, eF, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  dsimp only
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  have hQ : 2 * realEmb w (Q_mat D.G x) = ∑ j : Fin (m + m), (toLat D x (w, j)) ^ 2 := by
    have hw := D.B_real_eq_dot (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i))
    have hB : realEmb w (2 * Q_mat D.G x) =
        B_mat D.G (fun i ↦ realEmb w (x i)) (fun i ↦ realEmb w (x i)) := by
      rw [two_mul_Q_mat D.G D.hG_symm D.hG_even]
      simp only [B_mat, map_sum, map_mul, map_intCast]
    rw [map_mul, map_ofNat] at hB
    rw [hB, hw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toLat, A_CLE_apply, sigmaLat_apply, Matrix.mulVec_apply, dotProduct, sq]
  have hQC := congrArg Complex.ofReal hQ
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow] at hQC
  linear_combination -(Real.pi : ℂ) * Complex.I * (z w : ℂ) * hQC

theorem fourier_thetaGaussian_swap {m p : ℕ} (D : ThetaLatticeData m p F) (z : HilbertHalfSpace F)
    (ξ : LatReal F m) :
    𝓕 (thetaGaussian D ((swapSL_F (F := F) : GL (Fin 2) F) • z) : LatReal F m → ℂ) ξ =
      (∏ w : InfinitePlace F, (z w : ℂ) ^ (m : ℤ)) * thetaGaussian D z ξ := by
  let τ : HilbertHalfSpace F := (swapSL_F (F := F) : GL (Fin 2) F) • z
  have hτ_val (w : InfinitePlace F) : (τ w : ℂ) = -(z w : ℂ)⁻¹ := swapSL_F_smul z w
  let b (q : InfinitePlace F × Fin (m + m)) : ℂ := -(Real.pi * Complex.I * (τ q.1 : ℂ))
  have hb_full (q : InfinitePlace F × Fin (m + m)) : 0 < (b q).re := by
    simpa [b, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Real.pi_pos] using
      mul_pos Real.pi_pos (τ q.1).im_pos
  let c (q : InfinitePlace F × Fin (m + m)) : ℂ := -2 * Real.pi * Complex.I * (ξ q : ℂ)
  rw [Real.fourier_eq']
  change (∫ u : LatReal F m,
      Complex.exp ((-2 * Real.pi * ⟪u, ξ⟫ : ℝ) * Complex.I) • thetaGaussian D τ u) = _
  rw [← (PiLp.volume_preserving_toLp (InfinitePlace F × Fin (m + m))).integral_comp
      (MeasurableEquiv.toLp 2 (InfinitePlace F × Fin (m + m) → ℝ)).measurableEmbedding
      (fun u : LatReal F m ↦
        Complex.exp ((-2 * Real.pi * ⟪u, ξ⟫ : ℝ) * Complex.I) • thetaGaussian D τ u)]
  have heq_pi :
      (fun y : InfinitePlace F × Fin (m + m) → ℝ ↦
        Complex.exp ((-2 * Real.pi * ⟪WithLp.toLp 2 y, ξ⟫ : ℝ) * Complex.I) •
          thetaGaussian D τ (WithLp.toLp 2 y)) =
      fun y ↦ Complex.exp (-∑ q, b q * (y q : ℂ) ^ 2 + ∑ q, c q * (y q : ℂ)) := by
    ext y
    rw [smul_eq_mul, thetaGaussian_apply, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial]
    have hprod : (∏ q : InfinitePlace F × Fin (m + m),
        Complex.exp (Real.pi * Complex.I * (y q : ℂ) ^ 2 * (τ q.1 : ℂ))) =
        Complex.exp (∑ q : InfinitePlace F × Fin (m + m),
          Real.pi * Complex.I * (y q : ℂ) ^ 2 * (τ q.1 : ℂ)) :=
      (Complex.exp_sum Finset.univ _).symm
    rw [hprod, ← Complex.exp_add]
    congr 1
    simp only [b, c, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib (s := Finset.univ), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [heq_pi, GaussianFourier.integral_cexp_neg_sum_mul_add hb_full c, Fintype.prod_prod_type,
    thetaGaussian_apply, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hz0 : (z w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (z w)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hterm (j : Fin (m + m)) :
      ((Real.pi : ℂ) / b (w, j)) ^ (1 / 2 : ℂ) *
          Complex.exp (c (w, j) ^ 2 / (4 * b (w, j))) =
        (Complex.I * -(z w : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (ξ (w, j) : ℂ) ^ 2 * (z w : ℂ)) := by
    have hc1 : (Real.pi : ℂ) / b (w, j) = Complex.I * -(z w : ℂ) := by
      dsimp [b]; rw [hτ_val w]; field_simp [hpi, hz0, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hc2 : c (w, j) ^ 2 / (4 * b (w, j)) =
        Real.pi * Complex.I * (ξ (w, j) : ℂ) ^ 2 * (z w : ℂ) := by
      dsimp [b, c]; rw [hτ_val w]; field_simp [hpi, hz0, Complex.I_ne_zero]
      ring
    rw [hc1, hc2]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  let cw : ℂ := Complex.I * -(z w : ℂ)
  have hcw0 : cw ≠ 0 := mul_ne_zero Complex.I_ne_zero (neg_ne_zero.mpr hz0)
  have hsq : cw ^ (1 / 2 : ℂ) * cw ^ (1 / 2 : ℂ) = cw := by
    rw [← Complex.cpow_add _ _ hcw0]; norm_num
  have h2m : (cw ^ (1 / 2 : ℂ)) ^ (m + m) = cw ^ m := by
    rw [show m + m = 2 * m by omega, pow_mul, sq, hsq]
  rw [h2m, zpow_natCast]
  calc cw ^ m = (-Complex.I * (z w : ℂ)) ^ m := by congr 1; dsimp [cw]; ring
    _ = (-Complex.I) ^ m * (z w : ℂ) ^ m := mul_pow _ _ _
    _ = (z w : ℂ) ^ m := by rw [D.neg_I_pow_eq_one, one_mul]

theorem trace_eq_sum_realEmb (x : F) :
    (Algebra.trace ℚ F x : ℝ) = ∑ w : InfinitePlace F, realEmb w x := by
  have hC : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F x),
      _root_.trace_eq_sum_embeddings (L := F) ℂ (x := x),
      ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl),
      ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ x),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
      rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
    have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by
      simp [InfinitePlace.mk_embedding]
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
      Finset.sum_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
    rfl
  exact_mod_cast hC

omit [NumberField.IsTotallyReal F] in
lemma circle_coe_prod {ι : Type*} (s : Finset ι) (g : ι → Circle) :
    ((∏ j ∈ s, g j : Circle) : ℂ) = ∏ j ∈ s, (g j : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]

omit [NumberField.IsTotallyReal F] in
lemma integrable_addChar_indicator_sub (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u x₀ : F) :
    Integrable (fun t : 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] u)) : ℂ) *
        (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          (t - algebraMap F 𝔸ᶠ[𝓞 F, F] x₀)) (finiteAdeleHaar F) := by
  let f₁ : (Fin 1 → 𝔸ᶠ[𝓞 F, F]) → ℂ := boxIndicator (n := 1) I (fun _ ↦ x₀)
  have hf₁ : f₁ ∈ TestFn F 1 := boxIndicator_mem_TestFn I (fun _ : Fin 1 ↦ x₀)
  have hf₁_int : Integrable f₁ (muVec F 1) := TestFn.integrable hf₁
  have hind_int : Integrable (fun t : 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
        (t - algebraMap F 𝔸ᶠ[𝓞 F, F] x₀)) (finiteAdeleHaar F) := by
    let heqv : (Fin 1 → 𝔸ᶠ[𝓞 F, F]) ≃ᵐ 𝔸ᶠ[𝓞 F, F] :=
      MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ 𝔸ᶠ[𝓞 F, F])
    have hmp1 : MeasurePreserving heqv (muVec F 1) (finiteAdeleHaar F) :=
      MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 ↦ finiteAdeleHaar F)
    have hcomp : (fun z : Fin 1 → 𝔸ᶠ[𝓞 F, F] ↦
          (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
            (heqv z - algebraMap F 𝔸ᶠ[𝓞 F, F] x₀)) = f₁ := by
      ext z; simp [f₁, boxIndicator, heqv]
    rw [← hcomp] at hf₁_int
    exact (hmp1.integrable_comp_emb heqv.measurableEmbedding).mp hf₁_int
  have hch_cont : Continuous (fun t : 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] u)) : ℂ)) :=
    continuous_subtypeVal.comp
      ((isLocallyConstant_finiteAdeleAddChar (K := F)).comp_continuous
        (Continuous.neg (continuous_id.mul continuous_const))).continuous
  have hch_bd : ∀ t : 𝔸ᶠ[𝓞 F, F],
      ‖(finiteAdeleAddChar F (-(t * algebraMap F 𝔸ᶠ[𝓞 F, F] u)) : ℂ)‖ ≤ 1 := fun t ↦ by simp
  exact hind_int.bdd_mul hch_cont.aestronglyMeasurable (Filter.Eventually.of_forall hch_bd)

end GaussianFourier

end Lib.HilbertModularForms.Silliman.ThetaGeneric
