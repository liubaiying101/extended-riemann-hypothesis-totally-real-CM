module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
import Lib.HilbertGalois.Quaternion.BergmanKernel
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Petersson.ProperAction
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Godement `L¹ → L∞` convergence and `siegelTruncSet` integrability of the Bergman Poincaré kernel

Round-6 shared helper skeleton:
* `hypDistSq1D` and `hypBall`: `GL₂⁺(ℝ)`-invariant hyperbolic ball on `ℍ` / `ℍ^F`.
* `sum_bergmanKernel_pGamma_bound`: uniform `PΓ_c(𝔫)`-sum bound on compact sets `K ⊆ ℍ^F` via
  hyperbolic ball averaging and `ProperSMul` finite overlap.
* `summable_bergmanPoincareKernel_norm`, `bergmanPoincareKernel_weighted_bound_of_fixed_z`,
  `bergmanDiag_norm_bound_siegelTruncSet`, and `integrableOn_bergmanPoincareKernelOn_siegelTruncSet`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `GL₂⁺(ℝ)`-invariant hyperbolic distance squared `|z - w|² / (4 Im(z) Im(w))` on `ℍ`. -/
def hypDistSq1D (z w : UpperHalfPlane) : ℝ :=
  ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (4 * z.im * w.im)

/-- Product hyperbolic ball `{w | ∀ τ, hypDistSq1D (z τ) (w τ) < r}` on `ℍ^F`. -/
def hypBall (z : HilbertHalfSpace F) (r : ℝ) : Set (HilbertHalfSpace F) :=
  {w | ∀ τ : InfinitePlace F, hypDistSq1D (z τ) (w τ) < r}

theorem hypDistSq1D_smul {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ)) (z w : UpperHalfPlane) :
    hypDistSq1D (g • z) (g • w) = hypDistSq1D z w := by
  have hdz := UpperHalfPlane.denom_ne_zero g z; have hdw := UpperHalfPlane.denom_ne_zero g w
  have hnum : ((g • z : UpperHalfPlane) : ℂ) - ((g • w : UpperHalfPlane) : ℂ) =
      (g.det : ℂ) * ((z : ℂ) - (w : ℂ)) / (UpperHalfPlane.denom g z * UpperHalfPlane.denom g w) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, UpperHalfPlane.coe_smul_of_det_pos hg]; field_simp [hdz, hdw]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  have hnorm : ‖((g • z : UpperHalfPlane) : ℂ) - ((g • w : UpperHalfPlane) : ℂ)‖ ^ 2 =
      (g.det : ℝ) ^ 2 * ‖(z : ℂ) - (w : ℂ)‖ ^ 2 /
        (Complex.normSq (UpperHalfPlane.denom g z) * Complex.normSq (UpperHalfPlane.denom g w)) := by
    rw [hnum, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg.le, div_pow, mul_pow,
      norm_mul, mul_pow, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have himz : (g • z).im = (g.det : ℝ) * z.im / Complex.normSq (UpperHalfPlane.denom g z) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
  have himw : (g • w).im = (g.det : ℝ) * w.im / Complex.normSq (UpperHalfPlane.denom g w) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg]
  simp only [hypDistSq1D, hnorm, himz, himw]
  field_simp [hg.ne', z.im_ne_zero, w.im_ne_zero,
    (UpperHalfPlane.normSq_denom_pos g z.im_ne_zero).ne', (UpperHalfPlane.normSq_denom_pos g w.im_ne_zero).ne']

private lemma one_add_hypDistSq1D_eq (z w : UpperHalfPlane) :
    1 + hypDistSq1D z w = ‖(z : ℂ) - conj (w : ℂ)‖ ^ 2 / (4 * z.im * w.im) := by
  have h1 : ‖(z : ℂ) - conj (w : ℂ)‖ ^ 2 = ‖(z : ℂ) - (w : ℂ)‖ ^ 2 + 4 * z.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  rw [hypDistSq1D, h1, add_div, div_self (by positivity : 4 * z.im * w.im ≠ 0), add_comm]

theorem bergmanFactor1D_norm_le_of_hypDistSq1D (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w w' : UpperHalfPlane, hypDistSq1D w w' < r →
      ‖bergmanFactor1D k z w‖ * w.im ^ ((k : ℝ) / 2) ≤
        C * ‖bergmanFactor1D k z w'‖ * w'.im ^ ((k : ℝ) / 2) := by
  refine ⟨(16 * r + 4) ^ ((k : ℝ) / 2), by positivity, fun z w w' hww' ↦ ?_⟩
  have hratio_I (x y : UpperHalfPlane) (hy : hypDistSq1D UpperHalfPlane.I y < r) :
      1 + hypDistSq1D x y ≤ (16 * r + 4) * (1 + hypDistSq1D x UpperHalfPlane.I) := by
    have hny : ‖(y : ℂ) - Complex.I‖ ^ 2 < 4 * y.im * r := by
      rw [hypDistSq1D, UpperHalfPlane.coe_I, UpperHalfPlane.I_im, mul_one, norm_sub_rev] at hy
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * y.im)).mp hy]
    have hny_sq : (y.im - 1) ^ 2 ≤ ‖(y : ℂ) - Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him : ((y : ℂ) - Complex.I).im = y.im - 1 := by simp
      rw [him, ← sq]; linarith [sq_nonneg ((y : ℂ) - Complex.I).re]
    have hy_inv : 1 < (4 * r + 2) * y.im := by nlinarith [sq_nonneg y.im]
    have hxI_sq : 1 ≤ ‖(x : ℂ) + Complex.I‖ ^ 2 := by
      have him : ((x : ℂ) + Complex.I).im = x.im + 1 := by simp
      have h1 : (1 : ℝ) ≤ ‖(x : ℂ) + Complex.I‖ :=
        (by linarith [x.im_pos] : (1 : ℝ) ≤ x.im + 1).trans
          ((le_abs_self _).trans (him ▸ Complex.abs_im_le_norm ((x : ℂ) + Complex.I)))
      nlinarith
    have htri : ‖(x : ℂ) - conj (y : ℂ)‖ ≤ ‖(x : ℂ) + Complex.I‖ + ‖(y : ℂ) - Complex.I‖ := by
      rw [show (x : ℂ) - conj (y : ℂ) = ((x : ℂ) + Complex.I) - conj ((y : ℂ) - Complex.I) by simp [Complex.conj_I]]
      exact (norm_sub_le _ _).trans (by rw [Complex.norm_conj])
    have hsq : ‖(x : ℂ) - conj (y : ℂ)‖ ^ 2 ≤ 2 * ‖(x : ℂ) + Complex.I‖ ^ 2 + 2 * ‖(y : ℂ) - Complex.I‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(x : ℂ) + Complex.I‖ - ‖(y : ℂ) - Complex.I‖)]
    have hmain : ‖(x : ℂ) - conj (y : ℂ)‖ ^ 2 ≤ (16 * r + 4) * y.im * ‖(x : ℂ) + Complex.I‖ ^ 2 := by
      nlinarith [hxI_sq, hny, hy_inv, sq_nonneg ‖(x : ℂ) + Complex.I‖]
    rw [one_add_hypDistSq1D_eq, one_add_hypDistSq1D_eq, UpperHalfPlane.coe_I, UpperHalfPlane.I_im,
      Complex.conj_I, sub_neg_eq_add, mul_one, div_le_iff₀ (by positivity : 0 < 4 * x.im * y.im)]
    have hdiv : (16 * r + 4) * (‖(x : ℂ) + Complex.I‖ ^ 2 / (4 * x.im)) * (4 * x.im * y.im) =
        (16 * r + 4) * y.im * ‖(x : ℂ) + Complex.I‖ ^ 2 := by field_simp [x.im_ne_zero]
    linarith
  let g : GL (Fin 2) ℝ := (w.toSL2R : GL (Fin 2) ℝ)⁻¹
  have hg_det : 0 < (g.det : ℝ) := by simp [g]
  have hgw : g • w = UpperHalfPlane.I := by rw [inv_smul_eq_iff]; exact (UpperHalfPlane.toSL2R_smul_I w).symm
  have hratio : 1 + hypDistSq1D z w' ≤ (16 * r + 4) * (1 + hypDistSq1D z w) := by
    have h1 := hratio_I (g • z) (g • w') (by rw [← hgw, hypDistSq1D_smul hg_det]; exact hww')
    rwa [← hgw, hypDistSq1D_smul hg_det, hypDistSq1D_smul hg_det] at h1
  have hsq (u : UpperHalfPlane) : ‖bergmanFactor1D k z u‖ ^ 2 * u.im ^ k = (z.im * (1 + hypDistSq1D z u))⁻¹ ^ k := by
    have hb : ‖bergmanFactor1D k z u‖ = (2 / ‖(z : ℂ) - conj (u : ℂ)‖) ^ k := by
      rw [bergmanFactor1D, norm_zpow, zpow_neg, zpow_natCast, norm_div, norm_mul, norm_ofNat, Complex.norm_I,
        mul_one, ← inv_pow, inv_div]
    rw [hb, ← pow_mul, mul_comm k 2, pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      one_add_hypDistSq1D_eq, ← mul_pow]; congr 1
    field_simp [z.im_ne_zero, u.im_ne_zero, norm_ne_zero_iff.mpr (sub_conj_ne_zero z u)]
  have hp2 (x : ℝ) (hx : 0 ≤ x) : (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, hp2 _ w.im_pos.le, hp2 _ w'.im_pos.le, hp2 _ (by positivity), hsq w,
    mul_assoc ((16 * r + 4) ^ k), hsq w', ← mul_pow]
  have h1w : 0 < 1 + hypDistSq1D z w := by
    rw [one_add_hypDistSq1D_eq]
    exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_conj_ne_zero z w)))
      (mul_pos (mul_pos (by norm_num) z.im_pos) w.im_pos)
  have h1w' : 0 < 1 + hypDistSq1D z w' := by
    rw [one_add_hypDistSq1D_eq]
    exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_conj_ne_zero z w')))
      (mul_pos (mul_pos (by norm_num) z.im_pos) w'.im_pos)
  refine pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos z.im_pos h1w).le) ?_ k
  rw [mul_inv, mul_inv, mul_left_comm (16 * r + 4)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr z.im_pos.le)
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ h1w h1w']
  linarith [hratio]

private lemma isCompact_box1D {a b c : ℝ} (ha : 0 < a) :
    IsCompact {w : UpperHalfPlane | a ≤ w.im ∧ w.im ≤ b ∧ |w.re| ≤ c} := by
  let R : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc (-c) c ×ˢ Set.Icc a b)
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  have himg : ((↑) : UpperHalfPlane → ℂ) '' {w : UpperHalfPlane | a ≤ w.im ∧ w.im ≤ b ∧ |w.re| ≤ c} = R := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, R, Set.mem_preimage, Set.mem_prod,
      Set.mem_Icc, ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, abs_le]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨⟨hw.2.2.1, hw.2.2.2⟩, hw.1, hw.2.1⟩,
      fun hz ↦ ⟨⟨z, ha.trans_le hz.2.1⟩, ⟨hz.2.1, hz.2.2, hz.1.1, hz.1.2⟩, rfl⟩⟩
  exact himg ▸ Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

private lemma hypBall_volume_const :
    ∃ V : ℝ, 0 < V ∧ ∀ z : HilbertHalfSpace F, volume (hypBall z 1) = ENNReal.ofReal V := by
  let _ := ‹NumberField.IsTotallyReal F›
  let B1 : Set UpperHalfPlane := {w | hypDistSq1D UpperHalfPlane.I w < 1}
  have hcont_I : Continuous (hypDistSq1D UpperHalfPlane.I) :=
    ((continuous_const.sub UpperHalfPlane.continuous_coe).norm.pow 2).div
      (continuous_const.mul UpperHalfPlane.continuous_im) fun w ↦ by positivity
  have hB1_open : IsOpen B1 := isOpen_Iio.preimage hcont_I
  have hB1_pos : 0 < volume B1 := by
    rw [UpperHalfPlane.volume_eq_lintegral]
    have himg_open : IsOpen (((↑) : UpperHalfPlane → ℂ) '' B1) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap B1 hB1_open
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hae := (lintegral_eq_zero_iff (by fun_prop)).mp h0
    have hpos_ae : ∀ᵐ z ∂(volume.restrict (((↑) : UpperHalfPlane → ℂ) '' B1)),
        (0 : ENNReal) < (((1 / ‖z.im‖₊ : NNReal) ^ 2 : NNReal) : ENNReal) := by
      filter_upwards [ae_restrict_mem himg_open.measurableSet] with z hz
      obtain ⟨τ, _, rfl⟩ := hz
      exact ENNReal.coe_pos.mpr (pow_pos (div_pos one_pos (nnNorm_pos.mpr τ.im_ne_zero)) 2)
    have hempty : volume (((↑) : UpperHalfPlane → ℂ) '' B1) = 0 := by
      have hfalse : ∀ᵐ z ∂(volume.restrict (((↑) : UpperHalfPlane → ℂ) '' B1)), False := by
        filter_upwards [hae, hpos_ae] with z hz0 hzp; exact hzp.ne' hz0
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    have hB1_ne : B1.Nonempty := ⟨UpperHalfPlane.I, by simp [B1, hypDistSq1D]⟩
    exact himg_open.measure_ne_zero volume (hB1_ne.image _) hempty
  have hsub : B1 ⊆ {w : UpperHalfPlane | 1 / 6 ≤ w.im ∧ w.im ≤ 6 ∧ |w.re| ≤ 5} := fun w hw ↦ by
    have hny : ‖(w : ℂ) - Complex.I‖ ^ 2 < 4 * w.im := by
      rw [Set.mem_ofPred_eq, hypDistSq1D, UpperHalfPlane.coe_I, UpperHalfPlane.I_im, mul_one, norm_sub_rev] at hw
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * w.im)).mp hw]
    have hsq : w.re ^ 2 + (w.im - 1) ^ 2 = ‖(w : ℂ) - Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hw_sq : w.re ^ 2 + (w.im - 1) ^ 2 < 4 * w.im := hsq ▸ hny
    refine ⟨by nlinarith [sq_nonneg w.re, sq_nonneg w.im], ?_, ?_⟩
    · have : w.im ^ 2 < 6 * w.im := by nlinarith [sq_nonneg w.re]
      nlinarith [w.im_pos]
    · have : w.re ^ 2 < 25 := by nlinarith [sq_nonneg (w.im - 1), w.im_pos]
      rw [abs_le]; constructor <;> nlinarith
  have hB1_lt : volume B1 < ⊤ := (measure_mono hsub).trans_lt (isCompact_box1D (by norm_num)).measure_lt_top
  let V : ℝ := ((volume B1) ^ Fintype.card (InfinitePlace F)).toReal
  refine ⟨V, ENNReal.toReal_pos (pow_ne_zero _ hB1_pos.ne') (ENNReal.pow_lt_top hB1_lt).ne, fun z ↦ ?_⟩
  rw [show hypBall z 1 = Set.univ.pi fun τ ↦ {x | hypDistSq1D (z τ) x < 1} by ext x; simp [hypBall], volume_pi_pi]
  have hτ (τ : InfinitePlace F) : volume {x : UpperHalfPlane | hypDistSq1D (z τ) x < 1} = volume B1 := by
    let g : GL (Fin 2) ℝ := (z τ).toSL2R
    have hpre : {x : UpperHalfPlane | hypDistSq1D (z τ) x < 1} = (fun x : UpperHalfPlane ↦ g⁻¹ • x) ⁻¹' B1 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B1]
      have h1 := hypDistSq1D_smul (g := g⁻¹) (by simp [g]) (z τ) x
      have h2 : g⁻¹ • (z τ) = UpperHalfPlane.I := by
        rw [inv_smul_eq_iff]; exact (UpperHalfPlane.toSL2R_smul_I (z τ)).symm
      rw [← h1, h2]
    rw [hpre, (measurePreserving_smul g⁻¹ volume).measure_preimage hB1_open.measurableSet.nullMeasurableSet]
  simp_rw [hτ, Finset.prod_const, Finset.card_univ]
  exact (ENNReal.ofReal_toReal (ENNReal.pow_lt_top hB1_lt).ne).symm

lemma projGamma_smul_val (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (u : HilbertHalfSpace F) :
    δ • u = δ.out.1 • u ∧ δ⁻¹ • u = δ.out.1⁻¹ • u := by
  have hsm (v : HilbertHalfSpace F) : δ • v = δ.out.1 • v := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  exact ⟨hsm u, by rw [inv_smul_eq_iff, hsm, smul_inv_smul]⟩

private lemma sum_bergmanKernel_pGamma_finset_bound (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {K : Set (HilbertHalfSpace F)}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ (w : HilbertHalfSpace F) (s : Finset (projGamma P 𝔫 c)),
      (∑ δ ∈ s, ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2)) *
        (prodIm w) ^ ((k : ℝ) / 2) ≤ M := by
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := bergmanFactor1D_norm_le_of_hypDistSq1D k one_pos
  obtain ⟨V, hV_pos, hV_eq⟩ := hypBall_volume_const (F := F)
  have hKτ (τ : InfinitePlace F) : ∃ y₁ y₂ R₁ : ℝ, 0 < y₁ ∧ ∀ z ∈ K,
      y₁ ≤ (z τ).im ∧ (z τ).im ≤ y₂ ∧ |(z τ).re| ≤ R₁ := by
    have hKc := hK.image (continuous_apply τ); have hne := hKne.image (fun z : HilbertHalfSpace F ↦ z τ)
    obtain ⟨u₁, -, hu₁⟩ := hKc.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨u₂, -, hu₂⟩ := hKc.exists_isMaxOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨u₃, -, hu₃⟩ := hKc.exists_isMaxOn hne (_root_.continuous_abs.comp UpperHalfPlane.continuous_re).continuousOn
    exact ⟨u₁.im, u₂.im, |u₃.re|, u₁.im_pos, fun z hz ↦ ⟨hu₁ ⟨z, hz, rfl⟩, hu₂ ⟨z, hz, rfl⟩, hu₃ ⟨z, hz, rfl⟩⟩⟩
  choose y₁ y₂ R₁ hy₁_pos hy_bd using hKτ
  let K' : Set (HilbertHalfSpace F) :=
    Set.univ.pi fun τ ↦ {x : UpperHalfPlane | y₁ τ / 6 ≤ x.im ∧ x.im ≤ 6 * y₂ τ ∧ |x.re| ≤ R₁ τ + 5 * y₂ τ}
  have hK'_cpt : IsCompact K' := isCompact_univ_pi fun τ ↦ isCompact_box1D (by have := hy₁_pos τ; positivity)
  have hball_sub : ∀ z ∈ K, hypBall z 1 ⊆ K' := fun z hz x hx τ _ ↦ by
    have hny : ‖((x τ : ℂ) - (z τ : ℂ))‖ ^ 2 < 4 * (z τ).im * (x τ).im := by
      have hxz := hx τ; rw [hypDistSq1D, norm_sub_rev] at hxz
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * (z τ).im * (x τ).im)).mp hxz]
    have hxy_sq : ((x τ).re - (z τ).re) ^ 2 + ((x τ).im - (z τ).im) ^ 2 < 4 * (z τ).im * (x τ).im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hny; simpa [← sq] using hny
    obtain ⟨hz1, hz2, hz3⟩ := hy_bd τ z hz
    have hxim_ge : y₁ τ / 6 ≤ (x τ).im := by
      have : (z τ).im ^ 2 < 6 * (z τ).im * (x τ).im := by nlinarith [sq_nonneg ((x τ).re - (z τ).re), sq_nonneg (x τ).im]
      have : (z τ).im < 6 * (x τ).im := by nlinarith [(z τ).im_pos]
      linarith
    have hxim_le : (x τ).im ≤ 6 * y₂ τ := by
      have : (x τ).im ^ 2 < 6 * (z τ).im * (x τ).im := by nlinarith [sq_nonneg ((x τ).re - (z τ).re), sq_nonneg (z τ).im]
      have : (x τ).im < 6 * (z τ).im := by nlinarith [(x τ).im_pos]
      linarith
    have hxre_le : |(x τ).re| ≤ R₁ τ + 5 * y₂ τ := by
      have : ((x τ).re - (z τ).re) ^ 2 < 24 * (z τ).im ^ 2 := by nlinarith [sq_nonneg ((x τ).im - (z τ).im), (z τ).im_pos]
      have hdiff' : |(x τ).re - (z τ).re| ≤ 5 * (z τ).im := by rw [abs_le]; constructor <;> nlinarith [(z τ).im_pos]
      calc |(x τ).re| = |((x τ).re - (z τ).re) + (z τ).re| := by ring_nf
        _ ≤ |(x τ).re - (z τ).re| + |(z τ).re| := abs_add_le _ _
        _ ≤ 5 * (z τ).im + R₁ τ := add_le_add hdiff' hz3
        _ ≤ R₁ τ + 5 * y₂ τ := by linarith
    exact ⟨hxim_ge, hxim_le, hxre_le⟩
  let Γ := PGammaAt (K1 𝔫) (componentRep P c)
  let _ : TopologicalSpace Γ := ⊥; have : DiscreteTopology Γ := ⟨rfl⟩
  have : ProperSMul Γ (HilbertHalfSpace F) :=
    properSMul_PGammaAt_of_isCompact (isCompact_level1 F 𝔫.1) (componentRep P c)
  have hS_fin_Γ : {q : Γ | ((fun y ↦ q • y) '' K' ∩ K').Nonempty}.Finite :=
    (ProperSMul.isCompact_setOfPred_inter_nonempty hK'_cpt hK'_cpt).finite_of_discrete
  let e := projGammaEquivPGammaAt P 𝔫 c
  have hS_fin : {q : projGamma P 𝔫 c | ((fun y ↦ q • y) '' K' ∩ K').Nonempty}.Finite := by
    refine (hS_fin_Γ.preimage e.injective.injOn).subset fun q ⟨x, ⟨y, hy, hyx⟩, hx2⟩ ↦
      ⟨x, ⟨y, hy, (projGammaEquivPGammaAt_smul P 𝔫 c q y).trans hyx⟩, hx2⟩
  let N : ℕ := hS_fin.toFinset.card; let C_g : ℝ := C₁ ^ Fintype.card (InfinitePlace F)
  let M : ℝ := (C_g * (N : ℝ) / V) * (2 * ((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ Fintype.card (InfinitePlace F)
  have hk3 : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ 2 * ((k : ℝ) - 1) / ((k : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    positivity
  refine ⟨M, hM_nn, fun z hz w s ↦ ?_⟩
  have hball_eq (δ : projGamma P 𝔫 c) : hypBall (δ • z) 1 = (fun x ↦ δ • x) '' hypBall z 1 := by
    ext x
    have hδ_pos := ((mem_Gamma_iff P 𝔫 c).mp δ.out.2).1
    refine ⟨fun hx ↦ ⟨δ⁻¹ • x, fun τ ↦ ?_, smul_inv_smul _ _⟩, fun ⟨y, hy, hyx⟩ τ ↦ ?_⟩
    · rw [(projGamma_smul_val P 𝔫 c δ x).2, HilbertModularForms.smul_apply,
        ← hypDistSq1D_smul (toGLReal_det_pos hδ_pos τ) (z τ) (toGLReal τ δ.out.1⁻¹ • x τ)]
      simpa [(projGamma_smul_val P 𝔫 c δ z).1, HilbertModularForms.smul_apply, map_inv, smul_inv_smul] using hx τ
    · dsimp only at hyx
      rw [← hyx, (projGamma_smul_val P 𝔫 c δ z).1, (projGamma_smul_val P 𝔫 c δ y).1,
        HilbertModularForms.smul_apply, HilbertModularForms.smul_apply,
        hypDistSq1D_smul (toGLReal_det_pos hδ_pos τ)]
      exact hy τ
  have hoverlap (x' : HilbertHalfSpace F) :
      (s.filter fun δ : projGamma P 𝔫 c ↦ x' ∈ hypBall (δ • z) 1).card ≤ N := by
    by_cases hne : (s.filter fun δ : projGamma P 𝔫 c ↦ x' ∈ hypBall (δ • z) 1).Nonempty
    · obtain ⟨δ₀, hδ₀⟩ := hne
      have hδ₀_in : δ₀⁻¹ • x' ∈ K' := by
        obtain ⟨y, hy, hyx⟩ := (hball_eq δ₀) ▸ (Finset.mem_filter.mp hδ₀).2
        rw [← hyx, inv_smul_smul]; exact hball_sub z hz hy
      refine (Finset.card_le_card_of_injOn (fun δ ↦ δ⁻¹ * δ₀) (fun δ hδ ↦ ?_)
        fun _ _ _ _ h ↦ inv_injective (mul_right_cancel h)).trans (le_refl N)
      have hδ_in : δ⁻¹ • x' ∈ K' := by
        obtain ⟨y, hy, hyx⟩ := (hball_eq δ) ▸ (Finset.mem_filter.mp hδ).2
        rw [← hyx, inv_smul_smul]; exact hball_sub z hz hy
      exact hS_fin.mem_toFinset.mpr ⟨δ⁻¹ • x', ⟨δ₀⁻¹ • x', hδ₀_in, (mul_smul _ _ _).trans (by rw [smul_inv_smul])⟩, hδ_in⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  let g_w : HilbertHalfSpace F → ℝ := fun x' ↦ ‖bergmanKernel F k w x'‖ * (prodIm x') ^ ((k : ℝ) / 2)
  have hg_w_int : Integrable g_w volume := integrable_bergmanKernel_norm k hk w
  have hpt (δ : projGamma P 𝔫 c) (x' : HilbertHalfSpace F) (hx' : x' ∈ hypBall (δ • z) 1) :
      ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2) ≤ C_g * g_w x' := by
    have hprod0 : ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (w τ) ((δ • z) τ)‖ * ((δ • z) τ).im ^ ((k : ℝ) / 2)) ≤
        ∏ τ : InfinitePlace F, (C₁ * (‖bergmanFactor1D k (w τ) (x' τ)‖ * (x' τ).im ^ ((k : ℝ) / 2))) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))
        fun τ _ ↦ by simpa [mul_assoc] using hC₁ (w τ) ((δ • z) τ) (x' τ) (hx' τ)
    have hprod : ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (w τ) ((δ • z) τ)‖ * ((δ • z) τ).im ^ ((k : ℝ) / 2)) ≤
        C_g * ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (w τ) (x' τ)‖ * (x' τ).im ^ ((k : ℝ) / 2)) := by
      simpa [C_g, Finset.prod_const, Finset.card_univ] using
        hprod0.trans_eq (Finset.prod_mul_distrib (f := fun _ : InfinitePlace F ↦ C₁)
          (g := fun τ ↦ ‖bergmanFactor1D k (w τ) (x' τ)‖ * (x' τ).im ^ ((k : ℝ) / 2)))
    have hrpow (u : HilbertHalfSpace F) : (prodIm u) ^ ((k : ℝ) / 2) = ∏ τ : InfinitePlace F, (u τ).im ^ ((k : ℝ) / 2) :=
      prod_rpow_eq _ _ (fun τ _ ↦ (u τ).im_pos.le) _
    have hns : ‖bergmanKernel F k (δ • z) w‖ = ‖bergmanKernel F k w (δ • z)‖ := by
      rw [← bergmanKernel_conj_symm, Complex.norm_conj]
    dsimp only [g_w]
    rw [hns, bergmanKernel, bergmanKernel, norm_mul, norm_pow, norm_prod, norm_mul, norm_pow, norm_prod,
      hrpow (δ • z), hrpow x', mul_assoc, ← Finset.prod_mul_distrib, mul_assoc (‖_‖ ^ _), ← Finset.prod_mul_distrib]
    calc _ ≤ ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card (InfinitePlace F) *
          (C_g * ∏ τ, ‖bergmanFactor1D k (w τ) (x' τ)‖ * (x' τ).im ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have hB_meas (δ : projGamma P 𝔫 c) : MeasurableSet (hypBall (δ • z) 1) := by
    rw [show hypBall (δ • z) 1 = ⋂ τ, (fun x : HilbertHalfSpace F ↦ hypDistSq1D ((δ • z) τ) (x τ)) ⁻¹' Set.Iio 1 by ext; simp [hypBall]]
    refine MeasurableSet.iInter fun τ ↦ measurableSet_lt ?_ measurable_const
    exact (((continuous_const.sub (UpperHalfPlane.continuous_coe.comp (continuous_apply τ))).norm.pow 2).div
      (continuous_const.mul (UpperHalfPlane.continuous_im.comp (continuous_apply τ))) fun x ↦
        mul_ne_zero (mul_ne_zero (by norm_num) ((δ • z) τ).im_ne_zero) (x τ).im_ne_zero).measurable
  have hsum_step : V * ∑ δ ∈ s, ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2) ≤
      C_g * (N : ℝ) * ∫ x', g_w x' ∂volume := by
    rw [Finset.mul_sum]
    calc ∑ δ ∈ s, V * (‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2))
        ≤ ∑ δ ∈ s, C_g * ∫ x', (hypBall (δ • z) 1).indicator g_w x' ∂volume := Finset.sum_le_sum fun δ _ ↦ by
          calc V * (‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2))
              = ∫ _ in hypBall (δ • z) 1, ‖bergmanKernel F k (δ • z) w‖ *
                  (prodIm (δ • z)) ^ ((k : ℝ) / 2) ∂volume := by
                rw [setIntegral_const, Measure.real_def, hV_eq (δ • z), ENNReal.toReal_ofReal hV_pos.le, smul_eq_mul]
            _ ≤ ∫ x' in hypBall (δ • z) 1, C_g * g_w x' ∂volume :=
                setIntegral_mono_on (integrableOn_const (hs := by rw [hV_eq]; exact ENNReal.ofReal_ne_top))
                  ((hg_w_int.const_mul C_g).integrableOn) (hB_meas δ) fun x' hx' ↦ hpt δ x' hx'
            _ = C_g * ∫ x', (hypBall (δ • z) 1).indicator g_w x' ∂volume := by
                rw [integral_const_mul, integral_indicator (hB_meas δ)]
      _ = C_g * ∫ x', ∑ δ ∈ s, (hypBall (δ • z) 1).indicator g_w x' ∂volume := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun δ _ ↦ hg_w_int.indicator (hB_meas δ)]
      _ ≤ C_g * ∫ x', (N : ℝ) * g_w x' ∂volume :=
          mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun δ _ ↦ hg_w_int.indicator (hB_meas δ))
            (hg_w_int.const_mul (N : ℝ)) fun x' ↦ by
            have hind : ∑ δ ∈ s, (hypBall (δ • z) 1).indicator g_w x' =
                ∑ δ ∈ s, (if x' ∈ hypBall (δ • z) 1 then (1 : ℝ) else 0) * g_w x' :=
              Finset.sum_congr rfl fun δ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp
            rw [hind, ← Finset.sum_mul, Finset.sum_boole]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hoverlap x'))
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (prod_im_pos _).le _))) (pow_nonneg hC₁_pos.le _)
      _ = C_g * (N : ℝ) * ∫ x', g_w x' ∂volume := by rw [integral_const_mul]; ring
  have hw_pos : 0 < (prodIm w) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (prod_im_pos w) _
  have hle_div : ∑ δ ∈ s, ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2) ≤
      (C_g * (N : ℝ) / V) * ∫ x', g_w x' ∂volume := by
    calc ∑ δ ∈ s, ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2)
        = (V * ∑ δ ∈ s, ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2)) / V := by
          field_simp [hV_pos.ne']
      _ ≤ (C_g * (N : ℝ) * ∫ x', g_w x' ∂volume) / V := div_le_div_of_nonneg_right hsum_step hV_pos.le
      _ = (C_g * (N : ℝ) / V) * ∫ x', g_w x' ∂volume := by ring
  calc (∑ δ ∈ s, ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2)) * (prodIm w) ^ ((k : ℝ) / 2)
      ≤ ((C_g * (N : ℝ) / V) * ∫ x', g_w x' ∂volume) * (prodIm w) ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hle_div hw_pos.le
    _ = (C_g * (N : ℝ) / V) * ((prodIm w) ^ ((k : ℝ) / 2) * ∫ x', g_w x' ∂volume) := by ring
    _ = M := by rw [integral_bergmanKernel_norm k hk w]

theorem sum_bergmanKernel_pGamma_bound (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {K : Set (HilbertHalfSpace F)}
    (hK : IsCompact K) :
    (∀ z w : HilbertHalfSpace F, Summable fun δ : projGamma P 𝔫 c ↦
      ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ w : HilbertHalfSpace F,
        (∑' δ : projGamma P 𝔫 c,
          ‖bergmanKernel F k (δ • z) w‖ * (prodIm (δ • z)) ^ ((k : ℝ) / 2)) *
          (prodIm w) ^ ((k : ℝ) / 2) ≤ M := by
  refine ⟨fun z w ↦ ?_, ?_⟩
  · obtain ⟨Mz, _, hMz⟩ := sum_bergmanKernel_pGamma_finset_bound P hk 𝔫 c isCompact_singleton (Set.singleton_nonempty z)
    exact summable_of_sum_le (fun δ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (prod_im_pos _).le _))
      fun s ↦ (le_div_iff₀ (Real.rpow_pos_of_pos (prod_im_pos w) _)).mpr (hMz z (Set.mem_singleton z) w s)
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun z hz ↦ absurd hz (Set.notMem_empty z)⟩
    · obtain ⟨M, hM0, hM⟩ := sum_bergmanKernel_pGamma_finset_bound P hk 𝔫 c hK hKne
      refine ⟨M, hM0, fun z hz w ↦ ?_⟩
      have hw_pos : 0 < (prodIm w) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (prod_im_pos w) _
      exact (le_div_iff₀ hw_pos).mp (Real.tsum_le_of_sum_le
        (fun δ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (prod_im_pos _).le _))
        fun s ↦ (le_div_iff₀ hw_pos).mpr (hM z hz w s))


end Lib.HilbertGalois
