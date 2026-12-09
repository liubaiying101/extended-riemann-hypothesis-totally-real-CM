module

public import Lib.HilbertGalois.Quaternion.IndefPeterssonInner
public import Lib.HilbertGalois.Quaternion.IndefPoincareConv
import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma poincareIndefComp_holomorphic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (q'' : IndefDoubleCoset D τ₀ K) (idx : IndefWeightIdx τ₀ w) :
    DifferentiableOn ℂ
      (fun y : ℂ ↦ poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α q'' (UpperHalfPlane.ofComplex y) idx)
      {y : ℂ | 0 < y.im} := by
  let _ := indefProjGammaAction D τ₀ hsplit K q''.out
  let Q := D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K
  let c_k : ℂ := (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)
  let A_γ (γ : Q) : ℂ :=
    let g_γ := D.toGL2Real τ₀ hsplit γ.out.1
    let det_γ : ℝ := realEmb τ₀ (D.nrd γ.out.1.val)
    ((finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) : ℝ) : ℂ) *
      conj (φ (q'⁻¹ * D.diagEmb γ.out.1 * q''.out) * c_k *
        ((det_γ : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
        (indefWeightScale D τ₀ w γ.out.1 : ℂ)) *
      ((det_γ : ℂ) ^ (-(w.k τ₀ : ℤ))) *
      (conj ((UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ))))⁻¹ *
      D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α) idx
  let gTerm (γ : Q) (y : ℂ) : ℂ :=
    let w_γ := (D.toGL2Real τ₀ hsplit γ.out.1)⁻¹ • z
    A_γ γ * ((y - conj (w_γ : ℂ)) / (2 * Complex.I)) ^ (-(w.k τ₀ : ℤ))
  have hgTerm_eq (γ : Q) {y : ℂ} (hy : 0 < y.im) :
      gTerm γ y = poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out (UpperHalfPlane.ofComplex y) idx := by
    let yH := UpperHalfPlane.ofComplex y
    have hyH : (yH : ℂ) = y := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hy)
    let g_γ := D.toGL2Real τ₀ hsplit γ.out.1
    let det_γ : ℝ := realEmb τ₀ (D.nrd γ.out.1.val)
    have hdet_pos : 0 < (g_γ.det : ℝ) := toGL2Real_det_pos D τ₀ hsplit γ.out.2
    have hdet_eq : (g_γ.det : ℝ) = det_γ := by
      change (Classical.choice hsplit (quatMap (realEmb τ₀) γ.out.1.val)).det = _
      rw [algEquiv_det_eq_quatNrd']; simp [det_γ, QuatAlg.nrd, quatNrd, quatMap]
    have hsmul := bergmanFactor1D_smul (w.k τ₀) hdet_pos yH (g_γ⁻¹ • z)
    rw [smul_inv_smul, hdet_eq] at hsmul
    have hdet_C_ne : (det_γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt γ.out.2)
    have hden1_ne : conj ((UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ))) ≠ 0 :=
      (map_ne_zero _).mpr (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))
    have hdet_half : (((det_γ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ)) *
        conj (((det_γ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ)) = (det_γ : ℂ) ^ (w.k τ₀ : ℤ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add γ.out.2, add_halves,
        Real.rpow_natCast, Complex.ofReal_pow, zpow_natCast]
    have hbg_eq : (UpperHalfPlane.denom g_γ yH) ^ (-(w.k τ₀ : ℤ)) *
        conj (bergmanFactor1D (w.k τ₀) z (g_γ • yH)) =
        ((det_γ : ℂ) ^ (-(w.k τ₀ : ℤ))) *
          (conj ((UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ))))⁻¹ *
          bergmanFactor1D (w.k τ₀) yH (g_γ⁻¹ • z) := by
      rw [bergmanFactor1D_conj_symm]
      have hsm' : bergmanFactor1D (w.k τ₀) (g_γ • yH) z *
          ((UpperHalfPlane.denom g_γ yH) ^ (-(w.k τ₀ : ℤ))) *
          conj ((UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ))) *
          (det_γ : ℂ) ^ (w.k τ₀ : ℤ) =
          bergmanFactor1D (w.k τ₀) yH (g_γ⁻¹ • z) := by
        calc _ = bergmanFactor1D (w.k τ₀) (g_γ • yH) z *
                ((((det_γ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g_γ yH) ^ (-(w.k τ₀ : ℤ))) *
                  conj (((det_γ ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ) *
                    (UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ)))) := by
              simp only [map_mul]; rw [← hdet_half]; ring
          _ = _ := by rw [← mul_assoc]; exact hsmul
      have hdz : (det_γ : ℂ) ^ (w.k τ₀ : ℤ) ≠ 0 := zpow_ne_zero _ hdet_C_ne
      calc (UpperHalfPlane.denom g_γ yH) ^ (-(w.k τ₀ : ℤ)) * bergmanFactor1D (w.k τ₀) (g_γ • yH) z
          = (bergmanFactor1D (w.k τ₀) (g_γ • yH) z *
                ((UpperHalfPlane.denom g_γ yH) ^ (-(w.k τ₀ : ℤ))) *
                conj ((UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ))) *
                (det_γ : ℂ) ^ (w.k τ₀ : ℤ)) *
              ((det_γ : ℂ) ^ (w.k τ₀ : ℤ))⁻¹ *
              (conj ((UpperHalfPlane.denom g_γ ((g_γ⁻¹ • z : UpperHalfPlane) : ℂ)) ^ (-(w.k τ₀ : ℤ))))⁻¹ := by
            field_simp [hdz, hden1_ne]
        _ = _ := by rw [hsm']; simp only [zpow_neg]; ring
    have hbg_y : bergmanFactor1D (w.k τ₀) yH (g_γ⁻¹ • z) =
        ((y - conj (((g_γ⁻¹ • z : UpperHalfPlane) : ℂ))) / (2 * Complex.I)) ^ (-(w.k τ₀ : ℤ)) := by
      simp only [bergmanFactor1D, hyH]
    dsimp only [gTerm, A_γ, poincareRawTerm]
    rw [Pi.smul_apply, smul_eq_mul, ← hbg_y]
    have hconj_scale : conj ((indefWeightScale D τ₀ w γ.out.1 : ℝ) : ℂ) =
        ((indefWeightScale D τ₀ w γ.out.1 : ℝ) : ℂ) := Complex.conj_ofReal _
    calc _ = ((finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) : ℝ) : ℂ) *
            (conj (φ (q'⁻¹ * D.diagEmb γ.out.1 * q''.out) * c_k *
                ((det_γ : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
                (indefWeightScale D τ₀ w γ.out.1 : ℂ))) *
            ((UpperHalfPlane.denom g_γ yH) ^ (-(w.k τ₀ : ℤ)) *
              conj (bergmanFactor1D (w.k τ₀) z (g_γ • yH))) *
            D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α) idx := by
          rw [hbg_eq]; ring
      _ = _ := by
          simp only [map_mul, Complex.conj_conj, hconj_scale]
          ring
  have hcongr : Set.EqOn
      (fun y : ℂ ↦ ∑' γ : Q, gTerm γ y)
      (fun y : ℂ ↦ poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α q'' (UpperHalfPlane.ofComplex y) idx)
      {y : ℂ | 0 < y.im} := fun y hy ↦ by
    have hsumm : Summable fun γ : Q ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out
        (UpperHalfPlane.ofComplex y) :=
      Summable.of_norm (poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
        q' q'' z (UpperHalfPlane.ofComplex y) α)
    dsimp only [poincareIndefComp]
    rw [Pi.tsum_apply hsumm]
    exact tsum_congr fun γ ↦ hgTerm_eq γ hy
  refine DifferentiableOn.congr (fun y₀ hy₀ ↦ ?_) hcongr.symm
  let m : ℝ := y₀.im / 2
  have hm_pos : 0 < m := half_pos hy₀
  have hball_im : ∀ y ∈ Metric.ball y₀ m, m < y.im := fun y hy ↦ by
    have hdiff := (Complex.abs_im_le_norm (y - y₀)).trans_lt (mem_ball_iff_norm.mp hy)
    rw [Complex.sub_im] at hdiff
    dsimp only [m] at hdiff ⊢
    linarith [(abs_lt.mp hdiff).1]
  have hball_sub : Metric.ball y₀ m ⊆ {y : ℂ | 0 < y.im} := fun y hy ↦ hm_pos.trans (hball_im y hy)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := bergmanFactor1D_norm_le_of_hypDistSq1D (w.k τ₀) one_pos
  let y₀H : UpperHalfPlane := UpperHalfPlane.ofComplex y₀
  let e := plusGroupQuotEquiv D τ₀ K q''.out
  let C_ball : ℝ := C₁ * (y₀H.im / m) ^ ((w.k τ₀ : ℝ) / 2)
  have hC_ball_nn : 0 ≤ C_ball := mul_nonneg hC₁_pos.le (Real.rpow_nonneg (div_nonneg y₀H.im_pos.le hm_pos.le) _)
  let B_y₀ (γ : Q) : ℝ := poincareBoundTerm D τ₀ hsplit w k₀ K φ q' q'' z y₀H (e.symm γ).1 (e.symm γ).2
  have hB_y₀_summ : Summable B_y₀ :=
    (summable_poincareBoundTerm D τ₀ hsplit hcurve hg w hw₀ k₀ K hopen hcpt hφ q' q'' z y₀H).comp_injective
      e.symm.injective
  have hball_term (γ : Q) {y : ℂ} (hy : y ∈ Metric.ball y₀ m) :
      ‖gTerm γ y‖ ≤ C_ball * B_y₀ γ := by
    let yH := UpperHalfPlane.ofComplex y
    have hy_im : 0 < y.im := hball_sub hy
    have hnorm_idx : ‖gTerm γ y‖ ≤ ‖poincareRawTerm D τ₀ hsplit w k₀ φ q' q''.out z α γ.out yH‖ := by
      rw [hgTerm_eq γ hy_im]; exact norm_le_pi_norm _ idx
    have hhyp : hypDistSq1D yH y₀H < 1 := by
      have hyH_coe : (yH : ℂ) = y := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hy_im)
      have hy₀H_coe : (y₀H : ℂ) = y₀ := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hy₀)
      have hyH_im : yH.im = y.im := by rw [← UpperHalfPlane.coe_im, hyH_coe]
      have hy₀H_im : y₀H.im = y₀.im := by rw [← UpperHalfPlane.coe_im, hy₀H_coe]
      rw [hypDistSq1D, hyH_coe, hy₀H_coe, hyH_im, hy₀H_im]
      have hd : ‖y - y₀‖ < m := mem_ball_iff_norm.mp hy
      have hsq : ‖y - y₀‖ ^ 2 < m ^ 2 := by nlinarith [norm_nonneg (y - y₀)]
      have hym : m < y.im := hball_im y hy
      have hy₀_pos : 0 < y₀.im := hy₀
      rw [div_lt_one (mul_pos (mul_pos (by norm_num) hy_im) hy₀_pos)]
      dsimp only [m] at hsq hym ⊢
      nlinarith [hy₀_pos, hym]
    let q₀ := (e.symm γ).1
    let δ := (e.symm γ).2
    have hγ_eq : e (q₀, δ) = γ := e.apply_symm_apply γ
    have hraw := poincareRawTerm_norm_le D τ₀ hsplit hcurve w k₀ hconst hw K hcpt hφ
      q' q''.out z α q₀ δ yH
    rw [show plusGroupQuotEquiv D τ₀ K q''.out (q₀, δ) = γ from hγ_eq] at hraw
    have hhyp_δ : hypDistSq1D ((D.toGL2Real τ₀ hsplit δ.out.1.1) • yH)
        ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y₀H) < 1 := by
      rwa [hypDistSq1D_smul (toGL2Real_det_pos D τ₀ hsplit δ.out.1.2)]
    have hbg_le := hC₁ ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)
      ((D.toGL2Real τ₀ hsplit δ.out.1.1) • yH) ((D.toGL2Real τ₀ hsplit δ.out.1.1) • y₀H) hhyp_δ
    have him_le : yH.im ^ (-((w.k τ₀ : ℝ) / 2)) ≤ (y₀H.im / m) ^ ((w.k τ₀ : ℝ) / 2) *
        y₀H.im ^ (-((w.k τ₀ : ℝ) / 2)) := by
      have hm_le : m ≤ yH.im := by
        simpa [yH, UpperHalfPlane.ofComplex_apply_of_im_pos hy_im] using (hball_im y hy).le
      have h1 : yH.im ^ (-((w.k τ₀ : ℝ) / 2)) ≤ m ^ (-((w.k τ₀ : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hm_le (neg_nonpos.mpr (by positivity))
      have h2 : (y₀H.im / m) ^ ((w.k τ₀ : ℝ) / 2) * y₀H.im ^ (-((w.k τ₀ : ℝ) / 2)) =
          m ^ (-((w.k τ₀ : ℝ) / 2)) := by
        rw [Real.div_rpow y₀H.im_pos.le hm_pos.le, Real.rpow_neg y₀H.im_pos.le,
          Real.rpow_neg hm_pos.le]
        have hy₀_pos : 0 < y₀H.im ^ ((w.k τ₀ : ℝ) / 2) := Real.rpow_pos_of_pos y₀H.im_pos _
        field_simp [hy₀_pos.ne']
      exact h2 ▸ h1
    refine hnorm_idx.trans (hraw.trans ?_)
    have hpre_nn : 0 ≤ indefWeightNormConst D τ₀ w * finIdeleNorm (D.adelicNrd q''.out) ^ (2 - k₀) *
        ‖φ (q'⁻¹ * D.diagEmb q₀.out.1 * q''.out)‖ *
        ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ *
        (finIdeleNorm (D.adelicNrd (D.diagEmb q₀.out.1))) ^ (((2 : ℝ) - (k₀ : ℝ)) / 2) *
        ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
        z.im ^ (-((w.k τ₀ : ℝ) / 2)) := by
      have h0 := (indefWeightNormConst_pos D τ₀ w).le
      have hf1 := (finIdeleNorm_pos (D.adelicNrd q''.out)).le
      have hf2 := (finIdeleNorm_pos (D.adelicNrd (D.diagEmb q₀.out.1))).le
      have him1 := (UpperHalfPlane.im_pos ((D.toGL2Real τ₀ hsplit q₀.out.1)⁻¹ • z)).le
      have him2 := z.im_pos.le
      positivity
    have h1 := mul_le_mul_of_nonneg_left him_le hpre_nn
    have h2 := mul_le_mul h1 (by simpa [mul_assoc] using hbg_le)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))
      (mul_nonneg hpre_nn (mul_nonneg (Real.rpow_nonneg (div_nonneg y₀H.im_pos.le hm_pos.le) _)
        (Real.rpow_nonneg y₀H.im_pos.le _)))
    refine h2.trans_eq ?_
    dsimp only [C_ball, B_y₀, poincareBoundTerm]
    ring
  let L (γ : Q) (y : ℂ) : ℂ := -(w.k τ₀ : ℂ) / (y - conj (((D.toGL2Real τ₀ hsplit γ.out.1)⁻¹ • z : UpperHalfPlane) : ℂ)) * gTerm γ y
  have hL_deriv (γ : Q) {y : ℂ} (hy : 0 < y.im) : HasDerivAt (gTerm γ) (L γ y) y := by
    let w_γ := (D.toGL2Real τ₀ hsplit γ.out.1)⁻¹ • z
    have hsub_ne : y - conj (w_γ : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add,
        UpperHalfPlane.coe_im] at him
      linarith [hy, w_γ.im_pos]
    have hdiv_ne : (y - conj (w_γ : ℂ)) / (2 * Complex.I) ≠ 0 :=
      div_ne_zero hsub_ne (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hf₁ : HasDerivAt (fun t : ℂ ↦ (t - conj (w_γ : ℂ)) / (2 * Complex.I)) (1 / (2 * Complex.I)) y :=
      ((hasDerivAt_id y).sub_const _).div_const _
    have hzpow := ((hasDerivAt_zpow (-(w.k τ₀ : ℤ)) _ (Or.inl hdiv_ne)).comp y hf₁).const_mul (A_γ γ)
    refine hzpow.congr_deriv ?_
    rw [Int.cast_neg, Int.cast_natCast, zpow_sub_one₀ hdiv_ne]
    dsimp only [L, gTerm, w_γ]
    field_simp [hsub_ne, hdiv_ne, Complex.I_ne_zero]
  let u : Q → ℝ := fun γ ↦ ((w.k τ₀ : ℝ) / m) * (C_ball * B_y₀ γ)
  have hu : Summable u := (hB_y₀_summ.mul_left C_ball).mul_left ((w.k τ₀ : ℝ) / m)
  have hL_bd (γ : Q) {y : ℂ} (hy : y ∈ Metric.ball y₀ m) : ‖L γ y‖ ≤ u γ := by
    let w_γ := (D.toGL2Real τ₀ hsplit γ.out.1)⁻¹ • z
    have him_ge : m ≤ ‖y - conj (w_γ : ℂ)‖ := by
      have him_eq : (y - conj (w_γ : ℂ)).im = y.im + w_γ.im := by
        simp [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im]
      exact (by linarith [hball_im y hy, w_γ.im_pos] : m ≤ (y - conj (w_γ : ℂ)).im).trans
        ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hdiv_bd : ‖-(w.k τ₀ : ℂ) / (y - conj (w_γ : ℂ))‖ ≤ (w.k τ₀ : ℝ) / m := by
      rw [norm_div, norm_neg, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos him_ge
    rw [norm_mul]
    exact mul_le_mul hdiv_bd (hball_term γ hy) (norm_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
  have hg'sum : Summable fun γ : Q ↦ L γ y₀ :=
    Summable.of_norm_bounded hu fun γ ↦ hL_bd γ (Metric.mem_ball_self hm_pos)
  let g'y₀ : ℂ := ∑' γ : Q, L γ y₀
  let r (γ : Q) (y : ℂ) : ℂ := gTerm γ y - gTerm γ y₀ - L γ y₀ * (y - y₀)
  have hr_bd (γ : Q) {y : ℂ} (hy : y ∈ Metric.ball y₀ m) : ‖r γ y‖ ≤ (2 * u γ) * ‖y - y₀‖ := by
    have hfd : ∀ ζ ∈ Metric.ball y₀ m,
        HasFDerivWithinAt (r γ) (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L γ ζ - L γ y₀))
          (Metric.ball y₀ m) ζ := fun ζ hζ ↦ by
      have h1 := ((hL_deriv γ (hball_sub hζ)).sub_const (gTerm γ y₀)).sub
        (((hasDerivAt_id ζ).sub_const y₀).const_mul (L γ y₀))
      have hfd1 := h1.hasFDerivAt.hasFDerivWithinAt (s := Metric.ball y₀ m)
      refine hfd1.congr_fderiv ?_
      ext
      simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hnbd : ∀ ζ ∈ Metric.ball y₀ m,
        ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L γ ζ - L γ y₀)‖ ≤ 2 * u γ := fun ζ hζ ↦ by
      have hu_nn : 0 ≤ u γ := (norm_nonneg (L γ y₀)).trans (hL_bd γ (Metric.mem_ball_self hm_pos))
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      have h1 : ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L γ ζ - L γ y₀) v‖ =
          ‖L γ ζ - L γ y₀‖ * ‖v‖ := by
        simp [ContinuousLinearMap.smulRight_apply]
        rw [mul_comm]
      rw [h1]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le (L γ ζ) (L γ y₀)).trans
        ((add_le_add (hL_bd γ hζ) (hL_bd γ (Metric.mem_ball_self hm_pos))).trans_eq
          (two_mul (u γ)).symm)) (norm_nonneg _)
    simpa [r] using (convex_ball y₀ m).norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hnbd
      (Metric.mem_ball_self hm_pos) hy
  have hdiff : HasDerivAt (fun y : ℂ ↦ ∑' γ : Q, gTerm γ y) g'y₀ y₀ := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
    have hu2 : Summable fun γ : Q ↦ 2 * u γ := hu.mul_left 2
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu2.hasSum (ε / 2) (half_pos hε))
    have hT' : ∑' γ : (Tᶜ : Set Q), 2 * u γ.1 < ε / 2 := by
      have hsum_eq := hu2.sum_add_tsum_compl (s := T)
      have hnn : 0 ≤ ∑' γ : (Tᶜ : Set Q), 2 * u γ.1 := tsum_nonneg fun γ ↦ by
        have h0 := (norm_nonneg (L γ.1 y₀)).trans (hL_bd γ.1 (Metric.mem_ball_self hm_pos)); linarith
      have hdist := hT T le_rfl
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hsum_eq])] at hdist; linarith [hsum_eq]
    have hfin_ev : ∀ᶠ y in 𝓝 y₀, ‖y - y₀‖⁻¹ * ‖∑ γ ∈ T, r γ y‖ < ε / 2 := by
      have hd_fin : HasDerivAt (fun y : ℂ ↦ ∑ γ ∈ T, gTerm γ y) (∑ γ ∈ T, L γ y₀) y₀ :=
        HasDerivAt.fun_sum fun γ _ ↦ hL_deriv γ hy₀
      filter_upwards [(Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hd_fin))
        (ε / 2) (half_pos hε)] with y hy
      have hr_sum : ∑ γ ∈ T, r γ y =
          (∑ γ ∈ T, gTerm γ y) - (∑ γ ∈ T, gTerm γ y₀) - (∑ γ ∈ T, L γ y₀) * (y - y₀) := by
        simp only [r, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [dist_zero_right,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
        smul_eq_mul, mul_comm (y - y₀)] at hy
      rwa [hr_sum]
    filter_upwards [Metric.ball_mem_nhds y₀ hm_pos, hfin_ev] with y hy hwf
    have hs1 : Summable fun γ ↦ gTerm γ y :=
      Summable.of_norm_bounded (hB_y₀_summ.mul_left C_ball) fun γ ↦ hball_term γ hy
    have hs0 : Summable fun γ ↦ gTerm γ y₀ :=
      Summable.of_norm_bounded (hB_y₀_summ.mul_left C_ball) fun γ ↦ hball_term γ (Metric.mem_ball_self hm_pos)
    have hsL : Summable fun γ ↦ L γ y₀ * (y - y₀) := hg'sum.mul_right (y - y₀)
    have hg'eq : g'y₀ * (y - y₀) = ∑' γ, L γ y₀ * (y - y₀) := (tsum_mul_right).symm
    have hsum_r : Summable fun γ ↦ r γ y := (hs1.sub hs0).sub hsL
    have heq_r : (∑' γ, gTerm γ y) - (∑' γ, gTerm γ y₀) - g'y₀ * (y - y₀) = ∑' γ, r γ y := by
      rw [hg'eq, ← hs1.tsum_sub hs0, ← (hs1.sub hs0).tsum_sub hsL]
    have htail_div : ‖y - y₀‖⁻¹ * ‖∑' γ : (Tᶜ : Set Q), r γ.1 y‖ < ε / 2 := by
      by_cases hyy : y = y₀
      · simp [hyy, half_pos hε]
      · have hpos : 0 < ‖y - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyy)
        have htail : ‖∑' γ : (Tᶜ : Set Q), r γ.1 y‖ ≤ (∑' γ : (Tᶜ : Set Q), 2 * u γ.1) * ‖y - y₀‖ :=
          (tsum_of_norm_bounded (((hu.mul_left 2).subtype (· ∈ (Tᶜ : Set Q))).mul_right ‖y - y₀‖).hasSum
            fun γ ↦ hr_bd γ.1 hy).trans_eq tsum_mul_right
        exact (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hpos.le)).trans_lt
          (by rw [mul_comm _ ‖y - y₀‖, inv_mul_cancel_left₀ hpos.ne']; exact hT')
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
      smul_eq_mul, mul_comm (y - y₀) g'y₀, heq_r, ← hsum_r.sum_add_tsum_compl (s := T)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (norm_nonneg _))).trans_lt <|
      (by rw [mul_add]; exact add_lt_add hwf htail_div : _ < ε / 2 + ε / 2).trans_eq (add_halves ε)
  exact hdiff.differentiableAt.differentiableWithinAt

def poincareIndefVec (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ) (q' : D.QuatAdelic)
    (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w) : IndefQuatFn D τ₀ w :=
  indefOfComponents D τ₀ hsplit w K (poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α)

lemma poincareIndefVec_mem (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w) :
    poincareIndefVec D τ₀ hsplit w k₀ K φ q' z α ∈ IndefQuatForms D τ₀ hsplit w K :=
  indefOfComponents_mem D τ₀ hsplit w K
    (fun q'' δ hδ y ↦ poincareIndefComp_slash D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ
      q' z α q'' δ hδ y)
    (fun q'' idx ↦ poincareIndefComp_holomorphic D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
      q' z α q'' idx)

lemma poincareIndefVec_eval (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (q'' : IndefDoubleCoset D τ₀ K) (y : UpperHalfPlane) :
    poincareIndefVec D τ₀ hsplit w k₀ K φ q' z α y q''.out =
      poincareIndefComp D τ₀ hsplit w k₀ K φ q' z α q'' y := by
  have hg1 : q''.out = D.diagEmb (1 : D.plusGroup τ₀).1 * q''.out * ((1 : K) : D.QuatAdelic) := by simp
  rw [poincareIndefVec, indefOfComponents_eq D τ₀ hsplit w K
    (fun q δ hδ v ↦ poincareIndefComp_slash D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ
      q' z α q δ hδ v) hg1 y]
  simp [indefSlash_one]

lemma finset_sum_tsum_aux {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T2Space E] (s : Finset α) (f : α → ι → E)
    (hf : ∀ a ∈ s, Summable (f a)) :
    Summable (fun i ↦ ∑ a ∈ s, f a i) ∧ ∑ a ∈ s, ∑' i, f a i = ∑' i, ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨summable_zero, by simp⟩
  | @insert a s ha ih =>
    have hs := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have ha_s : Summable (f a) := hf a (Finset.mem_insert_self a s)
    refine ⟨(ha_s.add hs.1).congr fun i ↦ (Finset.sum_insert (f := fun b ↦ f b i) ha).symm, ?_⟩
    rw [Finset.sum_insert ha, hs.2, ← ha_s.tsum_add hs.1]
    refine tsum_congr fun i ↦ (Finset.sum_insert (f := fun b ↦ f b i) ha).symm

lemma finset_sum_tsum {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T2Space E] (s : Finset α) (f : α → ι → E)
    (hf : ∀ a ∈ s, Summable (f a)) :
    ∑ a ∈ s, ∑' i, f a i = ∑' i, ∑ a ∈ s, f a i :=
  (finset_sum_tsum_aux s f hf).2

lemma indefWeightInner_tsum_left {ι : Type*} (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (u : ι → IndefWeightSpace F τ₀ w) (hu : Summable u)
    (v : IndefWeightSpace F τ₀ w) :
    indefWeightInner D τ₀ w (∑' i, u i) v = ∑' i, indefWeightInner D τ₀ w (u i) v := by
  simp only [indefWeightInner]
  have hcoord (idx : IndefWeightIdx τ₀ w) : Summable fun i ↦ u i idx :=
    (hu.map (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : IndefWeightIdx τ₀ w ↦ ℂ) idx)
      (continuous_apply idx))
  have hterm (idx : IndefWeightIdx τ₀ w) :
      Summable fun i ↦ (indefWeightDiag D τ₀ w idx : ℂ) * conj (u i idx) * v idx := by
    have h1 := (hcoord idx).map Complex.conjCLE Complex.conjCLE.continuous
    simpa [mul_assoc] using (h1.mul_left (indefWeightDiag D τ₀ w idx : ℂ)).mul_right (v idx)
  rw [← finset_sum_tsum Finset.univ _ fun idx _ ↦ hterm idx]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Pi.tsum_apply hu]
  change (indefWeightDiag D τ₀ w idx : ℂ) * Complex.conjCLE (∑' i, u i idx) * v idx = _
  rw [Complex.conjCLE.map_tsum]
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun i ↦ by rfl

end Lib.HilbertGalois
