module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Tactic.Lemma

/-!
# Measure-preserving `(u, t) ↦ u e^t + i e^t` coordinates on the upper half-plane `ℍ`
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory UpperHalfPlane
open scoped NNReal

namespace Lib.HilbertGalois

def uhpUTEquiv : ℝ × ℝ ≃ᵐ UpperHalfPlane where
  toFun p := UpperHalfPlane.mk ⟨p.1 * Real.exp p.2, Real.exp p.2⟩ (Real.exp_pos p.2)
  invFun z := (z.re / z.im, Real.log z.im)
  left_inv p := by
    ext <;> dsimp
    · exact mul_div_cancel_right₀ _ (Real.exp_pos p.2).ne'
    · exact Real.log_exp p.2
  right_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> dsimp
    · rw [Real.exp_log z.im_pos, div_mul_cancel₀ _ z.im_pos.ne']
    · exact Real.exp_log z.im_pos
  measurable_toFun := by
    rw [← UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff]
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_fst.mul (Real.measurable_exp.comp measurable_snd)).prodMk
        (Real.measurable_exp.comp measurable_snd))
  measurable_invFun := by
    refine Measurable.prod ?_ ?_
    · exact UpperHalfPlane.continuous_re.measurable.div UpperHalfPlane.continuous_im.measurable
    · exact Real.measurable_log.comp UpperHalfPlane.continuous_im.measurable

lemma measurePreserving_uhpUTEquiv :
    MeasurePreserving uhpUTEquiv (volume.prod volume) volume := by
  refine ⟨uhpUTEquiv.measurable, ?_⟩
  ext s hs
  rw [uhpUTEquiv.map_apply, UpperHalfPlane.volume_eq_lintegral]
  have heq : (Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' s)) =
      (fun p : ℝ × ℝ ↦ (p.1 * Real.exp p.2, Real.exp p.2)) '' (uhpUTEquiv ⁻¹' s) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_preimage, Complex.measurableEquivRealProd_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hxy
      refine ⟨(z.re / z.im, Real.log z.im), ?_, ?_⟩
      · convert hz using 1; exact uhpUTEquiv.right_inv z
      · ext <;> dsimp
        · rw [Real.exp_log z.im_pos, div_mul_cancel₀ _ z.im_pos.ne']
        · exact Real.exp_log z.im_pos
    · rintro ⟨⟨u, t⟩, hut, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hxy
      refine ⟨uhpUTEquiv (u, t), ⟨uhpUTEquiv (u, t), hut, rfl⟩, ?_⟩
      ext <;> rfl
  have hcomp : ∫⁻ (z : ℂ) in UpperHalfPlane.coe '' s, (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ENNReal) =
      ∫⁻ (p : ℝ × ℝ) in (fun p : ℝ × ℝ ↦ (p.1 * Real.exp p.2, Real.exp p.2)) '' (uhpUTEquiv ⁻¹' s),
        ENNReal.ofReal (1 / p.2 ^ 2) := by
    have hm1 := (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 / p.2 ^ 2))
      (Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' s)))
    rw [Complex.measurableEquivRealProd.preimage_image] at hm1
    rw [← heq, ← hm1]
    refine setLIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs) ?_
    rintro _ ⟨z, -, rfl⟩
    simp only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_im,
      ENNReal.ofReal_div_of_pos (sq_pos_of_pos z.im_pos), ENNReal.ofReal_one,
      ENNReal.ofReal_pow z.im_pos.le]
    rw [ENNReal.coe_pow, ENNReal.coe_div (nnNorm_pos.mpr z.im_pos.ne').ne',
      ENNReal.coe_one, show ((‖z.im‖₊ : ℝ≥0) : ENNReal) = ENNReal.ofReal z.im from by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg z.im_pos.le],
      one_div, one_div, ENNReal.inv_pow]
  rw [hcomp]
  set A := uhpUTEquiv ⁻¹' s
  have hA_meas : MeasurableSet A := uhpUTEquiv.measurable hs
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * Real.exp p.2, Real.exp p.2)
  have him_meas : MeasurableSet (ψ '' A) := by
    have : ψ '' A = (fun q : ℝ × ℝ ↦ (q.1 / q.2, Real.log q.2)) ⁻¹' A ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
      ext ⟨x, y⟩
      simp only [ψ, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_univ, Set.mem_Ioi, true_and]
      constructor
      · rintro ⟨⟨u, t⟩, hut, hxy⟩
        have hx : u * Real.exp t = x := congrArg Prod.fst hxy
        have hy : Real.exp t = y := congrArg Prod.snd hxy
        subst hy
        refine ⟨?_, Real.exp_pos t⟩
        rwa [← hx, mul_div_cancel_right₀ _ (Real.exp_pos t).ne', Real.log_exp]
      · rintro ⟨hmem, hy⟩
        refine ⟨(x / y, Real.log y), hmem, ?_⟩
        ext <;> dsimp <;> rw [Real.exp_log hy]
        exact div_mul_cancel₀ _ hy.ne'
    rw [this]
    exact (((measurable_fst.div measurable_snd).prod (Real.measurable_log.comp measurable_snd)) hA_meas).inter
      (MeasurableSet.univ.prod measurableSet_Ioi)
  rw [← lintegral_indicator him_meas]
  symm
  change ∫⁻ p : ℝ × ℝ, (ψ '' A).indicator (fun p ↦ ENNReal.ofReal (1 / p.2 ^ 2)) p ∂(volume.prod volume) = _
  rw [lintegral_prod_symm _ (Measurable.aemeasurable (Measurable.indicator (by fun_prop) him_meas))]
  have hinner (y : ℝ) :
      ∫⁻ x : ℝ, (ψ '' A).indicator (fun p ↦ ENNReal.ofReal (1 / p.2 ^ 2)) (x, y) ∂volume =
        if 0 < y then ENNReal.ofReal (1 / y) * ∫⁻ u : ℝ, A.indicator 1 (u, Real.log y) ∂volume else 0 := by
    split_ifs with hy
    · have hmap : Measure.map (fun x : ℝ ↦ x / y) volume = ENNReal.ofReal y • volume := by
        ext t ht
        rw [Measure.map_apply (measurable_div_const y) ht, smul_apply, smul_eq_mul]
        have hmul : (fun x : ℝ ↦ x / y) ⁻¹' t = (fun x : ℝ ↦ y⁻¹ * x) ⁻¹' t := by
          ext x; simp [div_eq_inv_mul]
        rw [hmul, Real.volume_preimage_mul_left (inv_ne_zero hy.ne'), inv_inv, abs_of_pos hy]
      have hscale : ∫⁻ x : ℝ, A.indicator 1 (x / y, Real.log y) ∂volume =
          ENNReal.ofReal y * ∫⁻ u : ℝ, A.indicator 1 (u, Real.log y) ∂volume := by
        have hm : Measurable (fun u : ℝ ↦ A.indicator (1 : ℝ × ℝ → ENNReal) (u, Real.log y)) :=
          (measurable_const.indicator hA_meas).comp (measurable_id.prod measurable_const)
        rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hm (measurable_div_const y)]
      have hind_eq (x : ℝ) :
          (ψ '' A).indicator (fun p ↦ ENNReal.ofReal (1 / p.2 ^ 2)) (x, y) =
            ENNReal.ofReal (1 / y ^ 2) * A.indicator 1 (x / y, Real.log y) := by
        by_cases hx : (x / y, Real.log y) ∈ A
        · have hx' : (x, y) ∈ ψ '' A := by
            refine ⟨(x / y, Real.log y), hx, ?_⟩
            ext <;> dsimp [ψ] <;> rw [Real.exp_log hy]
            exact div_mul_cancel₀ _ hy.ne'
          simp [hx, hx']
        · have hx' : (x, y) ∉ ψ '' A := by
            rintro ⟨⟨u, t⟩, hut, hxy⟩
            have h1 : u * Real.exp t = x := congrArg Prod.fst hxy
            have h2 : Real.exp t = y := congrArg Prod.snd hxy
            subst h2
            exact hx (by rwa [← h1, mul_div_cancel_right₀ _ (Real.exp_pos t).ne', Real.log_exp])
          simp [hx, hx']
      simp_rw [hind_eq]
      have hm_x : Measurable (fun x : ℝ ↦ A.indicator (1 : ℝ × ℝ → ENNReal) (x / y, Real.log y)) :=
        (measurable_const.indicator hA_meas).comp ((measurable_div_const y).prod measurable_const)
      rw [lintegral_const_mul _ hm_x, hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (1 / y ^ 2) * y = 1 / y by field_simp [hy.ne']]
    · have hx' (x : ℝ) : (x, y) ∉ ψ '' A := by
        rintro ⟨⟨u, t⟩, _, hxy⟩
        have h2 : Real.exp t = y := congrArg Prod.snd hxy
        exact hy (h2 ▸ Real.exp_pos t)
      simp [hx']
  simp_rw [hinner]
  have hIoi : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := Real.range_exp ▸ Set.image_univ
  have houter : ∫⁻ y : ℝ, (if 0 < y then ENNReal.ofReal (1 / y) * ∫⁻ u : ℝ, A.indicator 1 (u, Real.log y) ∂volume else 0) ∂volume =
      ∫⁻ y in Real.exp '' Set.univ, ENNReal.ofReal (1 / y) * ∫⁻ u : ℝ, A.indicator 1 (u, Real.log y) ∂volume ∂volume := by
    rw [hIoi, ← lintegral_indicator measurableSet_Ioi]
    rfl
  rw [houter, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (f' := fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp t))
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasFDerivAt.hasFDerivWithinAt) Real.exp_injective.injOn]
  have hdet (c : ℝ) : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).det = c := by
    rw [ContinuousLinearMap.det, LinearMap.det_ring]; simp
  simp only [Measure.restrict_univ, hdet, Real.log_exp]
  have hcancel (t : ℝ) : ENNReal.ofReal |Real.exp t| * (ENNReal.ofReal (1 / Real.exp t) * ∫⁻ u : ℝ, A.indicator 1 (u, t) ∂volume) =
      ∫⁻ u : ℝ, A.indicator 1 (u, t) ∂volume := by
    rw [abs_of_pos (Real.exp_pos t), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos t).le,
      mul_one_div_cancel (Real.exp_pos t).ne', ENNReal.ofReal_one, one_mul]
  simp_rw [hcancel]
  rw [← lintegral_prod_symm (A.indicator (1 : ℝ × ℝ → ENNReal))
      (Measurable.aemeasurable (measurable_const.indicator hA_meas)),
    lintegral_indicator hA_meas]
  simp

end Lib.HilbertGalois
