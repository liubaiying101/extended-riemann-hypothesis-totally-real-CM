module

public import Lib.HilbertGalois.Quaternion.IndefQuotMeasure
import Lib.HilbertGalois.Quaternion.BergmanKernel1D
import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
import Lib.HilbertGalois.Quaternion.IndefPeterssonInner
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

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

private lemma hypBall1D_volume_const :
    ∃ V : ℝ, 0 < V ∧ ∀ z : UpperHalfPlane,
      volume {x : UpperHalfPlane | hypDistSq1D z x < 1} = ENNReal.ofReal V := by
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
  refine ⟨(volume B1).toReal, ENNReal.toReal_pos hB1_pos.ne' hB1_lt.ne, fun z ↦ ?_⟩
  let g : GL (Fin 2) ℝ := z.toSL2R
  have hpre : {x : UpperHalfPlane | hypDistSq1D z x < 1} = (fun x : UpperHalfPlane ↦ g⁻¹ • x) ⁻¹' B1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B1]
    have h1 := hypDistSq1D_smul (g := g⁻¹) (by simp [g]) z x
    have h2 : g⁻¹ • z = UpperHalfPlane.I := by
      rw [inv_smul_eq_iff]; exact (UpperHalfPlane.toSL2R_smul_I z).symm
    rw [← h1, h2]
  rw [hpre, (measurePreserving_smul g⁻¹ volume).measure_preimage hB1_open.measurableSet.nullMeasurableSet,
    ENNReal.ofReal_toReal hB1_lt.ne]

lemma sum_bergmanFactor1D_pGamma_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (q : IndefDoubleCoset D τ₀ K) {k : ℕ} (hk : 3 ≤ k) (w₀ y₀ : UpperHalfPlane) :
    let _ := indefProjGammaAction D τ₀ hsplit K q.out
    Summable fun δ : indefProjGamma D τ₀ K q.out ↦
      ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) := by
  let _ := indefProjGammaAction D τ₀ hsplit K q.out
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := bergmanFactor1D_norm_le_of_hypDistSq1D k one_pos
  obtain ⟨V, hV_pos, hV_eq⟩ := hypBall1D_volume_const
  let K' : Set UpperHalfPlane :=
    {x : UpperHalfPlane | y₀.im / 6 ≤ x.im ∧ x.im ≤ 6 * y₀.im ∧ |x.re| ≤ |y₀.re| + 5 * y₀.im}
  have hK'_cpt : IsCompact K' := isCompact_box1D (by have := y₀.im_pos; positivity)
  have hball_sub {x : UpperHalfPlane} (hx : hypDistSq1D y₀ x < 1) : x ∈ K' := by
    have hny : ‖(x : ℂ) - (y₀ : ℂ)‖ ^ 2 < 4 * y₀.im * x.im := by
      rw [hypDistSq1D, norm_sub_rev] at hx
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * y₀.im * x.im)).mp hx]
    have hxy_sq : (x.re - y₀.re) ^ 2 + (x.im - y₀.im) ^ 2 < 4 * y₀.im * x.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hny; simpa [← sq] using hny
    refine ⟨?_, ?_, ?_⟩
    · have : y₀.im ^ 2 < 6 * y₀.im * x.im := by nlinarith [sq_nonneg (x.re - y₀.re), sq_nonneg x.im]
      have : y₀.im < 6 * x.im := by nlinarith [y₀.im_pos]
      linarith
    · have : x.im ^ 2 < 6 * y₀.im * x.im := by nlinarith [sq_nonneg (x.re - y₀.re), sq_nonneg y₀.im]
      have : x.im < 6 * y₀.im := by nlinarith [x.im_pos]
      linarith
    · have : (x.re - y₀.re) ^ 2 < 24 * y₀.im ^ 2 := by nlinarith [sq_nonneg (x.im - y₀.im), y₀.im_pos]
      have hdiff' : |x.re - y₀.re| ≤ 5 * y₀.im := by rw [abs_le]; constructor <;> nlinarith [y₀.im_pos]
      calc |x.re| = |(x.re - y₀.re) + y₀.re| := by ring_nf
        _ ≤ |x.re - y₀.re| + |y₀.re| := abs_add_le _ _
        _ ≤ 5 * y₀.im + |y₀.re| := add_le_add hdiff' le_rfl
        _ = |y₀.re| + 5 * y₀.im := by ring
  have hS_fin := finite_indefProjGamma_inter_compact D τ₀ hsplit hcurve hg K hopen hcpt q hK'_cpt hK'_cpt
  let N : ℕ := hS_fin.toFinset.card
  let g_w : UpperHalfPlane → ℝ := fun x' ↦ ‖bergmanFactor1D k w₀ x'‖ * x'.im ^ ((k : ℝ) / 2)
  have hg_w_int : Integrable g_w volume := integrable_bergmanFactor1D_norm k hk w₀
  have hball_eq (δ : indefProjGamma D τ₀ K q.out) (x' : UpperHalfPlane) :
      hypDistSq1D (δ • y₀) x' < 1 ↔ hypDistSq1D y₀ (δ⁻¹ • x') < 1 := by
    rw [(indefProjGamma_smul_val D τ₀ hsplit K q.out δ y₀).1,
      (indefProjGamma_smul_val D τ₀ hsplit K q.out δ x').2,
      ← hypDistSq1D_smul (toGL2Real_det_pos D τ₀ hsplit δ.out.1.2) y₀ ((D.toGL2Real τ₀ hsplit δ.out.1.1)⁻¹ • x'),
      smul_inv_smul]
  have hB_meas (u : UpperHalfPlane) : MeasurableSet {x : UpperHalfPlane | hypDistSq1D u x < 1} :=
    measurableSet_lt (((continuous_const.sub UpperHalfPlane.continuous_coe).norm.pow 2).div
      (continuous_const.mul UpperHalfPlane.continuous_im) fun x ↦
        mul_ne_zero (mul_ne_zero (by norm_num) u.im_ne_zero) x.im_ne_zero).measurable measurable_const
  let M : ℝ := (C₁ * (N : ℝ) / V) * ∫ x', g_w x' ∂volume
  refine summable_of_sum_le (c := M) (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))
    fun s ↦ ?_
  have hoverlap (x' : UpperHalfPlane) : (s.filter fun δ : indefProjGamma D τ₀ K q.out ↦ hypDistSq1D (δ • y₀) x' < 1).card ≤ N := by
    by_cases hne : (s.filter fun δ : indefProjGamma D τ₀ K q.out ↦ hypDistSq1D (δ • y₀) x' < 1).Nonempty
    · obtain ⟨δ₀, hδ₀⟩ := hne
      have hδ₀_in : δ₀⁻¹ • x' ∈ K' := hball_sub ((hball_eq δ₀ x').mp (Finset.mem_filter.mp hδ₀).2)
      refine (Finset.card_le_card_of_injOn (fun δ ↦ δ⁻¹ * δ₀) (fun δ hδ ↦ ?_)
        fun _ _ _ _ h ↦ inv_injective (mul_right_cancel h)).trans (le_refl N)
      have hδ_in : δ⁻¹ • x' ∈ K' := hball_sub ((hball_eq δ x').mp (Finset.mem_filter.mp hδ).2)
      exact hS_fin.mem_toFinset.mpr ⟨δ₀⁻¹ • x', hδ₀_in, by rw [mul_smul, smul_inv_smul]; exact hδ_in⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hsum_step : V * ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) ≤
      C₁ * (N : ℝ) * ∫ x', g_w x' ∂volume := by
    rw [Finset.mul_sum]
    calc ∑ δ ∈ s, V * (‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2))
        ≤ ∑ δ ∈ s, C₁ * ∫ x', {x : UpperHalfPlane | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' ∂volume :=
          Finset.sum_le_sum fun δ _ ↦ by
            calc V * (‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2))
                = ∫ _ in {x | hypDistSq1D (δ • y₀) x < 1},
                    ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2) ∂volume := by
                  rw [setIntegral_const, Measure.real_def, hV_eq (δ • y₀),
                    ENNReal.toReal_ofReal hV_pos.le, smul_eq_mul]
              _ ≤ ∫ x' in {x | hypDistSq1D (δ • y₀) x < 1}, C₁ * g_w x' ∂volume :=
                  setIntegral_mono_on (integrableOn_const (hs := by rw [hV_eq]; exact ENNReal.ofReal_ne_top))
                    (hg_w_int.const_mul C₁).integrableOn (hB_meas (δ • y₀)) fun x' hx' ↦ by
                      simpa [g_w, mul_assoc] using hC₁ w₀ (δ • y₀) x' hx'
              _ = C₁ * ∫ x', {x | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' ∂volume := by
                  rw [integral_const_mul, integral_indicator (hB_meas (δ • y₀))]
      _ = C₁ * ∫ x', ∑ δ ∈ s, {x | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' ∂volume := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun δ _ ↦ hg_w_int.indicator (hB_meas (δ • y₀))]
      _ ≤ C₁ * ∫ x', (N : ℝ) * g_w x' ∂volume :=
          mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun δ _ ↦ hg_w_int.indicator (hB_meas (δ • y₀)))
            (hg_w_int.const_mul (N : ℝ)) fun x' ↦ by
            have hind : ∑ δ ∈ s, {x | hypDistSq1D (δ • y₀) x < 1}.indicator g_w x' =
                ∑ δ ∈ s, (if hypDistSq1D (δ • y₀) x' < 1 then (1 : ℝ) else 0) * g_w x' :=
              Finset.sum_congr rfl fun δ _ ↦ by
                simp only [Set.indicator_apply, Set.mem_ofPred_eq]
                split_ifs <;> ring
            rw [hind, ← Finset.sum_mul, Finset.sum_boole]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hoverlap x'))
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))) hC₁_pos.le
      _ = C₁ * (N : ℝ) * ∫ x', g_w x' ∂volume := by rw [integral_const_mul]; ring
  calc ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2)
      = (V * ∑ δ ∈ s, ‖bergmanFactor1D k w₀ (δ • y₀)‖ * (δ • y₀).im ^ ((k : ℝ) / 2)) / V := by
        field_simp [hV_pos.ne']
    _ ≤ (C₁ * (N : ℝ) * ∫ x', g_w x' ∂volume) / V := div_le_div_of_nonneg_right hsum_step hV_pos.le
    _ = M := by dsimp [M]; ring


end Lib.HilbertGalois
