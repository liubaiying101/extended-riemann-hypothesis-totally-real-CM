module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
import Lib.HilbertGalois.Carayol.CarayolGPrimeBounds
import Lib.HilbertGalois.Carayol.CarayolMeanValue
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Uniform Fundamental-Domain Evaluation Bound on `IndefGPrimeForms`

Proves `exists_gPrimeFundDomain_eval_bound`: on each `gPrimeFundDomain`, pointwise
coordinate evaluation is uniformly bounded by a constant multiple of the component Petersson `L²` norm.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section EvalBound

/-- Uniform pointwise `L²` evaluation bound on the compact-covered fundamental domain `gPrimeFundDomain`. -/
theorem exists_gPrimeFundDomain_eval_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} (hw₀ : 2 ≤ w.k τ₀)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : IndefGPrimeForms D τ₀ hsplit d w χ K) (z : UpperHalfPlane)
      (_ : z ∈ gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)),
      ‖f.1 z c.out j‖ ^ 2 ≤ B * ∫ u in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) := by
  classical
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let esym := e.symm.toContinuousLinearMap
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let H := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  let F_c := gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c
  let K_H := gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hNeat c
  have hKH : IsCompact K_H := isCompact_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hKo hNeat c
  have hKH_ne : K_H.Nonempty := nonempty_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hNeat c
  obtain ⟨z_min, _, hz_min⟩ := hKH.exists_isMinOn hKH_ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := hKH.exists_isMaxOn hKH_ne (UpperHalfPlane.continuous_coe.norm).continuousOn
  let R : ℝ := z_min.im / 2
  have hR_pos : 0 < R := half_pos z_min.im_pos
  let M_norm : ℝ := ‖(z_max : ℂ)‖
  let K'_c_ball : Set ℂ := {u : ℂ | ‖u‖ ≤ M_norm + R ∧ R ≤ u.im}
  have hK'_ball_cpt : IsCompact K'_c_ball :=
    (isCompact_closedBall (0 : ℂ) (M_norm + R)).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
      (fun u hu ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1)
  let K' : Set UpperHalfPlane := UpperHalfPlane.coe ⁻¹' K'_c_ball
  have hK'_cpt : IsCompact K' := by
    have himg : UpperHalfPlane.coe '' K' = K'_c_ball := by
      ext u; simp only [Set.mem_image, Set.mem_preimage, K']
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hu; exact ⟨⟨u, lt_of_lt_of_le hR_pos hu.2⟩, hu, rfl⟩
    exact UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (himg ▸ hK'_ball_cpt)
  let S_fin : Set (GammaBar D τ₀ K_D q_c) := {q | ∃ w ∈ K_H, barSmul D τ₀ hsplit K_D q_c q w ∈ K'}
  have hS_fin : S_fin.Finite :=
    finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c hKH hK'_cpt
  let S_H : Set H := Subtype.val ⁻¹' S_fin
  have hSH_fin : S_H.Finite := hS_fin.preimage Subtype.coe_injective.injOn
  let B : ℝ := (Real.pi * R ^ 2)⁻¹ * (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * (hSH_fin.toFinset.card : ℝ)
  refine ⟨B, by positivity, fun f z hz j ↦ ?_⟩
  have hz_KH : z ∈ K_H := gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c hz
  have hRz : R < z.im := by
    have h1 : z_min.im ≤ z.im := hz_min hz_KH
    dsimp only [R]; linarith [z_min.im_pos]
  have hmv := holomorphic_uhp_ball_sq_mean_value (f.2.2.2 c.out j) z hR_pos hRz
  have hof (u : UpperHalfPlane) : UpperHalfPlane.ofComplex (u : ℂ) = u :=
    UpperHalfPlane.ofComplex_apply_of_im_pos u.im_pos
  simp_rw [hof] at hmv
  let B_z : Set UpperHalfPlane := {u : UpperHalfPlane | dist (u : ℂ) (z : ℂ) < R}
  have hBz_sub : B_z ⊆ K' := fun u hu ↦ by
    have him_diff : |u.im - z.im| ≤ dist (u : ℂ) (z : ℂ) := by
      simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
        (Complex.abs_im_le_norm ((u : ℂ) - (z : ℂ))).trans_eq (dist_eq_norm _ _).symm
    have hnorm_tri : ‖(u : ℂ)‖ ≤ M_norm + R :=
      calc ‖(u : ℂ)‖ ≤ ‖(z : ℂ)‖ + dist (u : ℂ) (z : ℂ) := by
              rw [dist_eq_norm]; simpa using norm_add_le (z : ℂ) ((u : ℂ) - (z : ℂ))
        _ ≤ M_norm + R := add_le_add (hz_max hz_KH) (le_of_lt hu)
    refine ⟨hnorm_tri, ?_⟩
    change R ≤ u.im
    have hz_min_le : 2 * R ≤ z.im := by dsimp [R]; linarith [show z_min.im ≤ z.im from hz_min hz_KH]
    linarith [neg_abs_le (u.im - z.im), show dist (u : ℂ) (z : ℂ) < R from hu]
  let φ : UpperHalfPlane → ℝ := fun u ↦ ‖e (f.1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀)
  have hφ_cont : Continuous φ :=
    ((e.continuous.comp (indefGPrimeForms_continuous f.2 c.out)).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.pow (w.k τ₀))
  have hφ_int_K' : IntegrableOn φ K' := hφ_cont.continuousOn.integrableOn_compact hK'_cpt
  have hφ_int_Fc : IntegrableOn φ F_c :=
    (hφ_cont.continuousOn.integrableOn_compact hKH).mono_set
      (gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c)
  have hpt (u : UpperHalfPlane) (hu : u ∈ B_z) :
      ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2 ≤ (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * φ u := by
    have hRu : R ≤ u.im := (hBz_sub hu).2
    have hpow_im : R ^ (w.k τ₀ - 2) * u.im ^ 2 ≤ u.im ^ (w.k τ₀) :=
      calc R ^ (w.k τ₀ - 2) * u.im ^ 2
          ≤ u.im ^ (w.k τ₀ - 2) * u.im ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR_pos.le hRu _) (sq_nonneg _)
        _ = u.im ^ (w.k τ₀) := by rw [← pow_add, show w.k τ₀ - 2 + 2 = w.k τ₀ by omega]
    have hj : ‖f.1 u c.out j‖ ≤ ‖esym‖ * ‖e (f.1 u c.out)‖ :=
      (norm_le_pi_norm (f.1 u c.out) j).trans
        (by simpa [esym, e.symm_apply_apply] using esym.le_opNorm (e (f.1 u c.out)))
    calc ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2
        ≤ (‖esym‖ * ‖e (f.1 u c.out)‖) ^ 2 * ((R ^ (w.k τ₀ - 2))⁻¹ * u.im ^ (w.k τ₀)) := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hj 2) ?_ (sq_nonneg _) (by positivity)
          exact (le_inv_mul_iff₀ (pow_pos hR_pos _)).mpr hpow_im
      _ = (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * φ u := by dsimp [φ]; ring
  have hint_Bz : IntegrableOn (fun u : UpperHalfPlane ↦ ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2) B_z := by
    have hc : Continuous fun u : UpperHalfPlane ↦ ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2 :=
      (((continuous_apply j).comp (indefGPrimeForms_continuous f.2 c.out)).norm.pow 2).mul
        (UpperHalfPlane.continuous_im.pow 2)
    exact ((hφ_int_K'.mono_set hBz_sub).const_mul ((R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2)).mono'
      hc.aestronglyMeasurable.restrict
      ((ae_restrict_mem (isOpen_lt (continuous_dist.comp
        (UpperHalfPlane.continuous_coe.prodMk continuous_const)) continuous_const).measurableSet).mono
        fun u hu ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt u hu)
  have hBz_le_K' : ∫ u in B_z, ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2 ≤
      (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * ∫ u in K', φ u := by
    calc ∫ u in B_z, ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2
        ≤ ∫ u in B_z, (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * φ u :=
          setIntegral_mono_ae_restrict hint_Bz ((hφ_int_K'.mono_set hBz_sub).const_mul _)
            ((ae_restrict_mem (isOpen_lt (continuous_dist.comp
              (UpperHalfPlane.continuous_coe.prodMk continuous_const)) continuous_const).measurableSet).mono hpt)
      _ = (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * ∫ u in B_z, φ u := integral_const_mul _ _
      _ ≤ (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * ∫ u in K', φ u :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hφ_int_K'
            (ae_of_all _ fun _ ↦ by positivity) (ae_of_all _ fun _ h ↦ hBz_sub h)) (by positivity)
  have hφ_inv (h : H) (u : UpperHalfPlane) : φ (barSmul D τ₀ hsplit K_D q_c h.1 u) = φ u := by
    have hsq (g_val : UpperHalfPlane) :
        (g_val.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f.1 g_val c.out)‖) ^ 2 = φ g_val := by
      dsimp [φ]; rw [mul_pow, ← Real.rpow_natCast (g_val.im ^ ((w.k τ₀ : ℝ) / 2)) 2,
        ← Real.rpow_mul g_val.im_pos.le, show ((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = (w.k τ₀ : ℝ) by
          push_cast; ring, Real.rpow_natCast, mul_comm]
    rw [← hsq _, ← hsq _]; congr 1
    exact gPrimeWeightNorm_invariant τ₀ hindef hsplit 𝒪 hNeat f.2 c h u
  have hK'_meas : MeasurableSet K' :=
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)).measurableSet.preimage
      UpperHalfPlane.continuous_coe.measurable
  have hK'_le_Fc : ∫ u in K', φ u ≤ (hSH_fin.toFinset.card : ℝ) * ∫ u in F_c, φ u := by
    let eProd : (H × (GammaBar D τ₀ K_D q_c ⧸ H)) ≃ GammaBar D τ₀ K_D q_c :=
      { toFun p := p.1.1 * p.2.out⁻¹
        invFun q :=
          let r : GammaBar D τ₀ K_D q_c ⧸ H := QuotientGroup.mk q⁻¹
          (⟨q * r.out, by
            have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
            simpa only [mul_inv_rev, inv_inv] using H.inv_mem h⟩, r)
        left_inv p := by
          have hr : QuotientGroup.mk (p.1.1 * p.2.out⁻¹)⁻¹ = p.2 := by
            conv_rhs => rw [← QuotientGroup.out_eq' p.2]
            refine QuotientGroup.eq.mpr ?_; simp [mul_assoc]
          exact Prod.ext (Subtype.ext (by dsimp only; rw [hr]; simp [mul_assoc])) hr
        right_inv q := by simp [mul_assoc] }
    let G := K'.indicator fun w ↦ ENNReal.ofReal (φ w)
    have hlin_eq : ∫⁻ u in K', ENNReal.ofReal (φ u) =
        ∑' h : H, ∫⁻ u in F_c, G (barSmul D τ₀ hsplit K_D q_c h.1 u) := by
      rw [← lintegral_indicator hK'_meas, lintegral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪
        (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c, ← eProd.tsum_eq, tsum_prod']
      calc ∑' h : H, ∑' r : GammaBar D τ₀ K_D q_c ⧸ H,
              ∫⁻ u in F_dom, G (barSmul D τ₀ hsplit K_D q_c (h.1 * r.out⁻¹) u)
          = ∑' h : H, ∑' r : GammaBar D τ₀ K_D q_c ⧸ H,
              ∫⁻ u in F_dom, G (barSmul D τ₀ hsplit K_D q_c h.1
                (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ u)) := by
              refine tsum_congr fun h ↦ tsum_congr fun r ↦ ?_; simp_rw [barSmul_mul]
        _ = ∑' h : H, ∫⁻ u in F_c, G (barSmul D τ₀ hsplit K_D q_c h.1 u) :=
              tsum_congr fun h ↦ (lintegral_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
                fun u ↦ G (barSmul D τ₀ hsplit K_D q_c h.1 u)).symm
    have hlin_sum : (∑' h : H, ∫⁻ u in F_c, G (barSmul D τ₀ hsplit K_D q_c h.1 u)) =
        ∑ h ∈ hSH_fin.toFinset, ∫⁻ u in F_c, G (barSmul D τ₀ hsplit K_D q_c h.1 u) := by
      refine tsum_eq_sum fun h hh ↦ ?_
      simp only [Set.Finite.mem_toFinset, S_H, Set.mem_preimage, S_fin] at hh
      refine setLIntegral_eq_zero (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
        fun u hu ↦ ?_
      have hnot : barSmul D τ₀ hsplit K_D q_c h.1 u ∉ K' := fun hk' ↦
        hh ⟨u, gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c hu, hk'⟩
      simp [G, Set.indicator_of_notMem hnot]
    have hlin_bd : ∫⁻ u in K', ENNReal.ofReal (φ u) ≤
        (hSH_fin.toFinset.card : ℝ≥0∞) * ∫⁻ u in F_c, ENNReal.ofReal (φ u) := by
      rw [hlin_eq, hlin_sum]
      calc ∑ h ∈ hSH_fin.toFinset, ∫⁻ u in F_c, G (barSmul D τ₀ hsplit K_D q_c h.1 u)
          ≤ ∑ _h ∈ hSH_fin.toFinset, ∫⁻ u in F_c, ENNReal.ofReal (φ u) := by
            refine Finset.sum_le_sum fun h _ ↦ lintegral_mono fun u ↦ ?_
            by_cases hu : barSmul D τ₀ hsplit K_D q_c h.1 u ∈ K'
            · simp [G, Set.indicator_of_mem hu, hφ_inv h u]
            · simp [G, Set.indicator_of_notMem hu]
        _ = (hSH_fin.toFinset.card : ℝ≥0∞) * ∫⁻ u in F_c, ENNReal.ofReal (φ u) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int_K' (ae_of_all _ fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hφ_int_Fc (ae_of_all _ fun _ ↦ by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
        (setIntegral_nonneg (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
          fun _ _ ↦ by positivity))] at hlin_bd
    exact hlin_bd
  calc ‖f.1 z c.out j‖ ^ 2
      ≤ (Real.pi * R ^ 2)⁻¹ * ∫ u in B_z, ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2 := hmv
    _ ≤ (Real.pi * R ^ 2)⁻¹ * ((R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * ∫ u in K', φ u) :=
          mul_le_mul_of_nonneg_left hBz_le_K' (by positivity)
    _ ≤ (Real.pi * R ^ 2)⁻¹ * ((R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 *
          ((hSH_fin.toFinset.card : ℝ) * ∫ u in F_c, φ u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK'_le_Fc (by positivity)) (by positivity)
    _ = B * ∫ u in F_c, φ u := by dsimp [B]; ring

end EvalBound

end Lib.HilbertGalois.Carayol
