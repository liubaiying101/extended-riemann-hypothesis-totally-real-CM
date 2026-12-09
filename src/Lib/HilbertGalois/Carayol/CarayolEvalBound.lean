module

public import Lib.HilbertGalois.Carayol.CarayolFormBound
import Lib.HilbertGalois.Carayol.CarayolMeanValue
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Petersson Inner Product Space and Uniform Fundamental-Domain Evaluation Bound

Constructs the diamond-free `@[instance_reducible]` `InnerProductSpace ℂ` structure
`peterssonInnerSpace` on `IndefQuatForms D τ₀ hsplit w K`, and proves
`exists_fundDomain_eval_bound`: on each fundamental domain `F_c`, pointwise coordinate
evaluation is uniformly bounded by a constant multiple of the component Petersson `L²` norm.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section PeterssonSpace

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `InnerProductSpace ℂ` instance for `IndefQuatForms D τ₀ hsplit w K` compatible with
`peterssonCore.toNormedAddCommGroup`. -/
@[instance_reducible]
def peterssonInnerSpace (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    let cd := peterssonCore D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
    let _ : NormedAddCommGroup (IndefQuatForms D τ₀ hsplit w K) := cd.toNormedAddCommGroup
    InnerProductSpace ℂ (IndefQuatForms D τ₀ hsplit w K) :=
  let cd := peterssonCore D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let _ : NormedAddCommGroup (IndefQuatForms D τ₀ hsplit w K) := cd.toNormedAddCommGroup
  let _ : Inner ℂ (IndefQuatForms D τ₀ hsplit w K) := cd.toInner
  { norm_smul_le r x := by
      have hre : (cd.inner (r • x) (r • x)).re = ‖r‖ ^ 2 * (cd.inner x x).re := by
        have hsm : cd.inner (r • x) (r • x) = (starRingEnd ℂ r * r) * cd.inner x x := by
          rw [cd.smul_left, ← cd.conj_inner_symm, cd.smul_left, map_mul, starRingEnd_self_apply,
            cd.conj_inner_symm]; ring
        rw [hsm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      change √(cd.inner (r • x) (r • x)).re ≤ ‖r‖ * √(cd.inner x x).re
      rw [hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    norm_sq_eq_re_inner x := by
      change (√(cd.inner x x).re) ^ 2 = (cd.inner x x).re
      exact Real.sq_sqrt (cd.re_inner_nonneg x)
    conj_inner_symm := cd.conj_inner_symm
    add_left := cd.add_left
    smul_left := cd.smul_left }

end PeterssonSpace

section EvalBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Uniform pointwise `L²` evaluation bound on the compact fundamental domain `quatFundDomain`. -/
theorem exists_fundDomain_eval_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (c : QuatCurveComponents D τ₀ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : IndefQuatForms D τ₀ hsplit w K) (z : UpperHalfPlane)
      (_ : z ∈ quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)),
      ‖f.1 z c.out j‖ ^ 2 ≤ B * ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let esym := e.symm.toContinuousLinearMap
  let F_c := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose
  have hKc : IsCompact Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1
  have hKc_cov := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.2
  have hKc_ne : Kc.Nonempty := by obtain ⟨γ, hγ⟩ := hKc_cov UpperHalfPlane.I; exact ⟨_, hγ⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := hKc.exists_isMinOn hKc_ne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := hKc.exists_isMaxOn hKc_ne (UpperHalfPlane.continuous_coe.norm).continuousOn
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
  let S_fin : Set (GammaBar D τ₀ K c.out) := {q | ∃ w ∈ Kc, barSmul D τ₀ hsplit K c.out q w ∈ K'}
  have hS_fin : S_fin.Finite :=
    finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKo hK c.out hKc hK'_cpt
  let B : ℝ := (Real.pi * R ^ 2)⁻¹ * (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * (hS_fin.toFinset.card : ℝ)
  refine ⟨B, by positivity, fun f z hz j ↦ ?_⟩
  have hz_Kc : z ∈ Kc := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out hz
  have hRz : R < z.im := by
    have h1 : z_min.im ≤ z.im := hz_min hz_Kc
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
        _ ≤ M_norm + R := add_le_add (hz_max hz_Kc) (le_of_lt hu)
    refine ⟨hnorm_tri, ?_⟩
    change R ≤ u.im
    have hz_min_le : 2 * R ≤ z.im := by dsimp [R]; linarith [show z_min.im ≤ z.im from hz_min hz_Kc]
    linarith [neg_abs_le (u.im - z.im), show dist (u : ℂ) (z : ℂ) < R from hu]
  let φ : UpperHalfPlane → ℝ := fun u ↦ ‖e (f.1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀)
  have hφ_cont : Continuous φ :=
    ((e.continuous.comp (indefQuatForms_continuous f.2 c.out)).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.pow (w.k τ₀))
  have hφ_int_K' : IntegrableOn φ K' := hφ_cont.continuousOn.integrableOn_compact hK'_cpt
  have hφ_int_Fc : IntegrableOn φ F_c :=
    (hφ_cont.continuousOn.integrableOn_compact hKc).mono_set
      (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
  have hpt (u : UpperHalfPlane) (hu : u ∈ B_z) :
      ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2 ≤ (R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * φ u := by
    have hRu : R ≤ u.im := (hBz_sub hu).2
    have hpow_im : R ^ (w.k τ₀ - 2) * u.im ^ 2 ≤ u.im ^ (w.k τ₀) := by
      have hk2 := hw_ge τ₀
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
      (((continuous_apply j).comp (indefQuatForms_continuous f.2 c.out)).norm.pow 2).mul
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
  have hφ_inv (q : GammaBar D τ₀ K c.out) (u : UpperHalfPlane) :
      φ (barSmul D τ₀ hsplit K c.out q u) = φ u := by
    induction q using QuotientGroup.induction_on with | _ γ =>
    simp only [barSmul_mk, φ, mul_comm (‖_‖ ^ 2)]
    exact indefWeightNorm_sq_gammaStab_invariant hindef hsplit hw_ge hw_par hK f.2 c.out γ u
  have hK'_meas : MeasurableSet K' :=
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)).measurableSet.preimage
      UpperHalfPlane.continuous_coe.measurable
  have hK'_le_Fc : ∫ u in K', φ u ≤ (hS_fin.toFinset.card : ℝ) * ∫ u in F_c, φ u := by
    have hlin_eq : ∫⁻ u in K', ENNReal.ofReal (φ u) =
        ∑' q : GammaBar D τ₀ K c.out, ∫⁻ u in F_c,
          K'.indicator (fun w ↦ ENNReal.ofReal (φ w)) (barSmul D τ₀ hsplit K c.out q u) := by
      rw [← lintegral_indicator hK'_meas,
        lintegral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out]
    have hlin_sum : (∑' q : GammaBar D τ₀ K c.out, ∫⁻ u in F_c,
          K'.indicator (fun w ↦ ENNReal.ofReal (φ w)) (barSmul D τ₀ hsplit K c.out q u)) =
        ∑ q ∈ hS_fin.toFinset, ∫⁻ u in F_c,
          K'.indicator (fun w ↦ ENNReal.ofReal (φ w)) (barSmul D τ₀ hsplit K c.out q u) := by
      refine tsum_eq_sum fun q hq ↦ ?_
      simp only [Set.Finite.mem_toFinset] at hq
      refine setLIntegral_eq_zero (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
        (fun u hu ↦ ?_)
      have hnot : barSmul D τ₀ hsplit K c.out q u ∉ K' := fun hk' ↦
        hq ⟨u, quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out hu, hk'⟩
      simp [Set.indicator_of_notMem hnot]
    have hlin_bd : ∫⁻ u in K', ENNReal.ofReal (φ u) ≤
        (hS_fin.toFinset.card : ℝ≥0∞) * ∫⁻ u in F_c, ENNReal.ofReal (φ u) := by
      rw [hlin_eq, hlin_sum]
      calc ∑ q ∈ hS_fin.toFinset, ∫⁻ u in F_c,
              K'.indicator (fun w ↦ ENNReal.ofReal (φ w)) (barSmul D τ₀ hsplit K c.out q u)
          ≤ ∑ _q ∈ hS_fin.toFinset, ∫⁻ u in F_c, ENNReal.ofReal (φ u) := by
            refine Finset.sum_le_sum fun q _ ↦ lintegral_mono fun u ↦ ?_
            by_cases hu : barSmul D τ₀ hsplit K c.out q u ∈ K'
            · simp [Set.indicator_of_mem hu, hφ_inv]
            · simp [Set.indicator_of_notMem hu]
        _ = (hS_fin.toFinset.card : ℝ≥0∞) * ∫⁻ u in F_c, ENNReal.ofReal (φ u) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int_K' (ae_of_all _ fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hφ_int_Fc (ae_of_all _ fun _ ↦ by positivity)] at hlin_bd
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg
        (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) fun _ _ ↦ by positivity))] at hlin_bd
    exact hlin_bd
  calc ‖f.1 z c.out j‖ ^ 2
      ≤ (Real.pi * R ^ 2)⁻¹ * ∫ u in B_z, ‖f.1 u c.out j‖ ^ 2 * u.im ^ 2 := hmv
    _ ≤ (Real.pi * R ^ 2)⁻¹ * ((R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 * ∫ u in K', φ u) :=
          mul_le_mul_of_nonneg_left hBz_le_K' (by positivity)
    _ ≤ (Real.pi * R ^ 2)⁻¹ * ((R ^ (w.k τ₀ - 2))⁻¹ * ‖esym‖ ^ 2 *
          ((hS_fin.toFinset.card : ℝ) * ∫ u in F_c, φ u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK'_le_Fc (by positivity)) (by positivity)
    _ = B * ∫ u in F_c, φ u := by dsimp [B]; ring

end EvalBound

end Lib.HilbertGalois.Carayol
