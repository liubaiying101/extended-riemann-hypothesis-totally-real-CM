module

public import Lib.HilbertGalois.Carayol.CarayolGPrimePetersson
public import Lib.HilbertGalois.Carayol.CarayolGPrimePoincareMem
import Lib.HilbertGalois.Carayol.CarayolGPrimeBounds
import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Native `G'` Petersson Reproducing Property

Proves `gPrimePeterssonInner_poincareSeries`:
`gPrimePeterssonInner P_{z, c, v₀} f = ⟪e v₀, e (f.1 z c.out)⟫_ℂ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PoincareReprodGPrime

/-- **Petersson Reproducing Property on `G'`**:
`gPrimePeterssonInner ⟨P_{z, c, v₀}, _⟩ f = ⟪e v₀, e (f.1 z c.out)⟫_ℂ`. -/
theorem gPrimePeterssonInner_poincareSeries (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) (z : UpperHalfPlane)
    (v₀ : IndefWeightSpace F τ₀ w) (f : IndefGPrimeForms D τ₀ hsplit d w χ K) :
    gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat
      ⟨gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀,
       gPrimePoincareSeries_mem_indefGPrimeForms D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
         χ hχ_cen hNeat c z v₀⟩
      f = ⟪indefWeightUnitaryEquiv D τ₀ hindef w v₀,
            indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)⟫_ℂ := by
  classical
  have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
  let _ := Fintype.ofFinite (G'CurveComponents D d K)
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let P := gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀
  let F_c := gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  have hF_c_meas := measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
  have hcomp_zero (c' : G'CurveComponents D d K) (hc' : c' ≠ c) (y : UpperHalfPlane) :
      P y c'.out = 0 := by
    refine (tsum_congr fun γ ↦ ?_).trans tsum_zero
    split_ifs with hmem
    · exfalso; apply hc'
      have hrel : gPrimeCurveSetoid D d K c'.out c.out :=
        ⟨γ, ⟨(c.out⁻¹ * carayolSimilRatPosToAdelic γ * c'.out)⁻¹, K.inv_mem hmem⟩, by group⟩
      exact (Quotient.out_eq c').symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq c))
    · rfl
  have hp_single : gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat
        ⟨P, gPrimePoincareSeries_mem_indefGPrimeForms D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
          χ hχ_cen hNeat c z v₀⟩ f =
      ∫ y in F_c, ⟪e (P y c.out), e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀) := by
    simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype]
    refine Finset.sum_eq_single c (fun c' _ hc' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ c) h)
    simp_rw [hcomp_zero c' hc', map_zero, inner_zero_left, zero_mul, integral_zero]
  have h1_wit : c.out⁻¹ * carayolSimilRatPosToAdelic (1 : carayolSimilRatPos D d) * c.out ∈ K := by
    simp only [map_one, mul_one, inv_mul_cancel, K.one_mem]
  let G : UpperHalfPlane → ℂ := fun u ↦
    carayolBergman1D (w.k τ₀) z u * ⟪e v₀, e (f.1 u c.out)⟫_ℂ * (u.im : ℂ) ^ (w.k τ₀)
  let F_t : gPrimeGammaStab D d K c.out → UpperHalfPlane → ℂ := fun η y ↦
    ⟪e (gPrimePoincareSlashRep D τ₀ hsplit w χ η.1 z y v₀), e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀)
  have hF_t_eq (η : gPrimeGammaStab D d K c.out) (y : UpperHalfPlane) :
      F_t η y = G (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η) y) := by
    obtain ⟨d_η, _, hnrd, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η
    have hη_one : η.1.1.val = (1 : (cmCompositum F d)ˣ) •
        quatMap (algebraMap F (cmCompositum F d)) d_η.1.val := by rw [one_smul]; exact hη_d
    have hrep_eq := gPrimePoincareSlashRep_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d_η 1 hη_one z y
    rw [map_one, map_one, Units.val_one, inv_one, one_smul] at hrep_eq
    change ⟪e (gPrimePoincareSlashRep D τ₀ hsplit w χ η.1 z y v₀), e (f.1 y c.out)⟫_ℂ *
        (y.im : ℂ) ^ (w.k τ₀) = _
    rw [hrep_eq, hη_bar, barSmul_mk]
    let M := D.toGL2Real τ₀ hsplit d_η.1
    have hM_det : (M.det : ℝ) = 1 := by
      rw [(toGL2Real_trace_and_det D τ₀ hsplit d_η.1).2, hnrd, map_one]
    have hden_sq : ‖UpperHalfPlane.denom M y‖ ^ 2 = y.im / (M • y).im := by
      have him := UpperHalfPlane.im_smul_eq_div_normSq M y
      rw [hM_det, abs_one, one_mul] at him
      have hnsq_ne : Complex.normSq (UpperHalfPlane.denom M y) ≠ 0 :=
        (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero M y)).ne'
      rw [← Complex.normSq_eq_norm_sq, eq_div_iff (M • y).im_ne_zero, him]; field_simp [hnsq_ne]
    have hauto : D.indefWeightRep τ₀ w d_η.1 (f.1 y c.out) =
        (UpperHalfPlane.denom M y ^ (-(w.k τ₀ : ℤ))) • f.1 (M • y) c.out := by
      have h1 := f.2.1 η.1 d_η 1 hη_one c.out y
      have hfn : (fun u ↦ f.1 u (carayolSimilRatPosToAdelic η.1 * c.out)) = fun u ↦ f.1 u c.out :=
        funext fun u ↦ by
          have hmul : carayolSimilRatPosToAdelic η.1 * c.out =
              c.out * (c.out⁻¹ * carayolSimilRatPosToAdelic η.1 * c.out) := by group
          rw [hmul, f.2.2.1 _ η.2]
      rw [hfn, map_one, map_one, Units.val_one, one_smul] at h1
      simp only [indefSlash, hnrd, map_one, Complex.ofReal_one, one_zpow, one_mul] at h1
      exact h1.symm
    have hrep_adj : ⟪e (D.indefWeightRep τ₀ w d_η.1⁻¹ v₀), e (f.1 y c.out)⟫_ℂ =
        (UpperHalfPlane.denom M y ^ (-(w.k τ₀ : ℤ))) * ⟪e v₀, e (f.1 (M • y) c.out)⟫_ℂ := by
      have h_in := indefWeightUnitaryEquiv_inner_rep D τ₀ hindef w d_η.1
        (D.indefWeightRep τ₀ w d_η.1⁻¹ v₀) (f.1 y c.out)
      have hv0 : D.indefWeightRep τ₀ w d_η.1 (D.indefWeightRep τ₀ w d_η.1⁻¹ v₀) = v₀ := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          one_apply_eq_self]
      rw [hv0, hauto, map_smul, inner_smul_right, hnrd] at h_in
      simp only [map_one, one_zpow, Finset.prod_const_one, Complex.ofReal_one, one_mul] at h_in
      exact h_in.symm
    have hconj_den : starRingEnd ℂ ((UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))) *
          (UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ)) =
        (y.im : ℂ) ^ (-(w.k τ₀ : ℤ)) * ((M • y).im : ℂ) ^ (w.k τ₀) := by
      rw [map_zpow₀, ← mul_zpow, Complex.conj_mul', ← Complex.ofReal_pow, hden_sq,
        Complex.ofReal_div, div_zpow]
      simp only [zpow_neg, zpow_natCast, div_eq_mul_inv, inv_inv]
    have hpow_y : (y.im : ℂ) ^ (-(w.k τ₀ : ℤ)) * (y.im : ℂ) ^ (w.k τ₀) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr y.im_ne_zero))]
    simp only [poincareSlashRep, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, map_smul, inner_smul_left, hnrd, map_one, Complex.ofReal_one,
      one_zpow, mul_one, map_mul, map_zpow₀, carayolBergman1D_conj, hrep_adj]
    have hring (A B C D E : ℂ) : A * C * (D * B) * E = A * B * ((C * D) * E) := by ring
    have h_cancel (A B Yn Mv Yp : ℂ) (hYp : Yn * Yp = 1) :
        A * B * (Yn * Mv * Yp) = A * B * Mv := by
      rw [mul_right_comm Yn Mv Yp, hYp, one_mul]
    change _ = G (M • y)
    rw [show UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit d_η.1) y = UpperHalfPlane.denom M y from rfl,
      ← map_zpow₀ (starRingEnd ℂ), hring _ _ _ _ _, hconj_den, h_cancel _ _ _ _ _ hpow_y]
  have hc_berg : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀) z u :=
    continuous_const.mul (Continuous.pow (continuous_const.div
      (continuous_const.sub (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
      (fun u ↦ sub_conj_ne_zero z u)) _)
  have hG_cont : Continuous G :=
    (hc_berg.mul (Continuous.inner continuous_const (e.continuous.comp
      (indefGPrimeForms_continuous f.2 c.out)))).mul ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow _)
  obtain ⟨C_f, _, hCf⟩ :=
    indefGPrimeForms_bounded_on_uhp hF hindef hsplit 𝒪 hKo hNeat f.2 c
  have hbd_u (a : ℝ) (ha : 0 ≤ a) (nb : ℝ) (u : UpperHalfPlane) (hb : nb ≤ ‖e (f.1 u c.out)‖) :
      a * (‖carayolBergman1D (w.k τ₀) z u‖ * nb * u.im ^ (w.k τ₀)) ≤
        (a * C_f) * (‖carayolBergman1D (w.k τ₀) z u‖ * u.im ^ ((w.k τ₀ : ℝ) / 2)) := by
    have him : u.im ^ (w.k τ₀) = u.im ^ ((w.k τ₀ : ℝ) / 2) * u.im ^ ((w.k τ₀ : ℝ) / 2) := by
      rw [← Real.rpow_add u.im_pos, add_halves, Real.rpow_natCast]
    calc a * (‖carayolBergman1D (w.k τ₀) z u‖ * nb * u.im ^ (w.k τ₀))
        = (a * (u.im ^ ((w.k τ₀ : ℝ) / 2) * nb)) *
            (‖carayolBergman1D (w.k τ₀) z u‖ * u.im ^ ((w.k τ₀ : ℝ) / 2)) := by rw [him]; ring
      _ ≤ (a * C_f) * (‖carayolBergman1D (w.k τ₀) z u‖ * u.im ^ ((w.k τ₀ : ℝ) / 2)) := by
          have h1 : u.im ^ ((w.k τ₀ : ℝ) / 2) * nb ≤ C_f :=
            (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg u.im_pos.le _)).trans (hCf u)
          gcongr
  have hG_int : Integrable G := by
    refine ((integrable_norm_bergman_mul_im_rpow hk₀ z).const_mul (‖e v₀‖ * C_f)).mono'
      hG_cont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have hnorm : ‖G u‖ ≤ ‖e v₀‖ * (‖carayolBergman1D (w.k τ₀) z u‖ * ‖e (f.1 u c.out)‖ * u.im ^ (w.k τ₀)) := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (e v₀) (e (f.1 u c.out))
      calc ‖G u‖ = ‖carayolBergman1D (w.k τ₀) z u‖ * ‖⟪e v₀, e (f.1 u c.out)⟫_ℂ‖ * u.im ^ (w.k τ₀) := by
            simp only [G, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg u.im_pos.le]
        _ ≤ ‖e v₀‖ * (‖carayolBergman1D (w.k τ₀) z u‖ * ‖e (f.1 u c.out)‖ * u.im ^ (w.k τ₀)) := by
            rw [← mul_assoc (‖e v₀‖), mul_left_comm (‖e v₀‖)]; gcongr
    exact hnorm.trans (hbd_u ‖e v₀‖ (norm_nonneg _) ‖e (f.1 u c.out)‖ u le_rfl)
  have huf := integral_uhp_eq_tsum_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c hG_cont hG_int
  have hF_sum : Summable fun η : gPrimeGammaStab D d K c.out ↦ ∫ y in F_c, ‖F_t η y‖ :=
    huf.1.congr fun η ↦ setIntegral_congr_fun hF_c_meas fun y _ ↦ by rw [hF_t_eq η y]
  have hF_int (η : gPrimeGammaStab D d K c.out) : Integrable (F_t η) (volume.restrict F_c) := by
    have hcont : Continuous (F_t η) :=
      (funext (hF_t_eq η) ▸ hG_cont.comp
        (barSmulHomeo D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η)).continuous)
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hKo hNeat c)).mono_set
      (gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c)
  have htsum_pt (y : UpperHalfPlane) :
      ⟪e (P y c.out), e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀) =
        ∑' η : gPrimeGammaStab D d K c.out, F_t η y := by
    let L_y : IndefWeightSpace F τ₀ w →L[ℝ] ℂ :=
      { toFun := fun x ↦ ⟪e x, e (f.1 y c.out)⟫_ℂ * (y.im : ℂ) ^ (w.k τ₀)
        map_add' := fun x₁ x₂ ↦ by rw [map_add, inner_add_left, add_mul]
        map_smul' := fun r x ↦ by
          have hrx : r • x = (r : ℂ) • x := by ext j; simp only [Algebra.smul_def]; rfl
          rw [RingHom.id_apply, hrx, e.map_smul, inner_smul_left, Complex.conj_ofReal, mul_assoc,
            Complex.real_smul]
        cont := (Continuous.inner e.continuous continuous_const).mul continuous_const }
    have hsum_y := gPrimePoincareSeries_summable_gammaStab D τ₀ hF hindef hsplit 𝒪 hk₀
      hw_ge hw_par χ hχ_cen hNeat c z y v₀ h1_wit
    have heq_y := gPrimePoincareSeries_eq_tsum_gammaStab D τ₀ hsplit w χ K c z y v₀ h1_wit
    simp only [mul_one] at heq_y hsum_y
    change L_y (P y c.out) = ∑' η, L_y _
    rw [show P y c.out = _ from heq_y, L_y.map_tsum hsum_y]
  have hp_uhp : gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat
        ⟨P, gPrimePoincareSeries_mem_indefGPrimeForms D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
          χ hχ_cen hNeat c z v₀⟩ f =
      ∫ u : UpperHalfPlane, G u := by
    have := countable_gammaBar D τ₀ hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c
    have : Countable (gPrimeGammaStab D d K c.out) :=
      (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c).countable
    rw [hp_single, setIntegral_congr_fun hF_c_meas (fun y _ ↦ htsum_pt y),
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
      tsum_congr (fun η ↦ setIntegral_congr_fun hF_c_meas fun y _ ↦ hF_t_eq η y), ← huf.2]
  rw [hp_uhp]
  let ι := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  have hi_le (i : ι) (u : UpperHalfPlane) : ‖(e (f.1 u c.out)).ofLp i‖ ≤ ‖e (f.1 u c.out)‖ := by
    have hsq : ‖(e (f.1 u c.out)).ofLp i‖ ^ 2 ≤ ‖e (f.1 u c.out)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(e (f.1 u c.out)).ofLp j‖) (Finset.mem_univ i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hdiff_sum {s : Finset ι} {g : ι → ℂ → ℂ} (hg : ∀ j ∈ s, DifferentiableOn ℂ (g j) {u : ℂ | 0 < u.im}) :
      DifferentiableOn ℂ (fun u ↦ ∑ j ∈ s, g j u) {u : ℂ | 0 < u.im} := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, differentiableOn_const]
    | @insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (hg a (Finset.mem_insert_self _ _)).fun_add
          (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  have hrep_i (i : ι) :
      ∫ u : UpperHalfPlane, carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i *
          (u.im : ℂ) ^ (w.k τ₀) = (e (f.1 z c.out)).ofLp i := by
    have hhol : DifferentiableOn ℂ (fun u : ℂ ↦ (e (f.1 (UpperHalfPlane.ofComplex u) c.out)).ofLp i)
        {u : ℂ | 0 < u.im} := by
      have hexp (u : UpperHalfPlane) :
          (e (f.1 u c.out)).ofLp i = ∑ j : ι, f.1 u c.out j * (e (Pi.single j 1)).ofLp i := by
        have hsum : f.1 u c.out = ∑ j : ι, f.1 u c.out j • Pi.single j (1 : ℂ) := by
          ext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hof (s : Finset ι) (v : ι → EuclideanSpace ℂ ι) :
            (∑ j ∈ s, v j).ofLp i = ∑ j ∈ s, (v j).ofLp i := by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
          | @insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]
        conv_lhs => rw [hsum, map_sum, hof]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      exact (hdiff_sum fun j _ ↦ (f.2.2.2 c.out j).mul_const _).congr fun u _ ↦ hexp (UpperHalfPlane.ofComplex u)
    exact bergman_reproducing hk₀ z (f := fun u : UpperHalfPlane ↦ (e (f.1 u c.out)).ofLp i) hhol
      fun u ↦ (mul_le_mul_of_nonneg_left (hi_le i u) (Real.rpow_nonneg u.im_pos.le _)).trans (hCf u)
  have hint_i (i : ι) : Integrable (fun u : UpperHalfPlane ↦
      starRingEnd ℂ ((e v₀).ofLp i) *
        (carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i * (u.im : ℂ) ^ (w.k τ₀))) := by
    have hcont_i : Continuous (fun u : UpperHalfPlane ↦
        carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i * (u.im : ℂ) ^ (w.k τ₀)) :=
      (hc_berg.mul ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp (e.continuous.comp
        (indefGPrimeForms_continuous f.2 c.out)))).mul ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow _)
    refine ((integrable_norm_bergman_mul_im_rpow hk₀ z).const_mul (‖(e v₀).ofLp i‖ * C_f)).mono'
      (continuous_const.mul hcont_i).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    simpa only [norm_mul, Complex.norm_conj, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg u.im_pos.le] using
      hbd_u ‖(e v₀).ofLp i‖ (norm_nonneg _) ‖(e (f.1 u c.out)).ofLp i‖ u (hi_le i u)
  let g_i (i : ι) (u : UpperHalfPlane) : ℂ := starRingEnd ℂ ((e v₀).ofLp i) *
    (carayolBergman1D (w.k τ₀) z u * (e (f.1 u c.out)).ofLp i * (u.im : ℂ) ^ (w.k τ₀))
  have hint_sum (s : Finset ι) : Integrable (fun u ↦ ∑ i ∈ s, g_i i u) ∧
      ∫ u : UpperHalfPlane, ∑ i ∈ s, g_i i u = ∑ i ∈ s, ∫ u : UpperHalfPlane, g_i i u := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero ℍ ℂ volume, by rw [integral_zero]⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_i a).add ih.1, (integral_add (hint_i a) ih.1).trans (by rw [ih.2])⟩
  have hG_sum : ∀ u : UpperHalfPlane, G u = ∑ i : ι, g_i i u := fun u ↦ by
    have hring2 (A B C D : ℂ) : A * (C * B) * D = C * (A * B * D) := by ring
    dsimp only [G, g_i]; rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm ((e (f.1 u c.out)).ofLp i)]
    exact hring2 _ _ _ _
  simp_rw [hG_sum, (hint_sum Finset.univ).2, g_i, integral_const_mul, hrep_i]
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, mul_comm]

end PoincareReprodGPrime

end Lib.HilbertGalois.Carayol
