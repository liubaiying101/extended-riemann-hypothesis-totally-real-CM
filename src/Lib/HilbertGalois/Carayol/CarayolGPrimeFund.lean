module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeEmb
public import Lib.HilbertGalois.Carayol.CarayolOrbitalUnfold
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Fundamental Domain `gPrimeFundDomain` for `gPrimeGammaStab`

Defines `gPrimeFundDomain`, proves `measurableSet_gPrimeFundDomain`,
`measure_gPrimeFundDomain_lt_top`, and `integral_uhp_eq_tsum_gPrimeFundDomain`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section FundDomain

/-- Measurable finite-volume fundamental domain for `gPrimeSubgroupH c` acting on `ℍ`. -/
def gPrimeFundDomain {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    Set UpperHalfPlane :=
  conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl
    (gPrimeQuatFactor c) (gPrimeSubgroupH τ₀ 𝒪 hNeat c)

lemma measurableSet_gPrimeFundDomain {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    MeasurableSet (gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) :=
  (conjOrbitFundDomain_spec D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl
    (gPrimeQuatFactor c) (gPrimeSubgroupH τ₀ 𝒪 hNeat c)).2.2

lemma measure_gPrimeFundDomain_lt_top {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    volume (gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) < ⊤ := by
  classical
  have := finite_quot_gPrimeSubgroupH τ₀ 𝒪 hKo hNeat c
  let _ := Fintype.ofFinite
    (GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c)
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c)
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c)
  have htile (r : GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c) :
      volume (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹ '' F₀) ≤ volume F_dom := by
    have hpre : barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹ ⁻¹'
        (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹ '' F₀) = F₀ :=
      (barSmulHomeo D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹).injective.preimage_image F₀
    rw [← (measurePreserving_barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹).measure_preimage
      ((conjOrbitFundDomain_spec D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl
        (gPrimeQuatFactor c) (gPrimeSubgroupH τ₀ 𝒪 hNeat c)).1 r).nullMeasurableSet, hpre]
    exact measure_mono Set.sdiff_subset
  refine (measure_iUnion_le _).trans_lt ?_
  calc ∑' r : GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c,
        volume (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹ '' F₀)
      ≤ ∑' _ : GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c,
          volume F_dom := tsum_le_tsum htile
    _ < ⊤ := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top
          (measure_quatFundDomain_lt_top D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c))

omit [Algebra F New.Ω] in
private lemma integral_uhp_eq_tsum_conjOrbitFundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K_D : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K_D : Set D.QuatAdelic)) (hK : K_D ≤ D.adelicOrderUnits 𝒪) (q_c : D.QuatAdelic)
    (H : Subgroup (GammaBar D τ₀ K_D q_c))
    {f : UpperHalfPlane → ℂ} (hf_cont : Continuous f) (hf : Integrable f) :
    (Summable fun h : H ↦
        ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H,
          ‖f (barSmul D τ₀ hsplit K_D q_c h.1 z)‖) ∧
      ∫ z : UpperHalfPlane, f z =
        ∑' h : H,
          ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H,
            f (barSmul D τ₀ hsplit K_D q_c h.1 z) := by
  let G_bar := GammaBar D τ₀ K_D q_c
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c
  let D_conj := conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H
  let eProd : (H × (G_bar ⧸ H)) ≃ G_bar :=
    { toFun p := p.1.1 * p.2.out⁻¹
      invFun q :=
        let r : G_bar ⧸ H := QuotientGroup.mk q⁻¹
        (⟨q * r.out, by
          have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
          change r.out⁻¹ * q⁻¹ ∈ H at h
          simpa only [mul_inv_rev, inv_inv] using H.inv_mem h⟩, r)
      left_inv p := by
        have hr : QuotientGroup.mk (p.1.1 * p.2.out⁻¹)⁻¹ = p.2 := by
          conv_rhs => rw [← QuotientGroup.out_eq' p.2]
          refine QuotientGroup.eq.mpr ?_
          simp [mul_assoc]
        exact Prod.ext (Subtype.ext (by dsimp only; rw [hr]; simp [mul_assoc])) hr
      right_inv q := by simp [mul_assoc] }
  have hfund := integral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c hf
  have hsum_prod : Summable fun p : H × (G_bar ⧸ H) ↦
      ∫ z in F_dom, ‖f (barSmul D τ₀ hsplit K_D q_c p.1.1 (barSmul D τ₀ hsplit K_D q_c p.2.out⁻¹ z))‖ :=
    (eProd.summable_iff.mpr hfund.1).congr fun p ↦ by
      simp only [Function.comp_apply, eProd, Equiv.coe_fn_mk, barSmul_mul]; rfl
  have hconj (h : H) :
      IntegrableOn (fun w ↦ f (barSmul D τ₀ hsplit K_D q_c h.1 w)) D_conj ∧
        ∫ w in D_conj, f (barSmul D τ₀ hsplit K_D q_c h.1 w) =
          ∑' r : G_bar ⧸ H, ∫ z in F_dom,
            f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z)) :=
    conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H
      (G := fun w ↦ f (barSmul D τ₀ hsplit K_D q_c h.1 w))
      (hf_cont.comp (barSmulHomeo D τ₀ hsplit K_D q_c h.1).continuous)
      (by simpa only [F_dom, G_bar] using hsum_prod.prod_factor h)
  have hnorm_conj (h : H) :
      ∫ w in D_conj, ‖f (barSmul D τ₀ hsplit K_D q_c h.1 w)‖ =
        ∑' r : G_bar ⧸ H, ∫ z in F_dom,
          ‖f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ := by
    have hF_sub := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK q_c
    have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK q_c).choose_spec.1
    have hfac_real : Summable fun r : G_bar ⧸ H ↦
        ∫ z in F_dom, ‖f (barSmul D τ₀ hsplit K_D q_c h.1
          (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ := by
      simpa only [F_dom, G_bar] using hsum_prod.prod_factor h
    have hfac : Summable fun r : G_bar ⧸ H ↦
        ((∫ z in F_dom, ‖f (barSmul D τ₀ hsplit K_D q_c h.1
            (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ : ℝ) : ℂ) :=
      Complex.summable_ofReal.mpr hfac_real
    have hres := conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H
      (G := fun w ↦ ((‖f (barSmul D τ₀ hsplit K_D q_c h.1 w)‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (hf_cont.norm.comp (barSmulHomeo D τ₀ hsplit K_D q_c h.1).continuous))
      (by simpa only [F_dom, G_bar, Complex.norm_real, norm_norm] using hsum_prod.prod_factor h)
    have hint_r_real (r : G_bar ⧸ H) :
        IntegrableOn (fun z ↦ ‖f (barSmul D τ₀ hsplit K_D q_c h.1
            (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖) F_dom :=
      (((hf_cont.norm.comp (barSmulHomeo D τ₀ hsplit K_D q_c h.1).continuous).comp
          (barSmulHomeo D τ₀ hsplit K_D q_c r.out⁻¹).continuous).continuousOn.integrableOn_compact
        hKc).mono_set hF_sub
    have hint_r (r : G_bar ⧸ H) :
        IntegrableOn (fun z ↦ ((‖f (barSmul D τ₀ hsplit K_D q_c h.1
            (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ : ℝ) : ℂ)) F_dom :=
      ((Complex.continuous_ofReal.comp
        ((hf_cont.norm.comp (barSmulHomeo D τ₀ hsplit K_D q_c h.1).continuous).comp
          (barSmulHomeo D τ₀ hsplit K_D q_c r.out⁻¹).continuous)).continuousOn.integrableOn_compact
        hKc).mono_set hF_sub
    have hre := congrArg Complex.re hres.2
    rw [show (∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H,
            ((‖f (barSmul D τ₀ hsplit K_D q_c h.1 w)‖ : ℝ) : ℂ)).re =
          ∫ w in D_conj, ‖f (barSmul D τ₀ hsplit K_D q_c h.1 w)‖ from by
        change Complex.reCLM (∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c H, _) = _
        rw [← Complex.reCLM.integral_comp_comm hres.1]; rfl] at hre
    have hts : (∑' r : GammaBar D τ₀ K_D q_c ⧸ H,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c,
            ((‖f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ : ℝ) : ℂ)).re =
        ∑' r : G_bar ⧸ H, ∫ z in F_dom,
          ‖f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ := by
      have hfac' : Summable fun r : GammaBar D τ₀ K_D q_c ⧸ H ↦
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c,
            ((‖f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ : ℝ) : ℂ) := by
        refine Summable.congr hfac fun r ↦ ?_
        have hl := (Complex.ofRealCLM.integral_comp_comm (hint_r_real r)).symm
        simpa only [F_dom, G_bar, Complex.ofRealCLM_apply] using hl
      rw [Complex.re_tsum hfac']
      refine tsum_congr fun r ↦ ?_
      have hint_rr : Integrable (fun z ↦ ((‖f (barSmul D τ₀ hsplit K_D q_c h.1
            (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ : ℝ) : ℂ))
          (volume.restrict (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c)) := hint_r r
      change Complex.reCLM (∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK q_c, _) = _
      rw [← Complex.reCLM.integral_comp_comm hint_rr]; rfl
    exact hre.trans hts
  have hsum_H_prod : Summable fun h : H ↦
      ∑' r : G_bar ⧸ H, ∫ z in F_dom,
        ‖f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z))‖ :=
    (hsum_prod.hasSum.prod_fiberwise fun h ↦
      (by simpa only [F_dom, G_bar] using hsum_prod.prod_factor h :
        Summable fun r ↦ _).hasSum).summable
  have hsum_H : Summable fun h : H ↦ ∫ w in D_conj, ‖f (barSmul D τ₀ hsplit K_D q_c h.1 w)‖ :=
    hsum_H_prod.congr fun h ↦ (hnorm_conj h).symm
  refine ⟨hsum_H, ?_⟩
  rw [hfund.2, ← eProd.tsum_eq]
  have hsum_prod_val : Summable fun p : H × (G_bar ⧸ H) ↦
      ∫ z in F_dom, f (barSmul D τ₀ hsplit K_D q_c p.1.1 (barSmul D τ₀ hsplit K_D q_c p.2.out⁻¹ z)) :=
    Summable.of_norm_bounded hsum_prod fun p ↦ norm_integral_le_integral_norm _
  calc ∑' p : H × (G_bar ⧸ H),
          ∫ z in F_dom, f (barSmul D τ₀ hsplit K_D q_c (p.1.1 * p.2.out⁻¹) z)
      = ∑' p : H × (G_bar ⧸ H),
          ∫ z in F_dom, f (barSmul D τ₀ hsplit K_D q_c p.1.1 (barSmul D τ₀ hsplit K_D q_c p.2.out⁻¹ z)) :=
          tsum_congr fun p ↦ by simp only [barSmul_mul]
    _ = ∑' h : H, ∑' r : G_bar ⧸ H,
          ∫ z in F_dom, f (barSmul D τ₀ hsplit K_D q_c h.1 (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ z)) :=
          hsum_prod_val.tsum_prod
    _ = ∑' h : H, ∫ w in D_conj, f (barSmul D τ₀ hsplit K_D q_c h.1 w) :=
          tsum_congr fun h ↦ (hconj h).2.symm

lemma integral_uhp_eq_tsum_gPrimeFundDomain {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K)
    {f : UpperHalfPlane → ℂ} (hf_cont : Continuous f) (hf : Integrable f) :
    (Summable fun γ : gPrimeGammaStab D d K c.out ↦
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
          ‖f (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) (gPrimeToGammaBar τ₀ 𝒪 hNeat c γ) z)‖) ∧
      ∫ z : UpperHalfPlane, f z =
        ∑' γ : gPrimeGammaStab D d K c.out,
          ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
            f (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) (gPrimeToGammaBar τ₀ 𝒪 hNeat c γ) z) := by
  let H := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  let eH : gPrimeGammaStab D d K c.out ≃ H :=
    Equiv.ofBijective (fun γ ↦ ⟨gPrimeToGammaBar τ₀ 𝒪 hNeat c γ, ⟨γ, rfl⟩⟩)
      ⟨fun γ₁ γ₂ h ↦ injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c (congrArg Subtype.val h),
       fun ⟨_, γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩
  have h0 := integral_uhp_eq_tsum_conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c) H hf_cont hf
  exact ⟨(eH.summable_iff.mpr h0.1).congr fun _ ↦ rfl, h0.2.trans (eH.tsum_eq _).symm⟩

end FundDomain

end Lib.HilbertGalois.Carayol
