module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeForms
public import Lib.HilbertGalois.Carayol.CarayolGPrimeFund
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Lib.HilbertGalois.Carayol.CarayolGPrimeBounds
import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Petersson Inner Product Space on `IndefGPrimeForms`

Defines `gPrimePeterssonInner`, `integrableOn_gPrimePetersson_comp`, `gPrimePeterssonCore`,
and `gPrimePeterssonInnerSpace`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimePetersson

/-- `H_c`-invariant Petersson inner product on `IndefGPrimeForms D τ₀ hsplit d w χ K`. -/
def gPrimePeterssonInner (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (f₁ f₂ : IndefGPrimeForms D τ₀ hsplit d w χ K) : ℂ :=
  ∑ᶠ c : G'CurveComponents D d K,
    ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
      ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out),
        indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)

lemma integrableOn_gPrimePetersson_comp (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (f₁ f₂ : IndefGPrimeForms D τ₀ hsplit d w χ K) (c : G'CurveComponents D d K) :
    IntegrableOn (fun z : UpperHalfPlane ↦
        ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out),
          indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀))
      (gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) := by
  have hcont : Continuous (fun z : UpperHalfPlane ↦
      ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out),
        indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)) :=
    ((Continuous.inner ((indefWeightUnitaryEquiv D τ₀ hindef w).continuous.comp
        (indefGPrimeForms_continuous f₁.2 c.out))
      ((indefWeightUnitaryEquiv D τ₀ hindef w).continuous.comp
        (indefGPrimeForms_continuous f₂.2 c.out)))).mul
      ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow (w.k τ₀))
  exact (hcont.continuousOn.integrableOn_compact
    (isCompact_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hKo hNeat c)).mono_set
    (gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c)

private lemma uhp_open_measure_pos' {U : Set UpperHalfPlane} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure UpperHalfPlane) U := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hU_c := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hg_meas : Measurable (fun w : ℂ ↦ (((1 / ‖w.im‖₊) ^ 2 : NNReal) : ENNReal)) :=
    ENNReal.continuous_coe.measurable.comp (((measurable_const (a := (1 : NNReal))).div
      (continuous_nnNorm.comp Complex.continuous_im).measurable).pow_const 2)
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, lintegral_eq_zero_iff hg_meas] at h0
  have h0' := (ae_restrict_iff' hU_c.measurableSet).mp h0
  have hnull : (volume : Measure ℂ) ((UpperHalfPlane.coe : UpperHalfPlane → ℂ) '' U) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [h0'] with w hw hwU
    rcases hwU with ⟨u, hu, rfl⟩
    exact absurd (sq_eq_zero_iff.mp (ENNReal.coe_eq_zero.mp (hw ⟨u, hu, rfl⟩)))
      (div_ne_zero one_ne_zero (nnNorm_ne_zero_iff.mpr u.im_ne_zero))
  exact (hU_c.measure_pos volume (hne.image _)).ne' hnull

private lemma re_inner_self_mul_im_pow' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) (r : ℝ) (k : ℕ) : (⟪v, v⟫_ℂ * (r : ℂ) ^ k).re = ‖v‖ ^ 2 * r ^ k := by
  rw [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact congrArg (· * r ^ k) (by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v)

/-- `InnerProductSpace.Core` for the Petersson inner product on `IndefGPrimeForms`. -/
@[instance_reducible]
def gPrimePeterssonCore (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) :
    InnerProductSpace.Core ℂ (IndefGPrimeForms D τ₀ hsplit d w χ K) where
  inner f₁ f₂ := gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat f₁ f₂
  conj_inner_symm f₁ f₂ := by
    have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
    let _ := Fintype.ofFinite (G'CurveComponents D d K)
    simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype, starRingEnd_apply, star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← starRingEnd_apply, ← integral_conj]
    refine setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      fun z _ ↦ by simp only [map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]
  re_inner_nonneg f := by
    have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
    let _ := Fintype.ofFinite (G'CurveComponents D d K)
    change 0 ≤ (gPrimePeterssonInner D τ₀ hF hindef hsplit 𝒪 w χ hNeat f f).re
    simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype, Complex.re_sum]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (integrableOn_gPrimePetersson_comp D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat f f c)]
    refine setIntegral_nonneg (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      fun z _ ↦ by rw [Complex.reCLM_apply, re_inner_self_mul_im_pow']; positivity
  add_left f₁ f₂ g := by
    have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
    let _ := Fintype.ofFinite (G'CurveComponents D d K)
    simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← integral_add
      (integrableOn_gPrimePetersson_comp D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat f₁ g c)
      (integrableOn_gPrimePetersson_comp D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat f₂ g c)]
    refine setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      fun z _ ↦ by
      change ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f₁.1 z c.out + f₂.1 z c.out),
          indefWeightUnitaryEquiv D τ₀ hindef w (g.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) = _
      rw [map_add, inner_add_left, add_mul]
  smul_left f₁ f₂ r := by
    have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
    let _ := Fintype.ofFinite (G'CurveComponents D d K)
    simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c)
      fun z _ ↦ by
      change ⟪indefWeightUnitaryEquiv D τ₀ hindef w (r • f₁.1 z c.out),
          indefWeightUnitaryEquiv D τ₀ hindef w (f₂.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) = _
      rw [map_smul, inner_smul_left]; ring
  definite f hf := by
    have := finite_gPrimeCurveComponents hF hindef 𝒪 d hKo
    let _ := Fintype.ofFinite (G'CurveComponents D d K)
    have hre := congrArg Complex.re hf
    simp only [gPrimePeterssonInner, finsum_eq_sum_of_fintype, Complex.re_sum,
      Complex.zero_re] at hre
    let φ (c : G'CurveComponents D d K) (z : UpperHalfPlane) : ℝ :=
      ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)‖ ^ 2 * z.im ^ (w.k τ₀)
    have hφ_eq (c : G'CurveComponents D d K) (z : UpperHalfPlane) :
        (⟪indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out),
            indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)).re = φ c z :=
      re_inner_self_mul_im_pow' _ _ _
    have hcomp_zero (c : G'CurveComponents D d K) :
        ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c, φ c z = 0 := by
      have hterm (c' : G'CurveComponents D d K) :
          0 ≤ (∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c',
            ⟪indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c'.out),
              indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c'.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀)).re := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (integrableOn_gPrimePetersson_comp D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat f f c')]
        exact setIntegral_nonneg (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c')
          fun z _ ↦ by rw [Complex.reCLM_apply, hφ_eq]; positivity
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hterm c').mp hre c (Finset.mem_univ c)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (integrableOn_gPrimePetersson_comp D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat f f c)] at hc0
      simpa only [Complex.reCLM_apply, hφ_eq] using hc0
    apply Subtype.ext; change (f : IndefGPrimeFn D τ₀ d w) = 0
    rw [indefGPrimeForms_eq_zero_iff_components D τ₀ hsplit w χ K f.2]
    intro c z
    have hφ_cont : Continuous (φ c) := (((indefWeightUnitaryEquiv D τ₀ hindef w).continuous.comp
      (indefGPrimeForms_continuous f.2 c.out)).norm.pow 2).mul (UpperHalfPlane.continuous_im.pow (w.k τ₀))
    have hφ_int : IntegrableOn (φ c) (gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) :=
      (hφ_cont.continuousOn.integrableOn_compact
        (isCompact_gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hKo hNeat c)).mono_set
        (gPrimeFundDomain_subset_compact τ₀ hF hindef hsplit 𝒪 hNeat c)
    have hlin_tile : ∫⁻ w in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        ENNReal.ofReal (φ c w) = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun _ ↦ by positivity),
        hcomp_zero c, ENNReal.ofReal_zero]
    let K_D := D.adelicOrderUnits 𝒪
    let q_c := gPrimeQuatFactor c
    let H := gPrimeSubgroupH τ₀ 𝒪 hNeat c
    let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c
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
    have hφ_inv (h : H) (u : UpperHalfPlane) :
        φ c (barSmul D τ₀ hsplit K_D q_c h.1 u) = φ c u := by
      have hsq : ∀ g_val : UpperHalfPlane, (g_val.im ^ ((w.k τ₀ : ℝ) / 2) *
          ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 g_val c.out)‖) ^ 2 = φ c g_val := fun g_val ↦ by
        dsimp [φ]; rw [mul_pow, ← Real.rpow_natCast (g_val.im ^ ((w.k τ₀ : ℝ) / 2)) 2,
          ← Real.rpow_mul g_val.im_pos.le, show ((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = (w.k τ₀ : ℝ) by
            push_cast; ring, Real.rpow_natCast, mul_comm]
      rw [← hsq _, ← hsq _]; congr 1
      exact gPrimeWeightNorm_invariant τ₀ hindef hsplit 𝒪 hNeat f.2 c h u
    have hlin_all : ∫⁻ w : UpperHalfPlane, ENNReal.ofReal (φ c w) = 0 := by
      rw [lintegral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪
        (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c, ← eProd.tsum_eq, tsum_prod']
      calc ∑' h : H, ∑' r : GammaBar D τ₀ K_D q_c ⧸ H,
              ∫⁻ u in F_dom, ENNReal.ofReal (φ c (barSmul D τ₀ hsplit K_D q_c (h.1 * r.out⁻¹) u))
          = ∑' h : H, ∑' r : GammaBar D τ₀ K_D q_c ⧸ H,
              ∫⁻ u in F_dom, ENNReal.ofReal (φ c (barSmul D τ₀ hsplit K_D q_c h.1
                (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ u))) := by
              refine tsum_congr fun h ↦ tsum_congr fun r ↦ ?_; simp_rw [barSmul_mul]
        _ = ∑' h : H, ∫⁻ u in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
              ENNReal.ofReal (φ c (barSmul D τ₀ hsplit K_D q_c h.1 u)) :=
              tsum_congr fun h ↦ (lintegral_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c
                fun u ↦ ENNReal.ofReal (φ c (barSmul D τ₀ hsplit K_D q_c h.1 u))).symm
        _ = ∑' _ : H, ∫⁻ u in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
              ENNReal.ofReal (φ c u) := tsum_congr fun h ↦ by simp_rw [hφ_inv h]
        _ = 0 := by simp_rw [hlin_tile, tsum_zero]
    have hφ_ae : ∀ᵐ w : UpperHalfPlane, φ c w = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hφ_cont.measurable.ennreal_ofReal)).mp hlin_all] with w hw
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hw) (by positivity)
    have hφ_zero : φ c z = 0 := by
      by_contra hnz
      have hpos : 0 < φ c z := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
      have hnull : (volume : Measure UpperHalfPlane) {w | 0 < φ c w} = 0 :=
        measure_mono_null (fun w hw ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; exact ne_of_gt hw) hφ_ae
      exact (uhp_open_measure_pos' (isOpen_lt continuous_const hφ_cont) ⟨z, hpos⟩).ne' hnull
    have hnorm0 : ‖indefWeightUnitaryEquiv D τ₀ hindef w (f.1 z c.out)‖ = 0 :=
      (mul_eq_zero.mp hφ_zero).elim eq_zero_of_pow_eq_zero (fun h2 ↦ absurd h2 (pow_ne_zero _ z.im_ne_zero))
    exact (indefWeightUnitaryEquiv D τ₀ hindef w).injective (by simpa using norm_eq_zero.mp hnorm0)

/-- `InnerProductSpace ℂ` instance for `IndefGPrimeForms` compatible with `gPrimePeterssonCore`. -/
@[instance_reducible]
def gPrimePeterssonInnerSpace (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) :
    let cd := gPrimePeterssonCore D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat
    let _ : NormedAddCommGroup (IndefGPrimeForms D τ₀ hsplit d w χ K) := cd.toNormedAddCommGroup
    InnerProductSpace ℂ (IndefGPrimeForms D τ₀ hsplit d w χ K) :=
  let cd := gPrimePeterssonCore D τ₀ hF hindef hsplit 𝒪 w χ hKo hNeat
  let _ : NormedAddCommGroup (IndefGPrimeForms D τ₀ hsplit d w χ K) := cd.toNormedAddCommGroup
  let _ : Inner ℂ (IndefGPrimeForms D τ₀ hsplit d w χ K) := cd.toInner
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

end GPrimePetersson

end Lib.HilbertGalois.Carayol
