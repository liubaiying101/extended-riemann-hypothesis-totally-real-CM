module

public import Lib.HilbertGalois.Carayol.CarayolBergman1D
public import Lib.HilbertGalois.Carayol.CarayolGPrimeEmb
public import Lib.HilbertGalois.Carayol.CarayolGPrimeForms
public import Lib.HilbertGalois.Carayol.CarayolUnitaryWeight
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolQuatGammaCompact

/-!
# `H_c`-Invariance, Uniform Boundedness, and Bergman Reproducing Formula on `IndefGPrimeForms`

Proves:
1. `gPrimeWeightInner_invariant` and `gPrimeWeightNorm_invariant`: `gPrimeSubgroupH c`-invariance.
2. `exists_isCompact_uhp_gPrimeSubgroupH` and `indefGPrimeForms_bounded_on_uhp`.
3. `indefGPrimeForms_bergman_reproducing`: componentwise 1D Bergman reproducing property.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField InnerProductSpace

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma gPrimeWeightInner_at_elem {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {K : Subgroup (carayolSimilAdelic D d)}
    {f₁ f₂ : IndefGPrimeFn D τ₀ d w} (hf₁ : f₁ ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (hf₂ : f₂ ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (g : carayolSimilAdelic D d) (η : gPrimeGammaStab D d K g)
    (d₀ : D.plusGroup τ₀) (hnrd : D.nrd d₀.1.val = 1)
    (hη_d₀ : η.1.1.val = quatMap (algebraMap F (cmCompositum F d)) d₀.1.val) (z : UpperHalfPlane) :
    let e := indefWeightUnitaryEquiv D τ₀ hindef w
    let z' := D.toGL2Real τ₀ hsplit d₀.1 • z
    ⟪e (f₁ z' g), e (f₂ z' g)⟫_ℂ * (z'.im : ℂ) ^ (w.k τ₀) =
      ⟪e (f₁ z g), e (f₂ z g)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) := by
  intro e z'
  have hauto (f : IndefGPrimeFn D τ₀ d w) (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K) :
      indefSlash D τ₀ hsplit w d₀.1 (fun u ↦ f u g) z = D.indefWeightRep τ₀ w d₀.1 (f z g) := by
    have h1 := hf.1 η.1 d₀ 1 (by rw [one_smul]; exact hη_d₀) g z
    have hfn : (fun u ↦ f u (carayolSimilRatPosToAdelic η.1 * g)) = fun u ↦ f u g :=
      funext fun u ↦ by
        have hmul : carayolSimilRatPosToAdelic η.1 * g =
            g * (g⁻¹ * carayolSimilRatPosToAdelic η.1 * g) := by
          group
        rw [hmul, hf.2.1 _ η.2]
    rw [hfn, map_one, map_one, Units.val_one, one_smul] at h1
    exact h1
  have hRHS : ⟪e (D.indefWeightRep τ₀ w d₀.1 (f₁ z g)),
        e (D.indefWeightRep τ₀ w d₀.1 (f₂ z g))⟫_ℂ = ⟪e (f₁ z g), e (f₂ z g)⟫_ℂ := by
    dsimp only [e]
    rw [indefWeightUnitaryEquiv_inner_rep, hnrd]
    simp only [map_one, one_zpow, Finset.prod_const_one, Complex.ofReal_one, one_mul]
  let M := D.toGL2Real τ₀ hsplit d₀.1
  have hM_det : (M.det : ℝ) = 1 := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2, hnrd, map_one]
  have hden_sq : ‖UpperHalfPlane.denom M z‖ ^ 2 = z.im / z'.im := by
    have him := UpperHalfPlane.im_smul_eq_div_normSq M z
    rw [show M • z = z' from rfl, hM_det, abs_one, one_mul] at him
    have hnsq_ne : Complex.normSq (UpperHalfPlane.denom M z) ≠ 0 :=
      (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero M z)).ne'
    rw [← Complex.normSq_eq_norm_sq, eq_div_iff z'.im_ne_zero, him]
    field_simp [hnsq_ne]
  have hden_c : starRingEnd ℂ (UpperHalfPlane.denom M z ^ (-(w.k τ₀ : ℤ))) *
        UpperHalfPlane.denom M z ^ (-(w.k τ₀ : ℤ)) =
      (z'.im : ℂ) ^ (w.k τ₀) * (z.im : ℂ) ^ (-(w.k τ₀ : ℤ)) := by
    rw [map_zpow₀, ← mul_zpow, Complex.conj_mul', ← Complex.ofReal_pow, hden_sq,
      Complex.ofReal_div, div_zpow]
    simp only [zpow_neg, zpow_natCast, div_eq_mul_inv, inv_inv, mul_comm]
  have hLHS : ⟪e (indefSlash D τ₀ hsplit w d₀.1 (fun u ↦ f₁ u g) z),
        e (indefSlash D τ₀ hsplit w d₀.1 (fun u ↦ f₂ u g) z)⟫_ℂ =
      ((z'.im : ℂ) ^ (w.k τ₀) * (z.im : ℂ) ^ (-(w.k τ₀ : ℤ))) * ⟪e (f₁ z' g), e (f₂ z' g)⟫_ℂ := by
    have h1 : ∀ f : IndefGPrimeFn D τ₀ d w,
        e (indefSlash D τ₀ hsplit w d₀.1 (fun u ↦ f u g) z) =
          (UpperHalfPlane.denom M z ^ (-(w.k τ₀ : ℤ))) • e (f z' g) := fun f ↦ by
      simp only [indefSlash, hnrd, map_one, Complex.ofReal_one, one_zpow, one_mul, map_smul]; rfl
    rw [h1 f₁, h1 f₂, inner_smul_left, inner_smul_right, ← mul_assoc, hden_c]
  have heq := (congrArg₂ (fun a b ↦ ⟪e a, e b⟫_ℂ) (hauto f₁ hf₁) (hauto f₂ hf₂)).trans hRHS
  rw [hLHS] at heq
  have hz_pow : (z.im : ℂ) ^ (-(w.k τ₀ : ℤ)) * (z.im : ℂ) ^ (w.k τ₀) = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr z.im_ne_zero))]
  have hcancel (A B C D : ℂ) (hCD : C * D = 1) : A * B = (B * C * A) * D := by
    calc A * B = A * B * (C * D) := by rw [hCD, mul_one]
      _ = (B * C * A) * D := by ring
  calc ⟪e (f₁ z' g), e (f₂ z' g)⟫_ℂ * (z'.im : ℂ) ^ (w.k τ₀)
      = ((z'.im : ℂ) ^ (w.k τ₀) * (z.im : ℂ) ^ (-(w.k τ₀ : ℤ)) *
          ⟪e (f₁ z' g), e (f₂ z' g)⟫_ℂ) * (z.im : ℂ) ^ (w.k τ₀) :=
        hcancel _ _ _ _ hz_pow
    _ = ⟪e (f₁ z g), e (f₂ z g)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) := by rw [heq]

/-- `gPrimeSubgroupH c`-invariance of the Petersson integrand
`⟪e (f₁ z c.out), e (f₂ z c.out)⟫_ℂ * z.im ^ w.k τ₀`. -/
theorem gPrimeWeightInner_invariant {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {f₁ f₂ : IndefGPrimeFn D τ₀ d w} (hf₁ : f₁ ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (hf₂ : f₂ ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (c : G'CurveComponents D d K)
    (h : gPrimeSubgroupH τ₀ 𝒪 hNeat c) (z : UpperHalfPlane) :
    let e := indefWeightUnitaryEquiv D τ₀ hindef w
    let z' := barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) h.1 z
    ⟪e (f₁ z' c.out), e (f₂ z' c.out)⟫_ℂ * (z'.im : ℂ) ^ (w.k τ₀) =
      ⟪e (f₁ z c.out), e (f₂ z c.out)⟫_ℂ * (z.im : ℂ) ^ (w.k τ₀) := by
  obtain ⟨η, hη⟩ := h.2
  obtain ⟨d₀, _, hnrd, hη_d₀, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η
  have hz' : barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) h.1 z =
      D.toGL2Real τ₀ hsplit d₀.1 • z := by
    rw [← hη, hη_bar, barSmul_mk]
  dsimp only
  rw [hz']
  exact gPrimeWeightInner_at_elem τ₀ hindef hsplit hf₁ hf₂ c.out η d₀ hnrd hη_d₀ z

lemma gPrimeWeightNorm_invariant {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {f : IndefGPrimeFn D τ₀ d w} (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (c : G'CurveComponents D d K) (h : gPrimeSubgroupH τ₀ 𝒪 hNeat c) (z : UpperHalfPlane) :
    (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) h.1 z).im ^
          ((w.k τ₀ : ℝ) / 2) *
        ‖indefWeightUnitaryEquiv D τ₀ hindef w
          (f (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) h.1 z) c.out)‖ =
      z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖indefWeightUnitaryEquiv D τ₀ hindef w (f z c.out)‖ := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let z' := barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) h.1 z
  have hre := congrArg Complex.re (gPrimeWeightInner_invariant τ₀ hindef hsplit 𝒪 hNeat hf hf c h z)
  have hsq_re (u : UpperHalfPlane) :
      (⟪e (f u c.out), e (f u c.out)⟫_ℂ * (u.im : ℂ) ^ (w.k τ₀)).re =
        (u.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f u c.out)‖) ^ 2 := by
    rw [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, show (⟪e (f u c.out), e (f u c.out)⟫_ℂ).re = ‖e (f u c.out)‖ ^ 2 by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (e (f u c.out)), mul_pow,
      ← Real.rpow_natCast (u.im ^ ((w.k τ₀ : ℝ) / 2)) 2, ← Real.rpow_mul u.im_pos.le,
      show ((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = (w.k τ₀ : ℝ) by push_cast; ring, Real.rpow_natCast, mul_comm]
  rw [hsq_re z', hsq_re z] at hre
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hre

lemma indefGPrimeForms_continuous {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {K : Subgroup (carayolSimilAdelic D d)} {f : IndefGPrimeFn D τ₀ d w}
    (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K) (g : carayolSimilAdelic D d) :
    Continuous fun z : UpperHalfPlane ↦ f z g := by
  refine continuous_pi fun i ↦ ?_
  have hc : ContinuousOn (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z) g i) {z : ℂ | 0 < z.im} :=
    (hf.2.2 g i).continuousOn
  simpa [Function.comp_def] using hc.comp_continuous UpperHalfPlane.continuous_coe fun z ↦ z.im_pos

/-- Compact cover of `ℍ` under `gPrimeSubgroupH c` built from `Kc` and finite index `[GammaBar : H]`. -/
lemma exists_isCompact_uhp_gPrimeSubgroupH {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    ∃ K_H : Set UpperHalfPlane, IsCompact K_H ∧
      ∀ z : UpperHalfPlane, ∃ h : gPrimeSubgroupH τ₀ 𝒪 hNeat c,
        barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) h.1 z ∈ K_H := by
  classical
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let H := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  have hfin := finite_quot_gPrimeSubgroupH τ₀ 𝒪 hKo hNeat c
  let _ : Fintype (GammaBar D τ₀ K_D q_c ⧸ H) := Fintype.ofFinite _
  obtain ⟨Kc, hKc, hcov⟩ := exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c
  let K_H : Set UpperHalfPlane :=
    ⋃ r : GammaBar D τ₀ K_D q_c ⧸ H, barSmul D τ₀ hsplit K_D q_c r.out⁻¹ '' Kc
  refine ⟨K_H, isCompact_iUnion fun r ↦ hKc.image (barSmulHomeo D τ₀ hsplit K_D q_c r.out⁻¹).continuous,
    fun z ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hcov z
  let r : GammaBar D τ₀ K_D q_c ⧸ H := QuotientGroup.mk γ
  have hr_mem : r.out⁻¹ * γ ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
  refine ⟨⟨r.out⁻¹ * γ, hr_mem⟩, Set.mem_iUnion.mpr ⟨r, barSmul D τ₀ hsplit K_D q_c γ z, hγ, ?_⟩⟩
  exact (barSmul_mul D τ₀ hsplit K_D q_c r.out⁻¹ γ z).symm

/-- Uniform upper-half-plane bound for any `f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K`. -/
theorem indefGPrimeForms_bounded_on_uhp {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {f : IndefGPrimeFn D τ₀ d w} (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (c : G'CurveComponents D d K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UpperHalfPlane,
      z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖indefWeightUnitaryEquiv D τ₀ hindef w (f z c.out)‖ ≤ C := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let φ : UpperHalfPlane → ℝ := fun z ↦ z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f z c.out)‖
  have hφ_cont : Continuous φ :=
    (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero).mul
      ((e.continuous.comp (indefGPrimeForms_continuous hf c.out)).norm)
  obtain ⟨K_H, hKH, hcov⟩ := exists_isCompact_uhp_gPrimeSubgroupH τ₀ hF hindef hsplit 𝒪 hKo hNeat c
  obtain ⟨h₀, hh₀⟩ := hcov UpperHalfPlane.I
  obtain ⟨z₀, _, hz₀⟩ := hKH.exists_isMaxOn ⟨_, hh₀⟩ hφ_cont.continuousOn
  refine ⟨φ z₀, by dsimp [φ]; positivity, fun z ↦ ?_⟩
  obtain ⟨h, hh⟩ := hcov z
  rw [← gPrimeWeightNorm_invariant τ₀ hindef hsplit 𝒪 hNeat hf c h z]
  exact hz₀ hh

/-- Componentwise 1D Bergman reproducing formula on `IndefGPrimeForms`. -/
theorem indefGPrimeForms_bergman_reproducing {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} (hk₀ : 3 ≤ w.k τ₀)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    {K : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {f : IndefGPrimeFn D τ₀ d w} (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K)
    (c : G'CurveComponents D d K) (z₀ : UpperHalfPlane)
    (i : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    f z₀ c.out i = ∫ z : UpperHalfPlane,
      carayolBergman1D (w.k τ₀) z₀ z * f z c.out i * (z.im : ℂ) ^ (w.k τ₀) := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let esym : EuclideanSpace ℂ _ →L[ℂ] IndefWeightSpace F τ₀ w := e.symm.toContinuousLinearMap
  obtain ⟨C, _, hC⟩ := indefGPrimeForms_bounded_on_uhp hF hindef hsplit 𝒪 hKo hNeat hf c
  have hbd : ∀ z : UpperHalfPlane, z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f z c.out i‖ ≤ ‖esym‖ * C := fun z ↦
    calc z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖f z c.out i‖
        ≤ z.im ^ ((w.k τ₀ : ℝ) / 2) * (‖esym‖ * ‖e (f z c.out)‖) :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f z c.out) i).trans
            (by simpa [esym, e.symm_apply_apply] using esym.le_opNorm (e (f z c.out))))
            (Real.rpow_nonneg z.im_pos.le _)
      _ = ‖esym‖ * (z.im ^ ((w.k τ₀ : ℝ) / 2) * ‖e (f z c.out)‖) := by ring
      _ ≤ ‖esym‖ * C := mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
  exact (bergman_reproducing hk₀ z₀ (hf.2.2 c.out i) hbd).symm

end Lib.HilbertGalois.Carayol
