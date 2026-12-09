module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Analyticity, Integral-Domain Cancellation, and `atImInfty` Limit of `IsConvergentQSeries`

1. `analyticOnNhd_of_isConvergentQSeries`: every `IsConvergentQSeries f Ffn` defines a holomorphic
   (`AnalyticOnNhd ℂ`) function on `halfSpaceSet F` via the Weierstrass M-test.
2. `formalQSeries_eq_zero_of_isConvergentQSeries_nhd`: vanishing on a neighborhood of any point of
   `ℍ^F` forces `f = 0`.
3. `isConvergentQSeries_of_mul_eq_cancel`: integral-domain cancellation (`D ≠ 0`, `D * f = N`,
   `Dfn * Ffn = Nfn` on a nonempty open, `IsConvergentQSeries g Ffn` → `f = g` and
   `IsConvergentQSeries f Ffn`).
4. `tendsto_atImInfty_of_isConvergentQSeries`: dominated convergence along `atImInfty` yields
   `Tendsto Ffn atImInfty (𝓝 (FormalQSeries.constCoeffHom f))`.
5. `isConvergentQSeries_formalQSeriesOfLe`: `formalQSeriesOfLe` preserves `IsConvergentQSeries`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section ConvergentQSeriesAnalytic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] in
private lemma realEmb_nonneg_of_posSupport {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (ν : PosSupport M) (w : InfinitePlace F) : 0 ≤ realEmb w ν.1 := by
  rcases ν.2.2 with h0 | htp
  · rw [h0, map_zero]
  · exact (NumberField.isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w)).le

private lemma norm_eF_eq {a : F} (τ : HilbertHalfSpace F) :
    ‖eF a τ‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w a * (τ w).im) := by
  unfold eF
  rw [Complex.norm_exp]
  congr 1
  rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [Complex.mul_re, Complex.mul_im]

private lemma norm_eF_le_of_im_le {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M)
    {τ₁ τ₂ : HilbertHalfSpace F} (h : ∀ w, (τ₁ w).im ≤ (τ₂ w).im) :
    ‖eF ν.1 τ₂‖ ≤ ‖eF ν.1 τ₁‖ := by
  rw [norm_eF_eq, norm_eF_eq]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ w : InfinitePlace F, realEmb w ν.1 * (τ₁ w).im ≤
      ∑ w : InfinitePlace F, realEmb w ν.1 * (τ₂ w).im :=
    Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (realEmb_nonneg_of_posSupport ν w)
  nlinarith [Real.pi_pos]

/-- Every absolutely convergent formal `q`-series `IsConvergentQSeries f Ffn` is complex
differentiable (`DifferentiableOn ℂ`) on `halfSpaceSet F`. -/
theorem differentiableOn_of_isConvergentQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) :
    DifferentiableOn ℂ (fun z : InfinitePlace F → ℂ ↦ Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (halfSpaceSet F) := by
  let F_ext (z : InfinitePlace F → ℂ) : ℂ := Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w))
  intro z₀ hz₀
  let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im) / 2
  have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hz₀ w)
  let U : Set (InfinitePlace F → ℂ) := {z | ∀ w : InfinitePlace F, δ < (z w).im}
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ w : InfinitePlace F, {z : InfinitePlace F → ℂ | δ < (z w).im} := by
      ext z; simp [U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply w))
  have hz₀U : z₀ ∈ U := fun w ↦ by
    have hle : Finset.univ.inf' Finset.univ_nonempty (fun w' : InfinitePlace F ↦ (z₀ w').im) ≤ (z₀ w).im :=
      Finset.inf'_le _ (Finset.mem_univ w)
    dsimp only [δ] at hδ_pos ⊢; linarith
  let Λ (ν : PosSupport M) : (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
    (2 * (Real.pi : ℂ) * Complex.I) • ∑ w : InfinitePlace F, (realEmb w ν.1 : ℂ) • ContinuousLinearMap.proj w
  let g (ν : PosSupport M) (z : InfinitePlace F → ℂ) : ℂ := f.coeff ν * Complex.exp (Λ ν z)
  have hg_eq (ν : PosSupport M) {z : InfinitePlace F → ℂ} (hz : z ∈ U) :
      g ν z = f.coeff ν * eF ν.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
    dsimp only [g, eF]; congr 1; congr 1
    have hΛz : Λ ν z = 2 * (Real.pi : ℂ) * Complex.I * ∑ w, (realEmb w ν.1 : ℂ) * z w := by
      simp [Λ, smul_eq_mul]
    rw [hΛz]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hδ_pos.trans (hz w))]
  let τhalf : HilbertHalfSpace F := fun _ ↦ ⟨((δ / 2 : ℝ) : ℂ) * Complex.I, by simpa using half_pos hδ_pos⟩
  let u (ν : PosSupport M) : ℝ := ‖f.coeff ν * eF ν.1 τhalf‖
  let u' (ν : PosSupport M) : ℝ := (2 / δ) * u ν
  have hu : Summable u := (hf τhalf).1
  have hu' : Summable u' := hu.mul_left (2 / δ)
  have hΛ_norm (ν : PosSupport M) : ‖Λ ν‖ ≤ 2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 := by
    have hT_nn : 0 ≤ ∑ w : InfinitePlace F, realEmb w ν.1 :=
      Finset.sum_nonneg fun w _ ↦ realEmb_nonneg_of_posSupport ν w
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hT_nn) fun v ↦ ?_
    simp only [Λ, _root_.smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
    have hsum_v : ‖∑ w : InfinitePlace F, (realEmb w ν.1 : ℂ) * v w‖ ≤
        (∑ w : InfinitePlace F, realEmb w ν.1) * ‖v‖ := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hw_nn := realEmb_nonneg_of_posSupport ν w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v w) hw_nn
    linarith [mul_le_mul_of_nonneg_left hsum_v (by positivity : 0 ≤ 2 * Real.pi)]
  have hgb_le (ν : PosSupport M) {z : InfinitePlace F → ℂ} (hz : z ∈ U) :
      ‖g ν z‖ ≤ ‖f.coeff ν‖ * Real.exp (-2 * Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1) := by
    rw [hg_eq ν hz, norm_mul, norm_eF_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hsum : δ * ∑ w : InfinitePlace F, realEmb w ν.1 ≤
        ∑ w : InfinitePlace F, realEmb w ν.1 * (UpperHalfPlane.ofComplex (z w)).im := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
      have him : (UpperHalfPlane.ofComplex (z w)).im = (z w).im := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hδ_pos.trans (hz w))]; rfl
      rw [him, mul_comm]; exact mul_le_mul_of_nonneg_left (hz w).le (realEmb_nonneg_of_posSupport ν w)
    nlinarith [Real.pi_pos]
  have hg'_le (ν : PosSupport M) (z : InfinitePlace F → ℂ) (hz : z ∈ U) :
      ‖g ν z • Λ ν‖ ≤ u' ν := by
    have hT_nn : 0 ≤ ∑ w : InfinitePlace F, realEmb w ν.1 :=
      Finset.sum_nonneg fun w _ ↦ realEmb_nonneg_of_posSupport ν w
    have hu_eq : u ν = ‖f.coeff ν‖ * Real.exp (-(Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1) := by
      dsimp only [u]; rw [norm_mul, norm_eF_eq]; congr 2
      have hsum : ∑ w : InfinitePlace F, realEmb w ν.1 * (τhalf w).im =
          (δ / 2) * ∑ w : InfinitePlace F, realEmb w ν.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        have : (τhalf w).im = δ / 2 := by simp [τhalf]
        rw [this, mul_comm]
      rw [hsum]; ring
    have hx_le : (Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1) *
        Real.exp (-(Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1)) ≤ 1 := by
      set x := Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1
      have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      rw [Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos x).le)).trans_eq
        (mul_inv_cancel₀ (Real.exp_ne_zero x))
    have hmul_le : Real.exp (-2 * Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1) *
        (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1) ≤
        (2 / δ) * Real.exp (-(Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1) := by
      have hexp_split : Real.exp (-2 * Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1) =
          Real.exp (-(Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1) *
          Real.exp (-(Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hfac : 2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 =
          (2 / δ) * (Real.pi * δ * ∑ w : InfinitePlace F, realEmb w ν.1) := by
        field_simp [hδ_pos.ne']
      rw [hexp_split, hfac]
      calc Real.exp (-(Real.pi * δ) * ∑ w, realEmb w ν.1) *
              Real.exp (-(Real.pi * δ * ∑ w, realEmb w ν.1)) *
              ((2 / δ) * (Real.pi * δ * ∑ w, realEmb w ν.1))
          = (2 / δ) * Real.exp (-(Real.pi * δ) * ∑ w, realEmb w ν.1) *
              ((Real.pi * δ * ∑ w, realEmb w ν.1) *
                Real.exp (-(Real.pi * δ * ∑ w, realEmb w ν.1))) := by ring
        _ ≤ (2 / δ) * Real.exp (-(Real.pi * δ) * ∑ w, realEmb w ν.1) * 1 :=
            mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ = (2 / δ) * Real.exp (-(Real.pi * δ) * ∑ w, realEmb w ν.1) := mul_one _
    calc ‖g ν z • Λ ν‖ ≤ ‖g ν z‖ * ‖Λ ν‖ := norm_smul_le _ _
      _ ≤ (‖f.coeff ν‖ * Real.exp (-2 * Real.pi * δ * ∑ w, realEmb w ν.1)) *
            (2 * Real.pi * ∑ w, realEmb w ν.1) :=
          mul_le_mul (hgb_le ν hz) (hΛ_norm ν) (norm_nonneg _) (by positivity)
      _ = ‖f.coeff ν‖ * (Real.exp (-2 * Real.pi * δ * ∑ w, realEmb w ν.1) *
            (2 * Real.pi * ∑ w, realEmb w ν.1)) := by ring
      _ ≤ ‖f.coeff ν‖ * ((2 / δ) * Real.exp (-(Real.pi * δ) * ∑ w, realEmb w ν.1)) :=
          mul_le_mul_of_nonneg_left hmul_le (norm_nonneg _)
      _ = u' ν := by dsimp only [u']; rw [hu_eq]; ring
  have hderiv (ν : PosSupport M) (z : InfinitePlace F → ℂ) : HasFDerivAt (g ν) (g ν z • Λ ν) z := by
    simpa [g, smul_smul] using
      ((Complex.hasDerivAt_exp (Λ ν z)).comp_hasFDerivAt z (Λ ν).hasFDerivAt).const_mul (f.coeff ν)
  have hsum_g (z : InfinitePlace F → ℂ) (hz : z ∈ U) :
      Tendsto (fun s : Finset (PosSupport M) ↦ ∑ ν ∈ s, g ν z) atTop (𝓝 (F_ext z)) := by
    have hhs := (hf (fun w ↦ UpperHalfPlane.ofComplex (z w))).2
    have heq : (fun s : Finset (PosSupport M) ↦ ∑ ν ∈ s, g ν z) =
        fun s ↦ ∑ ν ∈ s, f.coeff ν * eF ν.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) :=
      funext fun s ↦ Finset.sum_congr rfl fun ν _ ↦ hg_eq ν hz
    rw [heq]; exact hhs
  exact (hasFDerivAt_of_tendstoUniformlyOn hU_open (tendstoUniformlyOn_tsum hu' hg'_le)
    (fun s z _ ↦ HasFDerivAt.fun_sum fun ν _ ↦ hderiv ν z) hsum_g hz₀U).differentiableAt.differentiableWithinAt

/-- Uniqueness for `IsConvergentQSeries` from vanishing on a neighborhood of any point of `ℍ^F`
(via 1D complex-line analytic continuation on `halfSpaceSet F`). -/
theorem formalQSeries_eq_zero_of_isConvergentQSeries_nhd {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {K : Type*} [CommRing K] {φ : K →+* ℂ} (hφ : Function.Injective φ)
    {S : FormalQSeries F M K} {fS : HilbertHalfSpace F → ℂ}
    (hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries φ S) fS)
    {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)), fS (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0) :
    S = 0 := by
  have hdiff := differentiableOn_of_isConvergentQSeries hconv
  have hfn0 : fS = 0 := funext fun τ₁ ↦ by
    let p₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
    let p₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
    let γ : ℂ → InfinitePlace F → ℂ := fun t w ↦ (1 - t) * p₀ w + t * p₁ w
    have hγ_diff : Differentiable ℂ γ :=
      differentiable_pi.mpr fun w ↦
        ((differentiable_const (1 : ℂ)).sub differentiable_id).mul_const (p₀ w) |>.add
          (differentiable_id.mul_const (p₁ w))
    let U : Set ℂ := γ ⁻¹' halfSpaceSet F
    have hU_open : IsOpen U := isOpen_halfSpaceSet.preimage hγ_diff.continuous
    let seg : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1
    have hseg_sub : seg ⊆ U := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ w
      have him : (γ (t : ℂ) w).im = (1 - t) * (τ₀ w).im + t * (τ₁ w).im := by
        simp [γ, p₀, p₁, Complex.add_im, Complex.mul_im]
      rw [him]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simpa using (τ₀ w).im_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (τ₀ w).im_pos.le)
          (mul_pos ht_pos (τ₁ w).im_pos)
    let W : Set ℂ := connectedComponentIn U 0
    have hW_open : IsOpen W := hU_open.connectedComponentIn
    have hseg_W : seg ⊆ W :=
      (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
    have h0W : (0 : ℂ) ∈ W := hseg_W ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have h1W : (1 : ℂ) ∈ W := hseg_W ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    let g : ℂ → ℂ := fun t ↦ fS (fun w ↦ UpperHalfPlane.ofComplex (γ t w))
    have hg_an : AnalyticOnNhd ℂ g W :=
      (hdiff.comp hγ_diff.differentiableOn fun _ ht ↦ connectedComponentIn_subset U 0 ht).analyticOnNhd hW_open
    have hγ0 : γ 0 = p₀ := funext fun w ↦ by simp [γ]
    have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := (hγ_diff.continuous.continuousAt.tendsto.mono_right
      (by rw [hγ0])).eventually hev
    have h1 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_connectedComponentIn h0W hg_ev h1W
    have hγ1 : (fun w ↦ UpperHalfPlane.ofComplex (γ 1 w)) = τ₁ := funext fun w ↦ by
      simp [γ, p₁, UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ w).im_pos]
    simpa only [g, hγ1, Pi.zero_apply] using h1
  rw [hfn0] at hconv
  exact FormalQSeries.ext (funext fun ν ↦ hφ ((congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff ν)
    (formalQSeries_eq_zero_of_isConvergentQSeries_zero hconv)).trans (map_zero φ).symm))

/-- Integral-domain cancellation for convergent `q`-series: if `D ≠ 0`, `D * f = N`, `Dfn * Ffn = Nfn`
on a neighborhood of some `τ₀ ∈ ℍ^F`, and `Ffn` has a convergent Fourier series `g`, then `f = g`
and `IsConvergentQSeries f Ffn`. -/
theorem isConvergentQSeries_of_mul_eq_cancel {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {D N f g : FormalQSeries F M ℂ} {Dfn Nfn Ffn : HilbertHalfSpace F → ℂ}
    (hD_ne : D ≠ 0) (hD : IsConvergentQSeries D Dfn) (hN : IsConvergentQSeries N Nfn)
    (hg : IsConvergentQSeries g Ffn) (hmul : D * f = N) {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      Dfn (fun w ↦ UpperHalfPlane.ofComplex (z w)) * Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        Nfn (fun w ↦ UpperHalfPlane.ofComplex (z w))) :
    f = g ∧ IsConvergentQSeries f Ffn := by
  have hdiff_conv : IsConvergentQSeries (D * g - N) (fun τ ↦ Dfn τ * Ffn τ - Nfn τ) :=
    (hasSum_formalQSeries_mul hD hg).sub hN
  have hdiff_zero : D * g - N = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective
      (by simpa [TateCuspData.mapFormalQSeries] using hdiff_conv) (by
        filter_upwards [hev] with z hz; exact sub_eq_zero.mpr hz)
  have _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  have hfg : f = g := mul_left_cancel₀ hD_ne (hmul.trans (sub_eq_zero.mp hdiff_zero).symm)
  exact ⟨hfg, hfg ▸ hg⟩

/-- Dominated convergence along `atImInfty`: every `IsConvergentQSeries f Ffn` tends to its
constant term `FormalQSeries.constCoeffHom f` as `Im(τ) → +∞`. -/
theorem tendsto_atImInfty_of_isConvergentQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) :
    Tendsto Ffn atImInfty (𝓝 (FormalQSeries.constCoeffHom f)) := by
  let τ₁ : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  have hF_eq : Ffn = fun τ ↦ ∑' ν : PosSupport M, f.coeff ν * eF ν.1 τ :=
    funext fun τ ↦ ((hf τ).2.tsum_eq).symm
  have hconst_eq : FormalQSeries.constCoeffHom f =
      ∑' ν : PosSupport M, if ν = PosSupport.zero M then f.coeff ν else 0 := by
    rw [tsum_ite_eq]; rfl
  rw [hF_eq, hconst_eq]
  refine tendsto_tsum_of_dominated_convergence (hf τ₁).1 (fun ν ↦ ?_) ?_
  · by_cases hν : ν = PosSupport.zero M
    · subst hν; simp only [↓reduceIte]
      have he0 : ∀ τ : HilbertHalfSpace F, f.coeff (PosSupport.zero M) * eF (PosSupport.zero M).1 τ =
          f.coeff (PosSupport.zero M) := fun τ ↦ by
        change f.coeff _ * eF (0 : F) τ = _; simp [eF]
      simp_rw [he0]; exact tendsto_const_nhds
    · simp only [hν, ↓reduceIte]
      have htp : NumberField.IsTotallyPositive ν.1 := ν.2.2.resolve_left (fun h0 ↦ hν (Subtype.ext h0))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun τ : HilbertHalfSpace F ↦ ‖f.coeff ν * eF ν.1 τ‖) =
          fun τ ↦ ‖f.coeff ν‖ * Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 * (τ w).im) :=
        funext fun τ ↦ by rw [norm_mul, norm_eF_eq]
      rw [hnorm, show (0 : ℝ) = ‖f.coeff ν‖ * 0 from (mul_zero _).symm]
      refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
      have hsum_top : Tendsto (fun τ : HilbertHalfSpace F ↦ ∑ w : InfinitePlace F, realEmb w ν.1 * (τ w).im)
          atImInfty atTop := by
        obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
        have hw₀_pos : 0 < realEmb w₀ ν.1 := NumberField.isTotallyPositive_iff.mp htp w₀ (IsTotallyReal.isReal w₀)
        have him_top : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w₀).im) atImInfty atTop :=
          (Filter.tendsto_pi.mp (tendsto_id : Tendsto id (Filter.pi fun _ : InfinitePlace F ↦ (atTop : Filter ℝ)) _) w₀).comp
            tendsto_comap
        refine Filter.tendsto_atTop_mono (fun τ ↦ ?_) (him_top.const_mul_atTop hw₀_pos)
        exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (realEmb_nonneg_of_posSupport ν w) (τ w).im_pos.le)
          (Finset.mem_univ w₀)
      have hneg : (-2 * Real.pi : ℝ) < 0 := by linarith [Real.pi_pos]
      exact hsum_top.const_mul_atTop_of_neg hneg
  · have hmem : {τ : HilbertHalfSpace F | ∀ w : InfinitePlace F, (1 : ℝ) ≤ (τ w).im} ∈ atImInfty :=
      Filter.preimage_mem_comap (t := {x : InfinitePlace F → ℝ | ∀ w : InfinitePlace F, (1 : ℝ) ≤ x w})
        (Filter.mem_pi'.mpr ⟨Finset.univ, fun _ ↦ Set.Ici 1,
          fun _ ↦ Filter.Ici_mem_atTop 1, fun _ hx w ↦ hx w (Finset.mem_univ w)⟩)
    filter_upwards [hmem] with τ hτ ν
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_eF_le_of_im_le ν fun w ↦ by simpa [τ₁] using hτ w) (norm_nonneg _)

/-- `formalQSeriesOfLe` preserves `IsConvergentQSeries` identically. -/
theorem isConvergentQSeries_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {f : FormalQSeries F M₁ ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (formalQSeriesOfLe hM ℂ f) Ffn := fun τ ↦ by
  let ι : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hM ν.2.1, ν.2.2⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦ Subtype.ext (congrArg (fun x : PosSupport M₂ ↦ x.1) hab)
  have hzero : ∀ ν : PosSupport M₂, ν ∉ Set.range ι →
      (formalQSeriesOfLe hM ℂ f).coeff ν * eF ν.1 τ = 0 := fun ν hν ↦ by
    have hnot : ν.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := fun hm ↦ hν ⟨⟨ν.1, hm, ν.2.2⟩, Subtype.ext rfl⟩
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * eF ν.1 τ = 0
    rw [dite_eq_right hnot, zero_mul]
  have hval : ∀ ν : PosSupport M₁,
      (formalQSeriesOfLe hM ℂ f).coeff (ι ν) * eF (ι ν).1 τ = f.coeff ν * eF ν.1 τ := fun ν ↦ by
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * eF ν.1 τ = _
    rw [dite_eq_left ν.2.1]
  refine ⟨?_, ?_⟩
  · refine (Function.Injective.summable_iff hι_inj fun ν hν ↦ by rw [hzero ν hν, norm_zero]).mp ?_
    simpa only [Function.comp_def, hval] using (hf τ).1
  · refine (Function.Injective.hasSum_iff hι_inj hzero).mp ?_
    simpa only [Function.comp_def, hval] using (hf τ).2

end ConvergentQSeriesAnalytic

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
