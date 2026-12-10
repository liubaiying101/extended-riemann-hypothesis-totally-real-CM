module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeFourier
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cusp-Tube Identity Principle and Cleared-Denominator Recovery

1. `exists_tube_of_eventually_atImInfty`, `isOpen_cuspTubeSet`, `convex_cuspTubeSet`,
   `eqOn_zero_of_differentiableOn_tube`, `exists_pt_in_tube_of_differentiableOn_ne_zero`,
   `eqOn_tube_of_ne_zero_differentiableOn`.
2. `tendsto_atImInfty_of_qSeriesEvalP3_on_tube`, `isPeriodic_of_isConvergentQSeries`, and
   `exists_qSeries_of_cleared_denom_on_tube`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField Topology Asymptotics

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section TubeHelpers

variable {F : Type} [Field F] [NumberField F]

lemma exists_tube_of_eventually_atImInfty {P : HilbertHalfSpace F → Prop}
    (h : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, P τ) :
    ∃ Y₀ : ℝ, 0 ≤ Y₀ ∧ ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → P τ := by
  rw [atImInfty, Filter.eventually_comap] at h
  obtain ⟨I, -, s, hs, hsub⟩ := Filter.mem_pi.mp h
  have hB (w : InfinitePlace F) : ∃ B : ℝ, 0 ≤ B ∧ Set.Ioi B ⊆ s w := by
    obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp (hs w)
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ hB x (le_of_lt ((le_max_left _ _).trans_lt hx))⟩
  choose B hB0 hBs using hB
  let Y₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty B
  refine ⟨Y₀, (hB0 Finset.univ_nonempty.choose).trans
    (Finset.le_sup' B (Finset.mem_univ _)), fun τ hτ ↦ ?_⟩
  refine hsub (fun w _ ↦ hBs w ?_) τ rfl
  exact (Finset.le_sup' B (Finset.mem_univ w)).trans_lt (hτ w)

lemma isOpen_cuspTubeSet (F : Type) [Field F] [NumberField F] (Y₀ : ℝ) :
    IsOpen (cuspTubeSet F Y₀) := by
  have heq : cuspTubeSet F Y₀ = ⋂ w : InfinitePlace F, {z : InfinitePlace F → ℂ | Y₀ < (z w).im} := by
    ext z; simp [cuspTubeSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun w ↦
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply w))

lemma convex_cuspTubeSet (F : Type) [Field F] [NumberField F] (Y₀ : ℝ) :
    Convex ℝ (cuspTubeSet F Y₀) := by
  intro x hx y hy a b ha hb hab w
  change Y₀ < ((a • x + b • y) w).im
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hxw : Y₀ < (x w).im := hx w
  have hyw : Y₀ < (y w).im := hy w
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hyw
  · calc Y₀ = a * Y₀ + b * Y₀ := by rw [← add_mul, hab, one_mul]
      _ < a * (x w).im + b * (y w).im :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxw ha')
          (mul_le_mul_of_nonneg_left hyw.le hb)

lemma cuspTubeSet_subset_halfSpaceSet {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) :
    cuspTubeSet F Y₀ ⊆ halfSpaceSet F :=
  fun _ hz w ↦ hY₀.trans_lt (hz w)

lemma halfSpaceSet_eq_cuspTubeSet_zero (F : Type) [Field F] [NumberField F] :
    halfSpaceSet F = cuspTubeSet F 0 := rfl

/-- Identity principle for complex-differentiable functions on a cusp tube `cuspTubeSet F Y₀`
(including `halfSpaceSet F = cuspTubeSet F 0`), via 1D complex-line continuation. -/
lemma eqOn_zero_of_differentiableOn_tube {Y₀ : ℝ} {G : (InfinitePlace F → ℂ) → ℂ}
    (hG : DifferentiableOn ℂ G (cuspTubeSet F Y₀))
    {p₀ : InfinitePlace F → ℂ} (hp₀ : p₀ ∈ cuspTubeSet F Y₀)
    (hev : G =ᶠ[𝓝 p₀] 0) :
    ∀ p₁ ∈ cuspTubeSet F Y₀, G p₁ = 0 := by
  intro p₁ hp₁
  let γ : ℂ → InfinitePlace F → ℂ := fun t w ↦ (1 - t) * p₀ w + t * p₁ w
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun w ↦
      ((differentiable_const (1 : ℂ)).sub differentiable_id).mul_const (p₀ w) |>.add
        (differentiable_id.mul_const (p₁ w))
  let U : Set ℂ := γ ⁻¹' cuspTubeSet F Y₀
  have hU_open : IsOpen U := (isOpen_cuspTubeSet F Y₀).preimage hγ_diff.continuous
  let seg : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1
  have hseg_sub : seg ⊆ U := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hγt : γ (t : ℂ) = (1 - t) • p₀ + t • p₁ := by
      funext w; simp [γ, Complex.real_smul]
    change γ (t : ℂ) ∈ cuspTubeSet F Y₀
    rw [hγt]
    exact convex_cuspTubeSet F Y₀ hp₀ hp₁ (by linarith) ht0 (by ring)
  have h0_seg : (0 : ℂ) ∈ seg := ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩
  have h1_seg : (1 : ℂ) ∈ seg := ⟨1, ⟨zero_le_one, le_rfl⟩, Complex.ofReal_one⟩
  have hγ0 : γ 0 = p₀ := by funext w; simp [γ]
  have hγ1 : γ 1 = p₁ := by funext w; simp [γ]
  have hcomp_an : AnalyticOnNhd ℂ (G ∘ γ) U :=
    (hG.comp hγ_diff.differentiableOn fun _ h ↦ h).analyticOnNhd hU_open
  have hev0 : G ∘ γ =ᶠ[𝓝 (0 : ℂ)] 0 :=
    (hγ_diff.continuous.continuousAt.tendsto.mono_right (by rw [hγ0])).eventually hev
  have h1 := (hcomp_an.mono hseg_sub).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn) h0_seg hev0 h1_seg
  simpa only [Function.comp_apply, hγ1, Pi.zero_apply] using h1

lemma exists_pt_in_tube_of_differentiableOn_ne_zero {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {H : (InfinitePlace F → ℂ) → ℂ} (hH : DifferentiableOn ℂ H (halfSpaceSet F))
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) (hHz₀ : H z₀ ≠ 0) :
    ∃ τ₁ : HilbertHalfSpace F, (∀ w, Y₀ < (τ₁ w).im) ∧ H (fun w ↦ (τ₁ w : ℂ)) ≠ 0 := by
  by_contra! hall
  let zc : InfinitePlace F → ℂ := fun _ ↦ ((Y₀ + 1 : ℝ) : ℂ) * Complex.I
  have hzc_tube : zc ∈ cuspTubeSet F Y₀ := fun _ ↦ by simp [zc]
  have hev : H =ᶠ[𝓝 zc] 0 := by
    filter_upwards [(isOpen_cuspTubeSet F Y₀).mem_nhds hzc_tube] with z hz
    let τz : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hcoe : (fun w ↦ (τz w : ℂ)) = z :=
      funext fun w ↦ congrArg UpperHalfPlane.coe
        (UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w)))
    have hτz : ∀ w, Y₀ < (τz w).im := fun w ↦ by
      change Y₀ < (τz w : ℂ).im; rw [congrFun hcoe w]; exact hz w
    have h0 := hall τz hτz
    rwa [hcoe] at h0
  exact hHz₀ (eqOn_zero_of_differentiableOn_tube (Y₀ := 0) hH
    (cuspTubeSet_subset_halfSpaceSet hY₀ hzc_tube) hev z₀ hz₀)

lemma eqOn_tube_of_ne_zero_differentiableOn {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {H G : (InfinitePlace F → ℂ) → ℂ}
    (hH : DifferentiableOn ℂ H (halfSpaceSet F))
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) (hHz₀ : H z₀ ≠ 0)
    (hG : DifferentiableOn ℂ G (cuspTubeSet F Y₀))
    (hvan : ∀ z ∈ cuspTubeSet F Y₀, H z ≠ 0 → G z = 0) :
    ∀ z ∈ cuspTubeSet F Y₀, G z = 0 := by
  obtain ⟨τ₁, hτ₁, hH₁⟩ := exists_pt_in_tube_of_differentiableOn_ne_zero hY₀ hH hz₀ hHz₀
  let z₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
  have hz₁_tube : z₁ ∈ cuspTubeSet F Y₀ := hτ₁
  have hz₁_half : z₁ ∈ halfSpaceSet F := cuspTubeSet_subset_halfSpaceSet hY₀ hz₁_tube
  have hH_cont : ContinuousAt H z₁ :=
    (hH.differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₁_half)).continuousAt
  have hev : G =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [(isOpen_cuspTubeSet F Y₀).mem_nhds hz₁_tube, hH_cont.eventually_ne hH₁]
      with z hzt hHz
    exact hvan z hzt hHz
  exact eqOn_zero_of_differentiableOn_tube hG hz₁_tube hev

variable [NumberField.IsTotallyReal F]

lemma tendsto_atImInfty_of_qSeriesEvalP3_on_tube {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q : FormalQSeries F M ℂ} {f : HilbertHalfSpace F → ℂ}
    (hq : ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 q τ (f τ)) :
    Tendsto f (atImInfty (F := F)) (𝓝 (q.coeff (PosSupport.zero M))) := by
  have hconv : IsConvergentQSeries (shiftQSeriesHom Y₀ M q) (fun τ ↦ f (shiftIm Y₀ hY₀ τ)) :=
    fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ q τ _).mp
      (hq _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
  have ht := tendsto_atImInfty_of_isConvergentQSeries hconv
  have hconst : FormalQSeries.constCoeffHom (shiftQSeriesHom Y₀ M q) = q.coeff (PosSupport.zero M) := by
    change q.coeff (PosSupport.zero M) * shiftWeight Y₀ 0 = q.coeff (PosSupport.zero M)
    rw [show shiftWeight Y₀ (0 : F) = 1 by simp [shiftWeight], mul_one]
  rw [hconst] at ht
  rw [Filter.tendsto_def] at ht ⊢
  intro s hs
  obtain ⟨B, hB0, hBs⟩ := exists_tube_of_eventually_atImInfty (ht s hs)
  refine eventually_atImInfty_of_tube (Y₀ := B + Y₀) fun τ hτ ↦ ?_
  have hτY : ∀ w, Y₀ < (τ w).im := fun w ↦ by linarith [hτ w]
  have hzu : ∀ w, B < (unshiftIm Y₀ hτY w).im := fun w ↦ by
    change B < ((τ w : ℂ) - (Y₀ : ℂ) * Complex.I).im
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, UpperHalfPlane.coe_im]
    linarith [hτ w]
  have hmem := hBs (unshiftIm Y₀ hτY) hzu
  simpa only [Set.mem_preimage, shiftIm_unshiftIm Y₀ hY₀ hτY] using hmem

private def dualOfUnit (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ M.ne_zero)

lemma isPeriodic_of_isConvergentQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {f : HilbertHalfSpace F → ℂ} (hconv : IsConvergentQSeries q f)
    {β : F} (hβ : β ∈ FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) : f (addReal β τ) = f τ := by
  have hterm (ν : PosSupport M) : q.coeff ν * eF ν.1 (addReal β τ) = q.coeff ν * eF ν.1 τ := by
    congr 1
    have hν : ν.1 ∈ FractionalIdeal.dual ℤ ℚ (dualOfUnit M : FractionalIdeal (𝓞 F)⁰ F) := by
      change ν.1 ∈ FractionalIdeal.dual ℤ ℚ (FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F))
      rw [FractionalIdeal.dual_dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F)]
      exact ν.2.1
    exact eF_addReal_eq hν hβ τ
  exact (hconv (addReal β τ)).2.unique ((hconv τ).2.congr_fun hterm)

lemma exists_qSeries_of_cleared_denom_on_tube {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {D N : FormalQSeries F M ℂ} {fD fN Ffn : HilbertHalfSpace F → ℂ}
    (hD_ne : D ≠ 0) (hD : IsConvergentQSeries D fD) (hN : IsConvergentQSeries N fN)
    (hhol : DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦ Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (cuspTubeSet F Y₀))
    (hbdd : Ffn =O[atImInfty] fun _ ↦ (1 : ℂ))
    (heq : ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → fD τ * Ffn τ = fN τ) :
    ∃ Q : FormalQSeries F M ℂ,
      D * Q = N ∧ ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 Q τ (Ffn τ) := by
  have hD_diff := differentiableOn_of_isConvergentQSeries hD
  have hD_pt : ∃ z₀ ∈ halfSpaceSet F, fD (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) ≠ 0 := by
    by_contra! hall
    let τc : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
    have hconv' : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) D) fD := by
      rwa [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) D = D from FormalQSeries.ext rfl]
    exact hD_ne (formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective
      hconv' (τ₀ := τc) (Filter.mem_of_superset
        (isOpen_halfSpaceSet.mem_nhds (fun w ↦ (τc w).im_pos)) fun z hz ↦ hall z hz))
  obtain ⟨z₀, hz₀, hDz₀⟩ := hD_pt
  let I := dualOfUnit M
  have hper : ∀ β ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ τ : HilbertHalfSpace F,
      (∀ w, Y₀ < (τ w).im) → Ffn (addReal β τ) = Ffn τ := by
    intro β hβ τ hτ
    let sh : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
      fun z w ↦ (realEmb w β : ℂ) + z w
    have hsh_diff : Differentiable ℂ sh :=
      differentiable_pi.mpr fun w ↦ (differentiable_const _).add (differentiable_apply w)
    have hsh_mem : Set.MapsTo sh (cuspTubeSet F Y₀) (cuspTubeSet F Y₀) := fun z hz w ↦ by
      change Y₀ < ((realEmb w β : ℂ) + z w).im
      simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact hz w
    have hsh_of (z : InfinitePlace F → ℂ) (hz : z ∈ cuspTubeSet F Y₀) :
        (fun w ↦ UpperHalfPlane.ofComplex (sh z w)) =
          addReal β (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
      funext w; apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hsh_mem hz w)),
        addReal, UpperHalfPlane.coe_vadd,
        UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w))]
    let G (z : InfinitePlace F → ℂ) : ℂ :=
      Ffn (fun w ↦ UpperHalfPlane.ofComplex (sh z w)) -
        Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w))
    have hG_diff : DifferentiableOn ℂ G (cuspTubeSet F Y₀) :=
      (hhol.comp hsh_diff.differentiableOn hsh_mem).sub hhol
    have hG_zero := eqOn_tube_of_ne_zero_differentiableOn hY₀ hD_diff hz₀ hDz₀ hG_diff fun z hz hDz ↦ by
      dsimp only [G]
      rw [hsh_of z hz]
      let τz : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hτz : ∀ w, Y₀ < (τz w).im := fun w ↦ by
        change Y₀ < (UpperHalfPlane.ofComplex (z w) : ℂ).im
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w))]; exact hz w
      have hτzβ : ∀ w, Y₀ < (addReal β τz w).im := fun w ↦ by simp [addReal, hτz w]
      apply mul_left_cancel₀ hDz
      rw [mul_sub, mul_zero, ← isPeriodic_of_isConvergentQSeries hD hβ τz,
        heq (addReal β τz) hτzβ, isPeriodic_of_isConvergentQSeries hD hβ τz, heq τz hτz,
        isPeriodic_of_isConvergentQSeries hN hβ τz, sub_self]
    have hval := hG_zero (fun w ↦ (τ w : ℂ)) hτ
    dsimp only [G] at hval
    rw [hsh_of _ hτ, show (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ from
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos] at hval
    exact sub_eq_zero.mp hval
  have hIM : FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ≤
      (M : FractionalIdeal (𝓞 F)⁰ F) := by
    change FractionalIdeal.dual ℤ ℚ (FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F)) ≤ _
    rw [FractionalIdeal.dual_dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F)]
  obtain ⟨Q, hQ⟩ := exists_qSeriesEvalP3_on_tube hY₀ hIM hhol hper hbdd
  refine ⟨Q, ?_, hQ⟩
  let s := shiftQSeriesHom Y₀ M
  have hconv_diff : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) (s (D * Q - N)))
      (fun τ ↦ fD (shiftIm Y₀ hY₀ τ) * Ffn (shiftIm Y₀ hY₀ τ) - fN (shiftIm Y₀ hY₀ τ)) := by
    rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) (s (D * Q - N)) = s D * s Q - s N by
      rw [map_sub, map_mul]; exact FormalQSeries.ext rfl]
    refine (hasSum_formalQSeries_mul ?_ ?_).sub ?_
    · exact fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ D τ _).mp (hD _)
    · exact fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ Q τ _).mp
        (hQ _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
    · exact fun τ ↦ (qSeriesEvalP3_shiftIm_iff hY₀ N τ _).mp (hN _)
  have hs0 : s (D * Q - N) = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective hconv_diff
      (τ₀ := fun _ ↦ UpperHalfPlane.I) (Filter.Eventually.of_forall fun z ↦
        sub_eq_zero.mpr (heq _ fun w ↦ by rw [shiftIm_im]; linarith [(UpperHalfPlane.ofComplex (z w)).im_pos]))
  exact sub_eq_zero.mp (shiftQSeriesHom_injective Y₀ M (hs0.trans (map_zero s).symm))

end TubeHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
