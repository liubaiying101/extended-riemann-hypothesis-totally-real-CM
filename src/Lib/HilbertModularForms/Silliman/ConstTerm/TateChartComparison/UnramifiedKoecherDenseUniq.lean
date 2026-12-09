module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowRel
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.Main
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birational `q`-Series Uniqueness and `RMChartUnrQExpCompat`

1. `formalQSeries_eq_zero_of_eventually_atImInfty_of_hol_ne_zero`: `q`-series vanishing at
   `atImInfty` away from the zero locus of a nonzero holomorphic function on `halfSpaceSet F` is `0`.
2. `RMChartUnrQExpCompat`: unramified-curve compatibility pairing `RMChartQExpCompat (U.G.X c) ctx`
   with a factorization `ι_unr ≫ unramifiedToUab U c = ι_f` and `qExp_unr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section DenseQSeriesUniq

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma norm_eF_le_one_of_posSupport {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (ν : PosSupport M) (τ : HilbertHalfSpace F) : ‖eF ν.1 τ‖ ≤ 1 := by
  have hre : ∀ w : InfinitePlace F, 0 ≤ realEmb w ν.1 := fun w ↦ by
    rcases ν.2.2 with h0 | htp
    · rw [h0, map_zero]
    · exact (NumberField.isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w)).le
  unfold eF
  rw [Complex.norm_exp, ← Real.exp_zero]
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.mul_sum, Complex.re_sum]
  have hterm (w : InfinitePlace F) :
      (2 * ↑Real.pi * Complex.I * ((realEmb w ν.1 : ℂ) * (τ w : ℂ))).re =
        -(2 * Real.pi * (realEmb w ν.1 * (τ w).im)) := by
    simp [Complex.mul_re, Complex.mul_im]
  simp_rw [hterm, Finset.sum_neg_distrib, neg_nonpos]
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)
    (mul_nonneg (hre w) (τ w).im_pos.le)

private lemma eF_add_ofComplex {a : F} (τ₁ : HilbertHalfSpace F) {z : InfinitePlace F → ℂ}
    (hz : ∀ w, 0 < (z w).im) :
    eF a τ₁ * eF a (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
      eF a (fun w ↦ UpperHalfPlane.ofComplex ((τ₁ w : ℂ) + z w)) := by
  unfold eF
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h_sum_im : 0 < ((τ₁ w : ℂ) + z w).im := by
    rw [Complex.add_im, UpperHalfPlane.coe_im]; exact add_pos (τ₁ w).im_pos (hz w)
  rw [congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos (hz w)),
    congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos h_sum_im)]
  ring

/-- Vanishing of a formal `q`-series at `atImInfty` outside the zero set of a nonzero holomorphic
function on `halfSpaceSet F` implies `f = 0`. -/
theorem formalQSeries_eq_zero_of_eventually_atImInfty_of_hol_ne_zero
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    {H : (InfinitePlace F → ℂ) → ℂ} (hH_an : AnalyticOnNhd ℂ H (halfSpaceSet F))
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) (hH_ne : H z₀ ≠ 0)
    (hf : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      H (fun w ↦ (τ w : ℂ)) ≠ 0 → QSeriesEvalP3 f τ 0) :
    f = 0 := by
  have hpi : ∀ᶠ y : InfinitePlace F → ℝ in Filter.pi (fun _ ↦ Filter.atTop),
      ∀ τ : HilbertHalfSpace F, (fun w ↦ (τ w).im) = y →
        H (fun w ↦ (τ w : ℂ)) ≠ 0 → QSeriesEvalP3 f τ 0 := by
    rw [atImInfty, Filter.eventually_comap] at hf; exact hf
  obtain ⟨I_set, _, S, hS_top, hS_sub⟩ := Filter.mem_pi.mp hpi
  choose B hB using fun w : InfinitePlace F ↦ Filter.eventually_atTop.mp (hS_top w)
  have : Nonempty (InfinitePlace F) :=
    Fintype.card_pos_iff.mp
      (by rw [Geometry.Compactification.card_infinitePlace_eq_finrank]; exact Module.finrank_pos)
  let Y : ℝ := max 2 (1 + Finset.univ.sup' Finset.univ_nonempty B)
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hYB (w : InfinitePlace F) : B w ≤ Y :=
    (Finset.le_sup' B (Finset.mem_univ w)).trans
      (by linarith [le_max_right 2 (1 + Finset.univ.sup' Finset.univ_nonempty B)])
  let U_Y : Set (InfinitePlace F → ℂ) := {z | ∀ w, Y + 1 < (z w).im}
  have hU_open : IsOpen U_Y := by
    rw [show U_Y = ⋂ w : InfinitePlace F, {z : InfinitePlace F → ℂ | Y + 1 < (z w).im} by ext; simp [U_Y]]
    exact isOpen_iInter_of_finite fun w ↦ isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply w))
  have hU_sub : U_Y ⊆ halfSpaceSet F := fun z hz w ↦ by have := hz w; linarith
  have hconv : Convex ℝ (halfSpaceSet F) := fun x hx y hy a b ha hb hab w ↦ by
    change 0 < (a • x w + b • y w).im
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy w
    · linarith [mul_pos ha_pos (hx w), mul_nonneg hb (hy w).le]
  have hU_ne : ∃ z₂ ∈ U_Y, H z₂ ≠ 0 := by
    by_contra hnone; push Not at hnone
    let z₁ : InfinitePlace F → ℂ := fun _ ↦ ((Y + 2 : ℝ) : ℂ) * Complex.I
    have hz₁ : z₁ ∈ U_Y := fun w ↦ by simp [z₁]
    have hev : H =ᶠ[𝓝 z₁] 0 := Filter.Eventually.mono (hU_open.mem_nhds hz₁) fun z hz ↦ hnone z hz
    exact hH_ne (hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected (hU_sub hz₁) hev hz₀)
  obtain ⟨z₂, hz₂_U, hz₂_ne⟩ := hU_ne
  have h_ev_nhds : ∀ᶠ z in 𝓝 z₂, z ∈ U_Y ∧ H z ≠ 0 :=
    Filter.Eventually.and (hU_open.mem_nhds hz₂_U) ((hH_an z₂ (hU_sub hz₂_U)).continuousAt.eventually_ne hz₂_ne)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp h_ev_nhds
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε_pos (by norm_num)
  let z_shift : InfinitePlace F → ℂ := fun w ↦ z₂ w - ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hdist_shift : z_shift ∈ Metric.ball z₂ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro w
    have hnorm : ‖z_shift w - z₂ w‖ = δ / 2 := by
      rw [show z_shift w - z₂ w = -(((δ / 2 : ℝ) : ℂ) * Complex.I) by dsimp only [z_shift]; ring,
        norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [dist_eq_norm, hnorm]
    exact lt_of_lt_of_le (half_lt_self hδ_pos) (min_le_left _ _)
  have hz_shift_im (w : InfinitePlace F) : Y ≤ (z_shift w).im := by
    have h1 := hz₂_U w; have h2 : δ ≤ 1 / 2 := min_le_right _ _
    simp only [z_shift, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]; linarith
  let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z_shift w)
  have hτ₁_coe (w : InfinitePlace F) : (τ₁ w : ℂ) = z_shift w :=
    congrArg (fun u : UpperHalfPlane ↦ (u : ℂ))
      (UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [hY2, hz_shift_im w]))
  have hτ₁_eval : QSeriesEvalP3 f τ₁ 0 := by
    refine hS_sub (fun w _ ↦ hB w (τ₁ w).im ((hYB w).trans ?_)) τ₁ rfl ?_
    · rw [← UpperHalfPlane.coe_im, hτ₁_coe]; exact hz_shift_im w
    · rw [show (fun w ↦ (τ₁ w : ℂ)) = z_shift from funext hτ₁_coe]
      exact (hε_ball hdist_shift).2
  let f_shift : FormalQSeries F M ℂ := ⟨fun ν ↦ f.coeff ν * eF ν.1 τ₁⟩
  have hf_shift_sum (τ : HilbertHalfSpace F) :
      Summable (fun ν : PosSupport M ↦ ‖f_shift.coeff ν * eF ν.1 τ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) hτ₁_eval.1
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_eF_le_one_of_posSupport ν τ)
  let fS : HilbertHalfSpace F → ℂ := fun τ ↦ ∑' ν : PosSupport M, f_shift.coeff ν * eF ν.1 τ
  have hfS_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (RingHom.id ℂ) f_shift) fS :=
    fun τ ↦ ⟨(hf_shift_sum τ).congr fun ν ↦ by rfl, (hf_shift_sum τ).of_norm.hasSum⟩
  let τ₀' : HilbertHalfSpace F := fun _ ↦ ⟨((δ / 2 : ℝ) : ℂ) * Complex.I, by simpa using half_pos hδ_pos⟩
  have hvan : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀' w : ℂ)), fS (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds _ (half_pos hδ_pos)) fun z hz ↦ ?_
    have hz_ball (w : InfinitePlace F) : dist (z w) (τ₀' w : ℂ) < δ / 2 :=
      (dist_le_pi_dist z (fun w ↦ (τ₀' w : ℂ)) w).trans_lt (Metric.mem_ball.mp hz)
    have hz_sum_ball : (fun w ↦ (τ₁ w : ℂ) + z w) ∈ Metric.ball z₂ ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro w
      have h1 : (τ₁ w : ℂ) + z w - z₂ w = z w - (τ₀' w : ℂ) := by
        rw [hτ₁_coe]; simp only [z_shift, τ₀']; ring
      rw [dist_eq_norm, h1, ← dist_eq_norm]
      exact (hz_ball w).trans_le ((half_lt_self hδ_pos).le.trans (min_le_left _ _))
    have h_pos_im (w : InfinitePlace F) : 0 < ((τ₁ w : ℂ) + z w).im := by
      have h1 := hz₂_U w; have h2 := (hε_ball hz_sum_ball).1 w
      exact lt_trans (by linarith) h2
    have hz_pos_im (w : InfinitePlace F) : 0 < (z w).im := by
      have hd : |(z w - (τ₀' w : ℂ)).im| < δ / 2 :=
        (Complex.abs_im_le_norm _).trans_lt (by simpa [Complex.dist_eq] using hz_ball w)
      simp only [Complex.sub_im, τ₀', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hd
      linarith [(abs_sub_lt_iff.mp hd).2]
    have h_sum_im (w : InfinitePlace F) : Y ≤ ((τ₁ w : ℂ) + z w).im := by
      have h1 := hz₂_U w; have h2 := (hε_ball hz_sum_ball).1 w; linarith
    let τ_sum : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex ((τ₁ w : ℂ) + z w)
    have hτ_sum_coe (w : InfinitePlace F) : (τ_sum w : ℂ) = (τ₁ w : ℂ) + z w :=
      congrArg (fun u : UpperHalfPlane ↦ (u : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos (h_pos_im w))
    have h_zero : QSeriesEvalP3 f τ_sum 0 := by
      refine hS_sub (fun w _ ↦ hB w (τ_sum w).im ((hYB w).trans ?_)) τ_sum rfl ?_
      · rw [← UpperHalfPlane.coe_im, hτ_sum_coe]; exact h_sum_im w
      · rw [show (fun w ↦ (τ_sum w : ℂ)) = fun w ↦ (τ₁ w : ℂ) + z w from funext hτ_sum_coe]
        exact (hε_ball hz_sum_ball).2
    have hterm_eq : (fun ν : PosSupport M ↦ f_shift.coeff ν * eF ν.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))) =
        fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 τ_sum := funext fun ν ↦ by
      dsimp only [f_shift]; rw [mul_assoc, eF_add_ofComplex τ₁ hz_pos_im]
    exact (congrArg tsum hterm_eq).trans h_zero.2.tsum_eq
  have hf_shift_zero := formalQSeries_eq_zero_of_isConvergentQSeries_nhd (RingHom.id ℂ).injective hfS_conv hvan
  ext ν
  have hν := congrArg (fun g : FormalQSeries F M ℂ ↦ g.coeff ν) hf_shift_zero
  exact (mul_eq_zero.mp hν).resolve_right (Complex.exp_ne_zero _)

end DenseQSeriesUniq

section UnrCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unramified-curve compatibility extending `RMChartQExpCompat (U.G.X c) ctx` with a factorization
`ι_unr ≫ unramifiedToUab U c = ι_f`, a birational locus `B`, and `qExp_unr` on `p_u ⁻¹ᵁ ctx.V'`. -/
structure RMChartUnrQExpCompat
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMChartMinorCtx (U.G.X c) ι_f)
    (compat : RMChartQExpCompat (U.G.X c) ctx) where
  B : BirationalFiniteToAbelianData U c
  φ_O : U.S.OUnr →+* ℂ
  hφ_O : φ_O.comp U.S.toUnr = U.G.ιO
  γ_cusp : GL (Fin 2) F
  hγ_cusp : γ_cusp ∈ GL2Plus F
  hτ_cusp : ∀ τ : HilbertHalfSpace F, compat.τ_cusp τ = γ_cusp • τ
  ι_unr : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ unramifiedCurve U c
  hfac : ι_unr ≫ unramifiedToUab U c = ι_f
  qExp_unr :
    Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ ctx.V') →+*
      FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  hq_pull_unr :
    ∀ a : Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ ctx.V'),
      (ι_unr.appLE ((unramifiedToUab U c) ⁻¹ᵁ ctx.V') ⊤ (by
        have h1 : ι_unr ⁻¹ᵁ ((unramifiedToUab U c) ⁻¹ᵁ ctx.V') = ι_f ⁻¹ᵁ ctx.V' := by
          rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ ctx.V') hfac
        rw [h1]; exact ctx.htop_V')).hom a =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (qExp_unr a)
  hq_eval_unr :
    ∀ a : Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ ctx.V'),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∀ (hτ_bir : B.H_bir (fun w ↦ ((γ_cusp • τ) w : ℂ)) ≠ 0),
          ∃ _hτ : New.LandsIn ((U.G.X c).ηU (γ_cusp • τ)) ctx.V',
            QSeriesEvalP3 (TateCuspData.mapFormalQSeries compat.φ_unr (qExp_unr a).1.1) τ
              (ofSection a (.of ℂ) (liftComplexPtBir U c B φ_O hφ_O (γ_cusp • τ) hτ_bir))

end UnrCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
