module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartExtend
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartLinSplit
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination

/-!
# Local Ball Nonvanishing `hevChart_loc_ext` on `Y0ℂ` (`ExtChartInj`)

Proves `hevChart_loc_ext`: no nonzero regular function `x : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)`
vanishes identically on a nonempty open ball inside `V_chart ep j.1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ChartInjectivity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

private lemma eq_zero_of_sum_constHom_map_eq_zero {L : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {n : ℕ} (ep : ExtParams P 𝔫 cl)
    {b : Fin n → ℂ} (hb_li : let _ := (ιK_ext ep).toAlgebra; LinearIndependent (K_ext ep) b)
    (f : Fin n → FormalQSeries F L (O_ext ep))
    (hS0 : (∑ r : Fin n, FormalQSeries.constHom (b r) *
      TateCuspData.mapFormalQSeries (ιO_ext ep) (f r)) = 0) :
    ∀ r : Fin n, f r = 0 := fun r ↦ by
  refine FormalQSeries.ext (funext fun ν ↦ hιO_ext ep ?_)
  change _ = ιO_ext ep 0; rw [map_zero]
  let _ := (ιK_ext ep).toAlgebra
  let cHom : FormalQSeries F L ℂ →+ ℂ :=
    { toFun := fun g ↦ g.coeff ν, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have h0 : ∑ r' : Fin n, b r' * ιO_ext ep ((f r').coeff ν) = 0 := by
    have hs := congrArg cHom hS0
    rw [map_sum cHom, map_zero] at hs
    refine Eq.symm (hs.symm.trans (Finset.sum_congr rfl fun r' _ ↦ ?_))
    change (FormalQSeries.constHom (b r') * TateCuspData.mapFormalQSeries (ιO_ext ep) (f r')).coeff ν = _
    rw [constHom_mul_coeff]; rfl
  have hlin : ∑ r' : Fin n,
      (algebraMap (O_ext ep) (K_ext ep) ((f r').coeff ν)) • b r' = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun r' _ ↦ ?_) h0
    rw [Algebra.smul_def, mul_comm]; rfl
  exact (congrArg (ιK_ext ep) (Fintype.linearIndependent_iff.mp hb_li _ hlin r)).trans (map_zero _)

private lemma annihilate_poly_zero_of_ball (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    {n : ℕ} (a : Fin n → Γ((C_ext_O ep).scheme.left, V_O ep j.1)) (b : Fin n → ℂ)
    (hb_li : let _ := (ιK_ext ep).toAlgebra; LinearIndependent (K_ext ep) b)
    {z_b : InfinitePlace F → ℂ} {r_b : ℝ} (hr_b : 0 < r_b)
    (hball_sub : Metric.ball z_b r_b ⊆ V_chart ep j.1 ∩ V_chart ep (Sum.inl (Sum.inl 0)))
    (hvan : ∀ z ∈ Metric.ball z_b r_b,
      ∑ r : Fin n, b r * ofSection (a r) (.of ℂ)
        ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left = 0) :
    ∀ r : Fin n, a r = 0 := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have hch_j := Classical.choose_spec ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j.1)
  let π_j := Classical.choose hch_j; have hπ_j := Classical.choose_spec hch_j
  have hch_0 := Classical.choose_spec ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0)))
  let π₀ := Classical.choose hch_0; have hπ₀ := Classical.choose_spec hch_0
  choose Q hQ using fun r : Fin n ↦ hπ_j.1 (a r)
  let deg : ℕ := Finset.univ.sup fun r : Fin n ↦ (Q r).totalDegree
  let Q' (r : Fin n) : MvPolynomial (ExtIndex ep) (O_ext ep) :=
    ∑ m ∈ (Q r).support, MvPolynomial.C ((Q r).coeff m) *
      MvPolynomial.X j.1 ^ (deg - m.sum fun _ c ↦ c) * ∏ k ∈ m.support, MvPolynomial.X k ^ m k
  let deg' : ℕ := max deg (Finset.univ.sup fun r : Fin n ↦ (Q' r).totalDegree)
  let num := fun k ↦ rmExtCoordQSeries ep k (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
  let denom := rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
  let Q'_hom (r : Fin n) : FormalQSeries F (rmExtQLattice ep) (O_ext ep) := ∑ m ∈ (Q' r).support,
    FormalQSeries.constHom ((Q' r).coeff m) * denom ^ ((Q' r).totalDegree - m.sum fun _ c ↦ c) * ∏ k ∈ m.support, num k ^ m k
  let G (z : InfinitePlace F → ℂ) : ℂ :=
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
    ∑ r : Fin n, b r * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (deg' - (Q' r).totalDegree) *
      ∑ m ∈ (Q' r).support, ιO_ext ep ((Q' r).coeff m) *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ ((Q' r).totalDegree - m.sum fun _ c ↦ c) *
        ∏ k ∈ m.support, rmExtNullCoords ep τ k ^ m k)
  have hG_an : AnalyticOnNhd ℂ G (halfSpaceSet F) := fun z₀ hz₀ ↦ by
    let term_r (r : Fin n) (z : InfinitePlace F → ℂ) : ℂ :=
      b r * (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) (Sum.inl (Sum.inl 0)) ^
        (deg' - (Q' r).totalDegree) *
        ∑ m ∈ (Q' r).support, ιO_ext ep ((Q' r).coeff m) *
          rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) (Sum.inl (Sum.inl 0)) ^
            ((Q' r).totalDegree - m.sum fun _ c ↦ c) *
          ∏ k ∈ m.support, rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) k ^ m k)
    have han_r (r : Fin n) : AnalyticAt ℂ (term_r r) z₀ := by
      let term (m : ExtIndex ep →₀ ℕ) (z : InfinitePlace F → ℂ) : ℂ :=
        ιO_ext ep ((Q' r).coeff m) *
          rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) (Sum.inl (Sum.inl 0)) ^
            ((Q' r).totalDegree - m.sum fun _ c ↦ c) *
          ∏ k ∈ m.support, rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) k ^ m k
      have han_m (m : ExtIndex ep →₀ ℕ) : AnalyticAt ℂ (term m) z₀ := by
        let fac (k : ExtIndex ep) (z : InfinitePlace F → ℂ) : ℂ :=
          rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) k ^ m k
        have han_f (k : ExtIndex ep) : AnalyticAt ℂ (fac k) z₀ :=
          (rmExtCoords_analyticAt' ep k hz₀).pow (m k)
        exact (analyticAt_const.mul
          ((rmExtCoords_analyticAt' ep (Sum.inl (Sum.inl 0)) hz₀).pow _)).mul
          ((Finset.analyticAt_prod m.support (f := fac) fun k _ ↦ han_f k).congr
            (Filter.Eventually.of_forall fun z ↦ by simp only [Finset.prod_apply]; rfl))
      have hs := (Finset.analyticAt_sum (Q' r).support (f := term) fun m _ ↦ han_m m).congr
        (Filter.Eventually.of_forall fun z ↦ by simp only [Finset.sum_apply]; rfl)
      exact analyticAt_const.mul (((rmExtCoords_analyticAt' ep (Sum.inl (Sum.inl 0)) hz₀).pow _).mul hs)
    exact (Finset.analyticAt_sum Finset.univ (f := term_r) fun r _ ↦ han_r r).congr
      (Filter.Eventually.of_forall fun z ↦ by simp only [G, Finset.sum_apply]; rfl)
  have hQ'_eval (r : Fin n) {z : InfinitePlace F → ℂ} (hzj : z ∈ V_chart ep j.1)
      (hz0 : z ∈ V_chart ep (Sum.inl (Sum.inl 0))) :
      let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
      rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (deg' - (Q' r).totalDegree) *
        ∑ m ∈ (Q' r).support, ιO_ext ep ((Q' r).coeff m) *
          rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ ((Q' r).totalDegree - m.sum fun _ c ↦ c) *
          ∏ k ∈ m.support, rmExtNullCoords ep τ k ^ m k =
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (deg' - deg) *
          rmExtNullCoords ep τ j.1 ^ deg * ofSection (a r) (.of ℂ) ((C_ext_O ep).point τ).left := by
    intro τ
    have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords ((C_ext_O ep).point τ).left
        (rmExtNullCoords ep τ) := by
      dsimp only [rmExtBundle]
      rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
      exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) τ
    have hu0 : rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ≠ 0 := hz0.2
    have huj : rmExtNullCoords ep τ j.1 ≠ 0 := hzj.2
    have hlands_j := (hcoords.landsIn_iff_isUnit j.1).mpr huj.isUnit
    have hbase : CommRingCat.Hom.hom (Spec.preimage (((C_ext_O ep).point τ).left ≫ (C_ext_O ep).scheme.hom)) =
        ιO_ext ep := by
      rw [Over.w]; change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom _))) = _
      rw [Spec.preimage_map]; rfl
    have hev_j : ofSection (a r) (.of ℂ) ((C_ext_O ep).point τ).left =
        MvPolynomial.eval₂ (ιO_ext ep) (fun k ↦ rmExtNullCoords ep τ k * (rmExtNullCoords ep τ j.1)⁻¹) (Q r) := by
      rw [← hQ r, hπ_j.2.2 hlands_j (Q r), hbase, MvPolynomial.coe_eval₂Hom]
      congr 1; funext k; simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse huj.isUnit k
    exact q'_eval_homog_aux (ιO_ext ep) (rmExtNullCoords ep τ) hu0 huj (Q r)
      (Finset.le_sup (f := fun r : Fin n ↦ (Q r).totalDegree) (Finset.mem_univ r))
      (le_max_left _ _) (Q' r) rfl
      (le_trans (Finset.le_sup (f := fun r : Fin n ↦ (Q' r).totalDegree) (Finset.mem_univ r)) (le_max_right _ _))
      _ hev_j
  have hG_zero : ∀ z ∈ halfSpaceSet F, G z = 0 :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_halfSpaceSet.isPreconnected
      (hball_sub (Metric.mem_ball_self hr_b)).1.1 <| by
      filter_upwards [Metric.ball_mem_nhds z_b hr_b] with z hz
      dsimp only [G]
      have hev_r (r : Fin n) := hQ'_eval r (hball_sub hz).1 (hball_sub hz).2
      dsimp only at hev_r
      simp_rw [hev_r]
      rw [Finset.sum_congr rfl (fun r _ ↦ mul_left_comm (b r)
          (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) (Sum.inl (Sum.inl 0)) ^ (deg' - deg) *
            rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) j.1 ^ deg)
          (ofSection (a r) (.of ℂ) ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left)),
        ← Finset.mul_sum, hvan z hz, mul_zero]; rfl
  let S_ℂ : FormalQSeries F (rmExtQLattice ep) ℂ := ∑ r : Fin n,
    FormalQSeries.constHom (b r) *
      TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ (deg' - (Q' r).totalDegree) * Q'_hom r)
  have hS_conv : IsConvergentQSeries S_ℂ 0 := fun τ ↦ by
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    have hG0 := hG_zero (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
    have hζ_a : Units.map (ιO_ext ep).toMonoidHom (ζ_aug_ext ep) = zetaLevelComplex (P.t cl) ep.e 1 ep.r' :=
      Units.ext (hζ_aug_ext ep)
    have hζ_e : Units.map (ιO_ext ep).toMonoidHom (ζ_ev_ext ep) = zetaEvenComplex ep := Units.ext (hζ_ev_ext ep)
    have hζ_s : Units.map (ιO_ext ep).toMonoidHom (ζ_sep_ext ep) = zetaSepComplex ep := Units.ext (hζ_sep_ext ep)
    have hc_num0 : IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) denom)
        (fun τ ↦ rmExtNullCoords ep τ (Sum.inl (Sum.inl 0))) := by
      change IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) (num (Sum.inl (Sum.inl 0)))) _
      rw [rmExtCoordQSeries_map, hζ_a, hζ_e, hζ_s]; exact isConvergentQSeries_rmExtCoordQSeries ep _
    have hconv_r (r : Fin n) : IsConvergentQSeries
        (FormalQSeries.constHom (b r) *
          TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ (deg' - (Q' r).totalDegree) * Q'_hom r))
        (fun τ ↦ b r * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (deg' - (Q' r).totalDegree) *
          ∑ m ∈ (Q' r).support, ιO_ext ep ((Q' r).coeff m) *
            rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ ((Q' r).totalDegree - m.sum fun _ c ↦ c) *
            ∏ k ∈ m.support, rmExtNullCoords ep τ k ^ m k)) := by
      have hc1 := hc_num0.pow (deg' - (Q' r).totalDegree)
      rw [← map_pow (TateCuspData.mapFormalQSeries (ιO_ext ep))] at hc1
      have hc2 := hasSum_formalQSeries_mul hc1 (ext_qhom_isConvergent' ep (Q' r))
      rw [← map_mul (TateCuspData.mapFormalQSeries (ιO_ext ep))] at hc2
      exact hasSum_formalQSeries_mul (isConvergentQSeries_constHom (b r)) hc2
    have hs_sum := isConvergentQSeries_sum Finset.univ (fun r _ ↦ hconv_r r) τ
    have heq0 : (∑ i : Fin n, b i * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (deg' - (Q' i).totalDegree) *
        ∑ m ∈ (Q' i).support, ιO_ext ep ((Q' i).coeff m) *
          rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ ((Q' i).totalDegree - m.sum fun _ c ↦ c) *
          ∏ k ∈ m.support, rmExtNullCoords ep τ k ^ m k)) = (0 : HilbertHalfSpace F → ℂ) τ := by
      rw [Pi.zero_apply]; simpa only [G, hτ_eq] using hG0
    rwa [← heq0]
  have hS0 : S_ℂ = 0 := formalQSeries_eq_zero_of_isConvergentQSeries_zero hS_conv
  have hQ'_0 : ∀ r : Fin n, denom ^ (deg' - (Q' r).totalDegree) * Q'_hom r = 0 :=
    eq_zero_of_sum_constHom_map_eq_zero ep hb_li _ hS0
  have hQ'_hom0 (r : Fin n) : Q'_hom r = 0 :=
    ((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).pow
      (deg' - (Q' r).totalDegree)).mul_right_eq_zero.mp (hQ'_0 r)
  have hπ0_zero (r : Fin n) : π₀ (Q' r) = 0 := by
    refine rmExtNullChartToFormalRingQ0_injective (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
      (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) (Subtype.ext ?_)
    have hQ_eval : MvPolynomial.eval₂ FormalQSeries.constHom
        (fun k ↦ rmExtRatioQSeries ep k (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)) (Q' r) = 0 := by
      let uinv : FormalQSeries F (rmExtQLattice ep) (O_ext ep) :=
        ↑((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).unit⁻¹)
      have hu : denom * uinv = 1 := (isUnit_rmExtDenomQSeries ep _ _ _).mul_val_inv
      have hclear : denom ^ (Q' r).totalDegree * MvPolynomial.eval₂ FormalQSeries.constHom
          (fun k ↦ num k * uinv) (Q' r) = Q'_hom r := by
        rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hpow := pow_split_sum_supp m (MvPolynomial.le_totalDegree hm) denom
        have hp : (∏ k ∈ m.support, denom ^ m k) * ∏ k ∈ m.support, (num k * uinv) ^ m k =
            ∏ k ∈ m.support, num k ^ m k := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← mul_pow, mul_left_comm, hu, mul_one]
        rw [hpow]; linear_combination FormalQSeries.constHom ((Q' r).coeff m) *
          denom ^ ((Q' r).totalDegree - m.sum fun _ c ↦ c) * hp
      have h1 : MvPolynomial.eval₂ FormalQSeries.constHom (fun k ↦ num k * uinv) (Q' r) =
          uinv ^ (Q' r).totalDegree * (denom ^ (Q' r).totalDegree *
            MvPolynomial.eval₂ FormalQSeries.constHom (fun k ↦ num k * uinv) (Q' r)) := by
        rw [← mul_assoc, ← mul_pow, mul_comm uinv denom, hu, one_pow, one_mul]
      change MvPolynomial.eval₂ FormalQSeries.constHom (fun k ↦ num k * uinv) (Q' r) = 0
      rw [h1, hclear, hQ'_hom0 r, mul_zero]
    rw [map_zero]
    change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (Q' r)) = 0
    rw [affineChartQSeriesHom_apply]; exact hQ_eval
  intro r; have ha_ev0 : evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) (a r)) = 0 := by
    ext z₀ hz₀; by_contra hne
    have hcont := ((evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) (a r))).2.continuousOn.continuousAt
      ((isOpen_V_chart ep j.1).mem_nhds hz₀))
    have hne0 : extendZero F (V_chart ep j.1)
        (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) (a r))).1 z₀ ≠ 0 := by
      rw [extendZero_apply_of_mem _ hz₀]; exact hne
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hne0)
    have hf0_ne : rmExtNullForm ep (Sum.inl (Sum.inl 0)) ≠ 0 := fun h0 ↦ by
      obtain ⟨z_0, hz_0⟩ := V_chart_zero_nonempty ep
      exact hz_0.2 (congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 _) h0)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
    obtain ⟨z₁, hz₁_ball, hnz0⟩ := halfSpaceSet_restrict_ne_zero hf0_ne (lt_min hr₀ hr₁)
      fun z hz ↦ (hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz)).1
    have hz₁j : z₁ ∈ V_chart ep j.1 := hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz₁_ball)
    have hz₁0 : z₁ ∈ V_chart ep (Sum.inl (Sum.inl 0)) := ⟨hz₁j.1, hnz0⟩
    let τ₁ := fun p ↦ UpperHalfPlane.ofComplex (z₁ p)
    have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords ((C_ext_O ep).point τ₁).left
        (rmExtNullCoords ep τ₁) := by
      dsimp only [rmExtBundle]; rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
      exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) τ₁
    have hnz0' : rmExtNullCoords ep τ₁ (Sum.inl (Sum.inl 0)) ≠ 0 := hnz0
    have hlands0 := (hcoords.landsIn_iff_isUnit (Sum.inl (Sum.inl 0))).mpr hnz0'.isUnit
    have h0_eval : ofSection (π₀ (Q' r)) (.of ℂ) ((C_ext_O ep).point τ₁).left = 0 := by
      rw [hπ0_zero r, ofSection_eq hlands0, map_zero]
    have hclr0 := hQ'_eval r hz₁j hz₁0
    have hbase : CommRingCat.Hom.hom (Spec.preimage (((C_ext_O ep).point τ₁).left ≫ (C_ext_O ep).scheme.hom)) = ιO_ext ep := by
      rw [Over.w]; change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom _))) = _; rw [Spec.preimage_map]; rfl
    have hev0 := hπ₀.2.2 hlands0 (Q' r)
    rw [hbase, show (fun k ↦ (rmExtBundle (C_ext_O ep)).transition (Sum.inl (Sum.inl 0)) k (.of ℂ)
        ((C_ext_O ep).point τ₁).left) = fun k ↦ rmExtNullCoords ep τ₁ k *
        (rmExtNullCoords ep τ₁ (Sum.inl (Sum.inl 0)))⁻¹ from funext fun k ↦ by
      simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hnz0'.isUnit k] at hev0
    rw [MvPolynomial.coe_eval₂Hom] at hev0
    have hsum0 : (∑ m ∈ (Q' r).support, ιO_ext ep ((Q' r).coeff m) *
        rmExtNullCoords ep τ₁ (Sum.inl (Sum.inl 0)) ^ ((Q' r).totalDegree - m.sum fun _ c ↦ c) *
        ∏ k ∈ m.support, rmExtNullCoords ep τ₁ k ^ m k) = 0 := by
      rw [← eval₂_clear_denom_mul (ιO_ext ep) (rmExtNullCoords ep τ₁) (mul_inv_cancel₀ hnz0') (Q' r),
        ← hev0, h0_eval, mul_zero]
    dsimp only at hclr0; rw [hsum0, mul_zero] at hclr0
    have hdiff := hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hz₁_ball)
    simp only [Set.mem_ofPred_eq, extendZero_apply_of_mem _ hz₁j] at hdiff
    exact hdiff ((evC_ext_eval_app ep j.1 (a r) hz₁j).trans
      ((mul_eq_zero.mp hclr0.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hnz0') (pow_ne_zero _ hz₁j.2))))
  by_contra har; obtain ⟨z, hz⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
  obtain ⟨_, _, _, hnz⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 (a r) har z hz 1 one_pos; exact hnz (by rw [ha_ev0]; rfl)

theorem hevChart_loc_ext (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (x : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) (hx : x ≠ 0) :
    ∀ z₀ ∈ V_chart ep j.1, ∀ ε > 0, ∃ z₁ ∈ Metric.ball z₀ ε, ∃ hz₁ : z₁ ∈ V_chart ep j.1,
      (evChart_ext ep j x).eval hz₁ ≠ 0 := by
  intro z₀ hz₀ ε hε; by_contra hvan; push Not at hvan
  have : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := have := j.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
  obtain ⟨_, q, p, hq, hrel⟩ := exists_integral_and_denom_W_ℂ ep j x
  have hp_van : ∀ z₁ ∈ Metric.ball z₀ ε, ∀ hz₁ : z₁ ∈ V_chart ep j.1,
      (evC_ext ep j.1 p).eval hz₁ = 0 := fun z₁ hz₁_ball hz₁ ↦ by
    have hev := congrArg (fun h : HolomorphicOnOpen F (V_chart ep j.1) ↦ h.eval hz₁)
      ((exists_holomorphic_extension_W_ℂ ep j x).choose_spec q p hq hrel)
    change (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q) * evChart_ext ep j x).eval hz₁ =
      (evC_ext ep j.1 p).eval hz₁ at hev
    rw [HolomorphicOnOpen.eval_mul, hvan z₁ hz₁_ball hz₁, mul_zero] at hev; exact hev.symm
  have hf0_ne : rmExtNullForm ep (Sum.inl (Sum.inl 0)) ≠ 0 := fun h0 ↦ by
    obtain ⟨z_0, hz_0⟩ := V_chart_zero_nonempty ep
    exact hz_0.2 (congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 _) h0)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
  obtain ⟨z_b, hz_b_ball, hnz0⟩ := halfSpaceSet_restrict_ne_zero hf0_ne (lt_min hε hr₁)
    fun z hz ↦ (hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz)).1
  have hz_bj : z_b ∈ V_chart ep j.1 := hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz_b_ball)
  obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.mem_nhds_iff.mp
    ((Metric.isOpen_ball.inter ((isOpen_V_chart ep j.1).inter (isOpen_V_chart ep (Sum.inl (Sum.inl 0))))).mem_nhds
      ⟨Metric.ball_subset_ball (min_le_left _ _) hz_b_ball, hz_bj, hz_bj.1, hnz0⟩)
  obtain ⟨n, a, b, D, hD0, hb_li, hDp⟩ := exists_fin_tmul_K_indep ep j.1 p
  have ha0 := annihilate_poly_zero_of_ball ep j a b hb_li hr_b
    (fun z hz ↦ (hr_b_sub hz).2) fun z hz ↦ by
    have hzε := (hr_b_sub hz).1; have hzj := (hr_b_sub hz).2.1
    have hp0 := hp_van z hzε hzj
    let _ := cExtCAlgebra ep (V_ℂ ep j.1)
    have hev_eq := congrArg (fun h : HolomorphicOnOpen F (V_chart ep j.1) ↦ h.eval hzj)
      (congrArg (evC_ext ep j.1) hDp)
    rw [map_mul (evC_ext ep j.1), (evC_ext ep j.1).commutes, HolomorphicOnOpen.eval_mul,
      hp0, mul_zero] at hev_eq
    let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j.1)
    let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j.1)
    let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ)
      (isAffineOpen_V_O ep j.1)
    have hev_sum : (evC_ext ep j.1 (eA (∑ r : Fin n, a r ⊗ₜ[O_ext ep] b r))).eval hzj = ∑ r : Fin n,
        b r * ofSection (a r) (.of ℂ) ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left := by
      let evA : HolomorphicOnOpen F (V_chart ep j.1) →+ ℂ :=
        { toFun := fun f ↦ f.eval hzj, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      rw [map_sum eA, map_sum (evC_ext ep j.1)]
      change evA (∑ r : Fin n, evC_ext ep j.1 (eA (a r ⊗ₜ[O_ext ep] b r))) = _
      rw [map_sum evA]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (evC_ext ep j.1 (pullbackTensorHom _ ℂ (V_O ep j.1) (a r ⊗ₜ b r))).eval hzj = _
      rw [pullbackTensorHom_tmul, map_mul (evC_ext ep j.1), HolomorphicOnOpen.eval_mul]
      have hb_ev : (evC_ext ep j.1 (toOpenR' (C_ext_O ep).scheme.hom ℂ
          (bcFst (C_ext_O ep).scheme.hom ℂ ⁻¹ᵁ V_O ep j.1) (b r))).eval hzj = b r :=
        congrArg (fun h : HolomorphicOnOpen F _ ↦ h.eval hzj) ((evC_ext ep j.1).commutes (b r))
      rw [hb_ev, mul_comm]
      congr 1; exact evC_ext_eval_app ep j.1 (a r) hzj
    rw [hev_sum] at hev_eq; exact hev_eq.symm
  have hp0 : p = 0 := by
    let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j.1)
    let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j.1)
    let _ := cExtCAlgebra ep (V_ℂ ep j.1)
    rw [Finset.sum_eq_zero (fun r _ ↦ by rw [ha0 r, TensorProduct.zero_tmul]), map_zero] at hDp
    exact ((Ne.isUnit fun h0 ↦ hD0 (hιO_ext ep (h0.trans (map_zero _).symm))).map
      (algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j.1))).mul_right_eq_zero.mp hDp
  rw [hp0, map_zero] at hrel
  have hq0 : ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom
      ((pC_extℂ ep).app (V_O ep j.1) q) ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
    obtain ⟨z₁, _, _, hnz⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 q hq z hz 1 one_pos
    exact hnz (by rw [algebraMap_W_ℂ_injective ep j (h0.trans (map_zero _).symm), map_zero]; rfl)
  exact hx (mul_eq_zero.mp hrel |>.resolve_left hq0)

end ChartInjectivity

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
