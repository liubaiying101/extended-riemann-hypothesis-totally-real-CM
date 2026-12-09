module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Holomorphicity of Scaled Level-`r² n` RM Theta Coordinates in `τ ∈ ℍ^F`

Shows that `halfSpaceSet F` is connected, that the classical RM theta series evaluated along
`rmPeriodMap τ x` is complex-analytic in `τ`, and that dividing `rmLevelThetaCoord P e n r τ s`
at `rmPeriodMap τ x` by the `s`-independent nonvanishing Gaussian factor `rmGaussFactor` cancels
all `1 / Im τ_w` terms, leaving a function analytic in `τ` on `halfSpaceSet F`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem isConnected_halfSpaceSet : IsConnected (halfSpaceSet F) := by
  have _ := ‹NumberField.IsTotallyReal F›
  have hne : (halfSpaceSet F).Nonempty := ⟨fun _ ↦ Complex.I, fun _ ↦ by simp⟩
  have hconv : Convex ℝ (halfSpaceSet F) := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab w
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hz₂ w
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hz₁ w)) (mul_nonneg hb (hz₂ w).le)
  exact hconv.isConnected hne

theorem rmPeriodMap_ofHalfSpace_analyticAt (x : Fin 2 → F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) x) τ₀ := by
  have hcongr : (fun τ : InfinitePlace F → ℂ ↦
      rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) x) =ᶠ[𝓝 τ₀]
      fun τ : InfinitePlace F → ℂ ↦
        fun w : InfinitePlace F ↦ (realEmb w (x 0) : ℂ) * τ w + (realEmb w (x 1) : ℂ) := by
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hτ₀] with τ hτ
    ext w; simp [rmPeriodMap, UpperHalfPlane.ofComplex_apply_of_im_pos (hτ w)]
  refine AnalyticAt.congr ?_ hcongr.symm
  exact AnalyticAt.pi fun w ↦
    (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) w).analyticAt τ₀)).add analyticAt_const

private noncomputable def rmThetaTauLin (e : F) (n r : ℕ) (a : F) (x : Fin 2 → F) (m : 𝓞 F) :
    (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
  ∑ w : InfinitePlace F,
    (Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((m : F) + a) : ℂ) ^ 2 +
        2 * (realEmb w ((m : F) + a) : ℂ) * (r : ℂ) * (realEmb w (x 0) : ℂ))) •
      ContinuousLinearMap.proj (R := ℂ) w

private lemma norm_rmThetaTauLin_le {e : F} (he : NumberField.IsTotallyPositive e)
    (n r : ℕ) (a : F) (x : Fin 2 → F) (m : 𝓞 F) :
    ‖rmThetaTauLin e n r a x m‖ ≤
      ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
        ((realEmb w ((m : F) + (a + (r : F) * x 0))) ^ 2 + ((r : ℝ) * realEmb w (x 0)) ^ 2) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  have hew : 0 ≤ Real.pi * (n : ℝ) * realEmb w e := mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
    (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le
  have hproj : ‖(ContinuousLinearMap.proj (R := ℂ) w : (InfinitePlace F → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v w
  let A : ℝ := (realEmb w ((m : F) + a)) ^ 2 + 2 * realEmb w ((m : F) + a) * (r : ℝ) * realEmb w (x 0)
  have hcoeff : ‖Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((m : F) + a) : ℂ) ^ 2 +
        2 * (realEmb w ((m : F) + a) : ℂ) * (r : ℂ) * (realEmb w (x 0) : ℂ))‖ = Real.pi * (n : ℝ) * realEmb w e * |A| := by
    rw [show Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((m : F) + a) : ℂ) ^ 2 +
          2 * (realEmb w ((m : F) + a) : ℂ) * (r : ℂ) * (realEmb w (x 0) : ℂ)) =
        ((Real.pi * (n : ℝ) * realEmb w e * A : ℝ) : ℂ) * Complex.I by simp [A]; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hew]
  have hA : |A| ≤ (realEmb w ((m : F) + (a + (r : F) * x 0))) ^ 2 + ((r : ℝ) * realEmb w (x 0)) ^ 2 := by
    rw [show A = (realEmb w ((m : F) + (a + (r : F) * x 0))) ^ 2 - ((r : ℝ) * realEmb w (x 0)) ^ 2 by
      simp only [A, map_add, map_mul, map_natCast]; ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
  rw [norm_smul, hcoeff]
  exact (mul_le_of_le_one_right (mul_nonneg hew (abs_nonneg _)) hproj).trans (mul_le_mul_of_nonneg_left hA hew)

private lemma analyticAt_tsum_exp_clm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ι → ℂ) (L : ι → (E →L[ℂ] ℂ)) (Q : ι → ℝ) {m₀ C₁ K₀ : ℝ} (hm₀ : 0 < m₀)
    (hv : ∀ m, ‖v m‖ ≤ K₀ * Real.exp (-2 * m₀ * Q m)) (hL : ∀ m, ‖L m‖ ≤ C₁ + Q m)
    (hsum : Summable fun m ↦ Real.exp (-m₀ * Q m)) :
    AnalyticAt ℂ (fun h : E ↦ ∑' m : ι, v m * Complex.exp (L m h)) 0 := by
  let pm (m : ι) (k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) ℂ :=
    (v m * ((k.factorial : ℂ)⁻¹)) •
      ((ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap fun _ ↦ L m)
  have hpm_norm (m : ι) (k : ℕ) :
      ‖pm m k‖ ≤ ‖v m‖ * ((m₀ * ‖L m‖) ^ k / (k.factorial : ℝ)) * m₀⁻¹ ^ k := by
    have h1 : ‖pm m k‖ ≤ ‖v m‖ * (k.factorial : ℝ)⁻¹ * ‖L m‖ ^ k := by
      rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
        (by positivity)
      rw [ContinuousMultilinearMap.norm_mkPiRing, norm_one, one_mul, Finset.prod_const, Finset.card_fin]
    refine h1.trans_eq ?_
    rw [mul_pow, div_eq_mul_inv, show ‖v m‖ * (m₀ ^ k * ‖L m‖ ^ k * (k.factorial : ℝ)⁻¹) * m₀⁻¹ ^ k =
        ‖v m‖ * (k.factorial : ℝ)⁻¹ * ‖L m‖ ^ k * (m₀ * m₀⁻¹) ^ k by rw [mul_pow]; ring,
      mul_inv_cancel₀ hm₀.ne', one_pow, mul_one]
  let g (p : ι × ℕ) : ℝ := ‖v p.1‖ * ((m₀ * ‖L p.1‖) ^ p.2 / (p.2.factorial : ℝ))
  have hg_sum : Summable g := by
    refine (summable_prod_of_nonneg (fun p ↦ by positivity)).2 ⟨fun m ↦
        (NormedSpace.expSeries_div_summable (m₀ * ‖L m‖)).mul_left ‖v m‖, ?_⟩
    have hsum_m (m : ι) : ∑' k : ℕ, g (m, k) = ‖v m‖ * Real.exp (m₀ * ‖L m‖) := by
      simp only [g, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp_rw [hsum_m]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (hsum.mul_left (K₀ * Real.exp (m₀ * C₁)))
    calc ‖v m‖ * Real.exp (m₀ * ‖L m‖)
        ≤ (K₀ * Real.exp (-2 * m₀ * Q m)) * Real.exp (m₀ * (C₁ + Q m)) :=
          mul_le_mul (hv m) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hL m) hm₀.le))
            (Real.exp_pos _).le ((norm_nonneg (v m)).trans (hv m))
      _ = K₀ * Real.exp (m₀ * C₁) * Real.exp (-m₀ * Q m) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc K₀, ← Real.exp_add]; congr 2; ring
  have hpm_prod_sum : Summable (fun p : ι × ℕ ↦ ‖pm p.1 p.2‖ * m₀ ^ p.2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦
      (mul_le_mul_of_nonneg_right (hpm_norm p.1 p.2) (pow_nonneg hm₀.le p.2)).trans_eq <| by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hm₀.ne', one_pow, mul_one]) hg_sum
  have hpm_norm_k_sum (k : ℕ) : Summable (fun m : ι ↦ ‖pm m k‖) :=
    ((hpm_prod_sum.comp_injective (Prod.mk_left_injective k)).mul_right (m₀ ^ k)⁻¹).congr
      fun m ↦ by simp [mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hm₀.ne')]
  have hpm_k_sum (k : ℕ) : Summable (fun m : ι ↦ pm m k) := (hpm_norm_k_sum k).of_norm
  let P : FormalMultilinearSeries ℂ E ℂ := fun k ↦ ∑' m : ι, pm m k
  let r₀ : NNReal := ⟨m₀, hm₀.le⟩
  have hP_sum : Summable (fun k : ℕ ↦ ‖P k‖ * (r₀ : ℝ) ^ k) := by
    have hswap : Summable (fun p : ℕ × ι ↦ ‖pm p.2 p.1‖ * m₀ ^ p.1) :=
      (Equiv.prodComm ι ℕ).symm.summable_iff.mpr hpm_prod_sum
    have hk := (summable_prod_of_nonneg (fun p : ℕ × ι ↦ by positivity)).1 hswap
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hk.2
    exact (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hpm_norm_k_sum k))
      (pow_nonneg hm₀.le k)).trans_eq tsum_mul_right.symm
  have hpow : HasFPowerSeriesOnBall (fun h : E ↦ ∑' m : ι, v m * Complex.exp (L m h)) P 0 r₀ := by
    refine ⟨P.le_radius_of_summable hP_sum, by exact_mod_cast hm₀, fun {h} hh ↦ ?_⟩
    have hh_lt : ‖h‖ < m₀ := by rw [Metric.mem_eball, edist_zero_right] at hh; exact_mod_cast hh
    have hprod_eval : Summable (fun p : ι × ℕ ↦ pm p.1 p.2 fun _ ↦ h) :=
      Summable.of_norm_bounded hpm_prod_sum fun p ↦ (ContinuousMultilinearMap.le_opNorm _ _).trans
        (by rw [Finset.prod_const, Finset.card_fin]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh_lt.le p.2) (norm_nonneg _))
    have h_inner (m : ι) : ∑' k : ℕ, pm m k (fun _ ↦ h) = v m * Complex.exp (L m h) := by
      have hterm_eval (k : ℕ) : pm m k (fun _ ↦ h) = v m * (L m h ^ k / (k.factorial : ℂ)) := by
        simp [pm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiRing_apply]; ring
      simp_rw [hterm_eval, tsum_mul_left]
      rw [Complex.exp_eq_exp_ℂ, congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) (L m h)]
    have h_outer (k : ℕ) : P k (fun _ ↦ h) = ∑' m : ι, pm m k (fun _ ↦ h) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E) ℂ (fun _ ↦ h)).map_tsum (hpm_k_sum k)
    have hcomm : ∑' k : ℕ, ∑' m : ι, pm m k (fun _ ↦ h) = ∑' m : ι, ∑' k : ℕ, pm m k (fun _ ↦ h) :=
      hprod_eval.tsum_comm' (fun m ↦ hprod_eval.comp_injective (Prod.mk_right_injective m))
        (fun k ↦ hprod_eval.comp_injective (Prod.mk_left_injective k))
    have hsum_k : Summable (fun k : ℕ ↦ P k (fun _ ↦ h)) := by
      simp_rw [h_outer]
      have hswap : Summable (fun p : ℕ × ι ↦ ‖pm p.2 p.1 (fun _ ↦ h)‖) :=
        (Equiv.prodComm ι ℕ).symm.summable_iff.mpr hprod_eval.norm
      have hk_norm := (summable_prod_of_nonneg (fun p : ℕ × ι ↦ norm_nonneg _)).1 hswap
      exact Summable.of_norm_bounded hk_norm.2 fun k ↦
        norm_tsum_le_tsum_norm (hprod_eval.comp_injective (Prod.mk_left_injective k)).norm
    rw [zero_add, show (∑' m : ι, v m * Complex.exp (L m h)) = ∑' k : ℕ, P k (fun _ ↦ h) by
      simp_rw [h_outer, hcomm, h_inner]]
    exact hsum_k.hasSum
  exact hpow.analyticAt

theorem rmClassicalTheta_periodMap_analyticAt_tau {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (r : ℕ) (a : F) (x : Fin 2 → F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        rmClassicalTheta e n hτ a ((r : ℂ) • rmPeriodMap hτ x)) τ₀ := by
  classical
  let m₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (τ₀ w).im) / 2
  have hm₀ : 0 < m₀ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hτ₀ w)
  have hτ₀_im (w : InfinitePlace F) : 2 * m₀ ≤ (τ₀ w).im ∧ (τ₀ w).im ≤ ‖τ₀‖ :=
    ⟨by have := Finset.inf'_le (fun v : InfinitePlace F ↦ (τ₀ v).im) (Finset.mem_univ w); dsimp [m₀]; linarith,
     (Complex.im_le_norm (τ₀ w)).trans (norm_le_pi_norm τ₀ w)⟩
  let c₀ (m : 𝓞 F) : ℂ := Real.pi * Complex.I *
    ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
      (2 * (realEmb w ((m : F) + a) : ℂ) * (r : ℂ) * (realEmb w (x 1) : ℂ))
  let term (τ : InfinitePlace F → ℂ) (m : 𝓞 F) : ℂ := Complex.exp (c₀ m + rmThetaTauLin e n r a x m τ)
  have hterm_eq : ∀ τ ∈ Metric.ball τ₀ m₀, ∀ m : 𝓞 F,
      rmThetaTerm e n (fun w ↦ UpperHalfPlane.ofComplex (τ w)) a
        ((r : ℂ) • rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) x) m = term τ m := by
    intro τ hτ m
    have him (w : InfinitePlace F) : 0 < (τ w).im := by
      have hdiff : |(τ w - τ₀ w).im| < m₀ := (Complex.abs_im_le_norm _).trans_lt
        ((norm_le_pi_norm (τ - τ₀) w).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hτ))
      linarith [(abs_lt.mp hdiff).1, (hτ₀_im w).1, show (τ w - τ₀ w).im = (τ w).im - (τ₀ w).im from rfl]
    simp only [rmThetaTerm, term, c₀, rmThetaTauLin, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, rmPeriodMap,
      LinearMap.coe_mk, AddHom.coe_mk, UpperHalfPlane.ofComplex_apply_of_im_pos (him _), UpperHalfPlane.coe_mk]
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  let b : F := a + (r : F) * x 0
  let Q (m : 𝓞 F) : ℝ := ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e * (realEmb w ((m : F) + b)) ^ 2
  let C₁ : ℝ := ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e * ((r : ℝ) * realEmb w (x 0)) ^ 2
  have hterm₀_bd (m : 𝓞 F) : ‖term τ₀ m‖ ≤ Real.exp (C₁ * ‖τ₀‖) * Real.exp (-2 * m₀ * Q m) := by
    rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hre : (c₀ m + rmThetaTauLin e n r a x m τ₀).re = ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
        (((r : ℝ) * realEmb w (x 0)) ^ 2 - (realEmb w ((m : F) + b)) ^ 2) * (τ₀ w).im := by
      have hc₀_re : (c₀ m).re = 0 := by
        rw [show c₀ m = ((Real.pi * ∑ w : InfinitePlace F, (n : ℝ) * realEmb w e *
            (2 * realEmb w ((m : F) + a) * (r : ℝ) * realEmb w (x 1)) : ℝ) : ℂ) * Complex.I by simp [c₀]; ring]
        simp
      simp only [Complex.add_re, hc₀_re, zero_add, rmThetaTauLin, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show Real.pi * Complex.I * ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((m : F) + a) : ℂ) ^ 2 +
            2 * (realEmb w ((m : F) + a) : ℂ) * (r : ℂ) * (realEmb w (x 0) : ℂ)) * τ₀ w =
            (((Real.pi * (n : ℝ) * realEmb w e * ((realEmb w ((m : F) + b)) ^ 2 -
              ((r : ℝ) * realEmb w (x 0)) ^ 2) : ℝ) : ℂ) * Complex.I) * τ₀ w by
          simp only [b, map_add, map_mul, map_natCast]; push_cast; ring]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre, show C₁ * ‖τ₀‖ + -2 * m₀ * Q m = ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
        (((r : ℝ) * realEmb w (x 0)) ^ 2 * ‖τ₀‖ - (realEmb w ((m : F) + b)) ^ 2 * (2 * m₀)) by
      simp only [C₁, Q, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hew : 0 ≤ Real.pi * (n : ℝ) * realEmb w e := mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)).le
    exact (le_of_eq (by ring)).trans <| mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (hτ₀_im w).2 (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hτ₀_im w).1 (sq_nonneg _))) hew
  have hsum_exp : Summable (fun m : 𝓞 F ↦ Real.exp (-m₀ * Q m)) := by
    let τc : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I * m₀, by simp [hm₀]⟩
    refine (Complex.reCLM.summable (summable_rmThetaTerm he hn τc b 0)).congr fun m ↦ ?_
    have hexp : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((m : F) + b) : ℂ) ^ 2 * (τc w : ℂ) +
          2 * (realEmb w ((m : F) + b) : ℂ) * (0 : RMComplexSpace F) w) = ((-m₀ * Q m : ℝ) : ℂ) := by
      simp only [τc, Pi.zero_apply, mul_zero, add_zero, Q, Finset.mul_sum]
      push_cast; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show Real.pi * Complex.I * (n * realEmb w e * ((realEmb w ((m : F) + b)) ^ 2 * (Complex.I * m₀))) =
          Real.pi * n * m₀ * realEmb w e * (realEmb w ((m : F) + b)) ^ 2 * (Complex.I ^ 2) by ring, Complex.I_sq]; ring
    change (rmThetaTerm e n τc b 0 m).re = Real.exp (-m₀ * Q m)
    rw [rmThetaTerm, hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hL_le (m : 𝓞 F) : ‖rmThetaTauLin e n r a x m‖ ≤ C₁ + Q m := by
    refine (norm_rmThetaTauLin_le he n r a x m).trans_eq ?_
    simp only [C₁, Q, b, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have han : AnalyticAt ℂ (fun τ ↦ ∑' m : 𝓞 F, term τ₀ m * Complex.exp (rmThetaTauLin e n r a x m (τ - τ₀))) τ₀ :=
    (analyticAt_tsum_exp_clm (term τ₀) (rmThetaTauLin e n r a x) Q hm₀ hterm₀_bd hL_le hsum_exp).comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self τ₀)
  refine han.congr ?_
  filter_upwards [Metric.ball_mem_nhds τ₀ hm₀] with τ hτ
  refine tsum_congr fun m ↦ ?_
  rw [hterm_eq τ hτ m]; simp [term, map_sub, ← Complex.exp_add]

theorem rmMultiplier_rmPeriodMap_const (e : F) (N : ℕ) (τ₁ τ₂ : HilbertHalfSpace F)
    (x : Fin 2 → F) :
    rmMultiplier e N τ₁ (rmPeriodMap τ₁ x) = rmMultiplier e N τ₂ (rmPeriodMap τ₂ x) := by
  simp only [rmMultiplier]; congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [(rmCoord_rmPeriodMap τ₁ x w).1, (rmCoord_rmPeriodMap τ₁ x w).2,
    (rmCoord_rmPeriodMap τ₂ x w).1, (rmCoord_rmPeriodMap τ₂ x w).2]

private noncomputable def rmLevelVec (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (s : RMLevelIndex P e N) : Fin 2 → F :=
  open Classical in
  ![if s.1 = 0 then 0 else rmThetaLift P e N s.1,
    if s.2 = 0 then 0 else rmDualLift1 P e N s.2]

private lemma rmLevelThetaCoord_scaled_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (hτ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (x : Fin 2 → F) :
    let y : Fin 2 → F := rmLevelVec P e (r * r * n) s
    (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ *
        rmLevelThetaCoord P e n r hτ s (rmPeriodMap hτ x) =
      (rmRescaledMult P e n r hτ (rmPeriodMap hτ y))⁻¹ *
        Complex.exp (∑ w : InfinitePlace F,
          ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) *
            Complex.I * (rmPeriodMap hτ x w + rmPeriodMap hτ y w / 2)) *
        rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • rmPeriodMap hτ (x + y)) := by
  classical
  let y : Fin 2 → F := rmLevelVec P e (r * r * n) s
  have hl_eq : rmLevelLift P e (r * r * n) hτ s = rmPeriodMap hτ y := rfl
  have hgauss_smul (u : RMComplexSpace F) :
      rmGaussFactor e n hτ ((r : ℂ) • u) = rmGaussFactor e (r * r * n) hτ u := by
    simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by push_cast; ring
  have hgauss_cancel :
      (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ *
        (Complex.exp (-(rmAutomorphyForm e (r * r * n) hτ (rmPeriodMap hτ y) (rmPeriodMap hτ x) +
          rmAutomorphyForm e (r * r * n) hτ (rmPeriodMap hτ y) (rmPeriodMap hτ y) / 2)) *
          rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x + rmPeriodMap hτ y)) =
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap hτ x w + rmPeriodMap hτ y w / 2)) := by
    rw [rmGaussFactor_add]
    have hnz : rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x) ≠ 0 := Complex.exp_ne_zero _
    rw [show ∀ a b : ℂ, (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ *
        (a * (b * rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))) = a * b from
      fun _ _ ↦ by field_simp [hnz], ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((hτ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ w).im_pos.ne'
    have hconj : rmPeriodMap hτ y w - starRingEnd ℂ (rmPeriodMap hτ y w) =
        (realEmb w (y 0) : ℂ) * (2 * Complex.I * ((hτ w).im : ℂ)) := by
      have htau : (hτ w : ℂ) = (hτ w).re + Complex.I * (hτ w).im := by
        rw [← Complex.re_add_im (hτ w)]; simp [mul_comm Complex.I]
      simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, htau, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]; ring
    rw [show -(↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) * starRingEnd ℂ (rmPeriodMap hτ y w) *
            rmPeriodMap hτ x w + ↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) *
            starRingEnd ℂ (rmPeriodMap hτ y w) * rmPeriodMap hτ y w / 2) +
          ↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) *
            (rmPeriodMap hτ y w * rmPeriodMap hτ x w + rmPeriodMap hτ y w ^ 2 / 2) =
        ↑(Real.pi * ↑(r * r * n) * realEmb w e / (hτ w).im) *
          ((rmPeriodMap hτ y w - starRingEnd ℂ (rmPeriodMap hτ y w)) *
            (rmPeriodMap hτ x w + rmPeriodMap hτ y w / 2)) by ring, hconj]
    push_cast; field_simp [him]
  simp only [rmLevelThetaCoord, hl_eq, Pi.smul_apply, smul_eq_mul, thetaShift_apply_apply,
    rmLagTheta0, rmThetaCoord, hgauss_smul, map_add]
  rw [show (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ * ((rmRescaledMult P e n r hτ (rmPeriodMap hτ y))⁻¹ *
        (Complex.exp _ * (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x + rmPeriodMap hτ y) *
          rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • (rmPeriodMap hτ x + rmPeriodMap hτ y))))) =
      (rmRescaledMult P e n r hτ (rmPeriodMap hτ y))⁻¹ * ((rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ *
        (Complex.exp _ * rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x + rmPeriodMap hτ y))) *
        rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • (rmPeriodMap hτ x + rmPeriodMap hτ y)) by ring,
    hgauss_cancel]

theorem rmLevelThetaCoord_scaled_analyticAt_tau (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0)
    (s : RMLevelIndex P e (r * r * n)) (x : Fin 2 → F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ *
          rmLevelThetaCoord P e n r hτ s (rmPeriodMap hτ x)) τ₀ := by
  let y := rmLevelVec P e (r * r * n) s
  let hτ₀' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ₀ w)
  let c_mult : ℂ := (rmRescaledMult P e n r hτ₀' (rmPeriodMap hτ₀' y))⁻¹
  have hmult_eq (τ : InfinitePlace F → ℂ) :
      (rmRescaledMult P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w))
        (rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) y))⁻¹ = c_mult := by
    simp only [c_mult, rmRescaledMult]; rw [rmMultiplier_rmPeriodMap_const e (r * r * n) _ hτ₀' y]
  rw [show (fun τ : InfinitePlace F → ℂ ↦
      let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
      (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ x))⁻¹ * rmLevelThetaCoord P e n r hτ s (rmPeriodMap hτ x)) =
      fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        c_mult * Complex.exp (∑ w : InfinitePlace F,
            ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) *
              Complex.I * (rmPeriodMap hτ x w + rmPeriodMap hτ y w / 2)) *
          rmClassicalTheta e n hτ (rmThetaLift P e n 0) ((r : ℂ) • rmPeriodMap hτ (x + y)) from
      funext fun τ ↦ (rmLevelThetaCoord_scaled_eq P e n r _ s x).trans (by dsimp; rw [hmult_eq τ])]
  have han_exp : AnalyticAt ℂ (fun τ : InfinitePlace F → ℂ ↦
      let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
      Complex.exp (∑ w : InfinitePlace F,
        ((2 * Real.pi * ((r * r * n : ℕ) : ℝ) * realEmb w e * realEmb w (y 0) : ℝ) : ℂ) *
          Complex.I * (rmPeriodMap hτ x w + rmPeriodMap hτ y w / 2))) τ₀ :=
    AnalyticAt.cexp (Finset.analyticAt_fun_sum _ fun w _ ↦ analyticAt_const.mul
      ((((ContinuousLinearMap.proj (R := ℂ) w).analyticAt _).comp (rmPeriodMap_ofHalfSpace_analyticAt x hτ₀)).add
        ((((ContinuousLinearMap.proj (R := ℂ) w).analyticAt _).comp
          (rmPeriodMap_ofHalfSpace_analyticAt y hτ₀)).div analyticAt_const two_ne_zero)))
  exact (analyticAt_const.mul han_exp).mul
    (rmClassicalTheta_periodMap_analyticAt_tau he.2.1 hn r (rmThetaLift P e n 0) (x + y) hτ₀)

theorem rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (M : ℕ)
    (ω : RMLevelIndex P e M) (s : RMLevelIndex P e (r * r * n))
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        (rmGaussFactor e (r * r * n) hτ (rmLevelLift P e M hτ ω))⁻¹ *
          rmLevelThetaCoord P e n r hτ s (rmLevelLift P e M hτ ω)) τ₀ :=
  rmLevelThetaCoord_scaled_analyticAt_tau P he hn s (rmLevelVec P e M ω) hτ₀

end Lib.HilbertModularForms.Geometry.Engine
