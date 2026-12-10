module

public import Lib.HilbertModularForms.Analytic.FourierTorus
public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitBalance
import Lib.HilbertModularForms.Eisenstein.Analytic.XiHolomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Holomorphy, cusp decay, and zeroth Fourier coefficient of `partialEisNonconstCont` at `s = 0`

Uses `exists_summable_bound_archFourierCont_zero` and `xiContinued_at_zero_{pos,neg}` to prove
`isHolomorphic_partialEisNonconstCont_zero` and `partialEisNonconstCont_zero_fourierCoeff`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem archFourierCont_zero_eq {k : ℤ} (hk : 1 ≤ k) {u t : F} (hu : u ≠ 0) (ht : t ≠ 0) :
    ∃ c : ℂ, ∀ z : HilbertHalfSpace F, archFourierCont k 0 u t z = c * eF (u * t) z := by
  by_cases hpos : NumberField.IsTotallyPositive (u * t)
  · refine ⟨∏ w : InfinitePlace F, (if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k) *
        (-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ) *
        ((|realEmb w t| : ℝ) : ℂ) ^ (k - 1), fun z ↦ ?_⟩
    have hxi : ∀ w : InfinitePlace F, xiContinued k 0 (realEmb w u * (z w).im) (realEmb w t) =
        ((if 0 < realEmb w u then (1 : ℂ) else (-1 : ℂ) ^ k) *
          (-2 * (Real.pi : ℂ) * Complex.I) ^ k / Complex.Gamma (k : ℂ) *
          ((|realEmb w t| : ℝ) : ℂ) ^ (k - 1)) *
        Complex.exp (-2 * (Real.pi : ℂ) * ((realEmb w (u * t) * (z w).im : ℝ) : ℂ)) := fun w ↦ by
      have hut_w := NumberField.isTotallyPositive_iff.mp hpos w (NumberField.IsTotallyReal.isReal w)
      have hy_ne : realEmb w u * (z w).im ≠ 0 :=
        mul_ne_zero (mt (fun h ↦ (realEmb w).injective (by simpa using h)) hu) (z w).im_pos.ne'
      have hyt : 0 < (realEmb w u * (z w).im) * realEmb w t := by
        rw [mul_right_comm, ← map_mul]; exact mul_pos hut_w (z w).im_pos
      rw [xiContinued_at_zero_pos hk hy_ne hyt]
      simp only [mul_pos_iff_of_pos_right (z w).im_pos,
        show |realEmb w u * (z w).im * realEmb w t| = realEmb w (u * t) * (z w).im by
          rw [abs_of_pos hyt, mul_right_comm, map_mul]]
    simp only [archFourierCont, hxi, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [mul_assoc, ← Complex.exp_add]; congr 1; unfold eF; congr 1
    simp only [Complex.ofReal_mul]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hz : (z w : ℂ) = ((z w).re : ℂ) + ((z w).im : ℂ) * Complex.I := by
      rw [← Complex.re_add_im (z w : ℂ)]; rfl
    rw [hz]
    linear_combination -2 * (Real.pi : ℂ) * (realEmb w (u * t) : ℂ) * ((z w).im : ℂ) * Complex.I_sq
  · refine ⟨0, fun z ↦ ?_⟩
    obtain ⟨w₀, _, hw₀⟩ := (NumberField.not_isTotallyPositive_iff_exists_lt_zero (mul_ne_zero hu ht)).mp hpos
    have hy_ne : realEmb w₀ u * (z w₀).im ≠ 0 :=
      mul_ne_zero (mt (fun h ↦ (realEmb w₀).injective (by simpa using h)) hu) (z w₀).im_pos.ne'
    have hyt : (realEmb w₀ u * (z w₀).im) * realEmb w₀ t < 0 := by
      rw [mul_right_comm, ← map_mul]; exact mul_neg_of_neg_of_pos hw₀ (z w₀).im_pos
    simp only [archFourierCont, zero_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ w₀) (xiContinued_at_zero_neg hk hy_ne hyt), zero_mul]

omit [NumberField.IsTotallyReal F] in
private theorem norm_fderiv_le_of_bound_on_halfSpace {g : (InfinitePlace F → ℂ) → ℂ}
    {U : Set (InfinitePlace F → ℂ)} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {ζ : InfinitePlace F → ℂ} (hζ : ζ ∈ U) {r M : ℝ} (hr : 0 < r)
    (hclosed : ∀ w : InfinitePlace F, ∀ c ∈ Metric.closedBall (ζ w) r, Function.update ζ w c ∈ U)
    (hbd : ∀ w : InfinitePlace F, ∀ c ∈ Metric.sphere (ζ w) r, ‖g (Function.update ζ w c)‖ ≤ M) :
    ‖fderiv ℂ g ζ‖ ≤ (Fintype.card (InfinitePlace F) : ℝ) * (M / r) := by
  classical
  have hgζ : DifferentiableAt ℂ g ζ := hg.differentiableAt (hU.mem_nhds hζ)
  have hM0 : 0 ≤ M := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact (norm_nonneg _).trans (hbd w₀ (ζ w₀ + (r : ℂ)) (by simp [mem_sphere_iff_norm, abs_of_pos hr]))
  have hcoord : ∀ w : InfinitePlace F, ‖fderiv ℂ g ζ (Pi.single w (1 : ℂ))‖ ≤ M / r := fun w ↦ by
    let line : ℂ → InfinitePlace F → ℂ := fun c ↦ ζ + (c - ζ w) • Pi.single w (1 : ℂ)
    have hline_eq : ∀ c, line c = Function.update ζ w c := fun c ↦ by
      ext v; by_cases hv : v = w <;> simp [line, hv]
    have hline_val : line (ζ w) = ζ := by simp [line]
    have hline_at : HasDerivAt line (Pi.single w (1 : ℂ)) (ζ w) := by
      have hd : HasDerivAt (fun c : ℂ ↦ (c - ζ w) • (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ))
          (Pi.single w (1 : ℂ)) (ζ w) := by
        simpa using ((hasDerivAt_id (ζ w)).sub_const (ζ w)).smul_const
          (Pi.single w (1 : ℂ) : InfinitePlace F → ℂ)
      simpa [line] using hd.const_add ζ
    have hg_at : HasFDerivAt g (fderiv ℂ g ζ) (line (ζ w)) := by rw [hline_val]; exact hgζ.hasFDerivAt
    have hderiv : deriv (g ∘ line) (ζ w) = fderiv ℂ g ζ (Pi.single w (1 : ℂ)) :=
      (hg_at.comp_hasDerivAt (ζ w) hline_at).deriv
    rw [← hderiv, ← Complex.cderiv_eq_deriv (hU.preimage (by fun_prop))
      (hg.comp (by fun_prop : Differentiable ℂ line).differentiableOn fun _ hc ↦ hc) hr
      (fun c hc ↦ show line c ∈ U from hline_eq c ▸ hclosed w c hc)]
    exact Complex.norm_cderiv_le hr fun c hc ↦ by
      simp only [Function.comp_apply, hline_eq]; exact hbd w c hc
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_eq : v = ∑ w : InfinitePlace F, v w • Pi.single w (1 : ℂ) := by
    ext w; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖fderiv ℂ g ζ v‖
      = ‖∑ w : InfinitePlace F, v w • fderiv ℂ g ζ (Pi.single w (1 : ℂ))‖ := by
        conv_lhs => rw [hv_eq]; rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ w : InfinitePlace F, ‖v w • fderiv ℂ g ζ (Pi.single w (1 : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _w : InfinitePlace F, ‖v‖ * (M / r) := Finset.sum_le_sum fun w _ ↦ by
        rw [norm_smul]; exact mul_le_mul (norm_le_pi_norm v w) (hcoord w) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card (InfinitePlace F) : ℝ) * (M / r) * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [NumberField.IsTotallyReal F] in
private theorem isHolomorphic_tsum_of_exists_bound {ι : Type*}
    (f : ι → HilbertHalfSpace F → ℂ) (hf : ∀ i, IsHolomorphic (f i))
    (hbd : ∀ y₀ : ℝ, 0 < y₀ → ∃ M : ι → ℝ, Summable M ∧
      ∀ (z : HilbertHalfSpace F) (i : ι), (∀ w, y₀ ≤ (z w).im) → ‖f i z‖ ≤ M i) :
    IsHolomorphic (fun z ↦ ∑' i, f i z) := by
  classical
  let g : ι → (InfinitePlace F → ℂ) → ℂ := fun i ζ ↦ f i fun w ↦ UpperHalfPlane.ofComplex (ζ w)
  intro ζ₀ hζ₀
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ (ζ₀ w).im
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hζ₀ w
  let y₀ : ℝ := m / 4; let r : ℝ := m / 3
  have hy₀ : 0 < y₀ := by positivity
  have hr : 0 < r := by positivity
  obtain ⟨M, hM, hMb⟩ := hbd y₀ hy₀
  let u : ι → ℝ := fun i ↦ |M i|; have hu : Summable u := hM.abs
  let U : Set (InfinitePlace F → ℂ) := {ζ | ∀ w, y₀ < (ζ w).im}
  have hU_open : IsOpen U := (show U = ⋂ w : InfinitePlace F, (fun ζ : InfinitePlace F → ℂ ↦
    (ζ w).im) ⁻¹' Set.Ioi y₀ by ext ζ; simp [U]) ▸ isOpen_iInter_of_finite fun w ↦
    isOpen_Ioi.preimage (Complex.continuous_im.comp (continuous_apply w))
  have hU_sub : U ⊆ halfSpaceSet F := fun ζ hζ w ↦ hy₀.trans (hζ w)
  have hU_bd : ∀ ζ ∈ U, ∀ i, ‖g i ζ‖ ≤ u i := fun ζ hζ i ↦ (hMb _ i fun w ↦ by
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos (hU_sub hζ w)]; exact (hζ w).le).trans (le_abs_self _)
  have hball_sub : Metric.ball ζ₀ r ⊆ U := fun ζ hζ w ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have hdist : |(ζ w).im - (ζ₀ w).im| < r :=
      (Complex.abs_im_le_norm (ζ w - ζ₀ w)).trans_lt ((norm_le_pi_norm (ζ - ζ₀) w).trans_lt hζ)
    have hm_w : m ≤ (ζ₀ w).im := Finset.inf'_le _ (Finset.mem_univ w)
    dsimp only [y₀, r] at *; linarith [abs_lt.mp hdist]
  have hclosed_upd : ∀ ζ ∈ Metric.ball ζ₀ r, ∀ w : InfinitePlace F,
      ∀ c ∈ Metric.closedBall (ζ w) r, Function.update ζ w c ∈ U := fun ζ hζ w c hc v ↦ by
    by_cases hv : v = w
    · subst hv; simp only [Function.update_self]
      rw [Metric.mem_closedBall, dist_eq_norm] at hc; rw [Metric.mem_ball, dist_eq_norm] at hζ
      have hc1 : |c.im - (ζ v).im| ≤ r := (Complex.abs_im_le_norm (c - ζ v)).trans hc
      have hc2 : |(ζ v).im - (ζ₀ v).im| < r :=
        (Complex.abs_im_le_norm (ζ v - ζ₀ v)).trans_lt ((norm_le_pi_norm (ζ - ζ₀) v).trans_lt hζ)
      have hm_v : m ≤ (ζ₀ v).im := Finset.inf'_le _ (Finset.mem_univ v)
      dsimp only [y₀, r] at *; linarith [abs_le.mp hc1, abs_lt.mp hc2]
    · simp only [Function.update_of_ne hv]; exact hball_sub hζ v
  let C : ℝ := (Fintype.card (InfinitePlace F) : ℝ) / r
  have hfderiv_bd : ∀ ζ ∈ Metric.ball ζ₀ r, ∀ i, ‖fderiv ℂ (g i) ζ‖ ≤ C * u i := fun ζ hζ i ↦
    (norm_fderiv_le_of_bound_on_halfSpace hU_open ((hf i).mono hU_sub) (hball_sub hζ) hr
      (hclosed_upd ζ hζ) fun w c hc ↦ hU_bd (Function.update ζ w c)
        (hclosed_upd ζ hζ w c (Metric.sphere_subset_closedBall hc)) i).trans_eq (by dsimp [C]; ring)
  have hsum_L : Summable fun i ↦ fderiv ℂ (g i) ζ₀ :=
    Summable.of_norm_bounded (hu.mul_left C) fun i ↦ hfderiv_bd ζ₀ (Metric.mem_ball_self hr) i
  let L : (InfinitePlace F → ℂ) →L[ℂ] ℂ := ∑' i, fderiv ℂ (g i) ζ₀
  have hhas : HasFDerivAt (fun ζ ↦ ∑' i, g i ζ) L ζ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let v : ι → ℝ := fun i ↦ 2 * C * u i; have hv : Summable v := hu.mul_left (2 * C)
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hv.hasSum (ε / 2) (half_pos hε)
    have hs_tail : ∑' i, (if i ∈ s then 0 else v i) ≤ ε / 2 := by
      have hfin : Summable fun i ↦ if i ∈ s then v i else 0 :=
        summable_of_ne_finset_zero (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
      have htail : Summable fun i ↦ if i ∈ s then 0 else v i :=
        hv.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ by
          by_cases hi : i ∈ s <;> [ (simp [hi]; positivity); simp [hi] ]
      have hsplit : (∑' i, if i ∈ s then v i else 0) + ∑' i, (if i ∈ s then 0 else v i) =
          ∑' i, v i := by rw [← hfin.tsum_add htail]; exact tsum_congr fun i ↦ by split_ifs <;> simp
      have hsum_s : (∑' i, if i ∈ s then v i else 0) = ∑ i ∈ s, v i := by
        rw [tsum_eq_sum (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
      have hdist := hs s le_rfl; rw [Real.dist_eq] at hdist; linarith [abs_lt.mp hdist]
    have hfin_has : HasFDerivAt (fun ζ ↦ ∑ i ∈ s, g i ζ) (∑ i ∈ s, fderiv ℂ (g i) ζ₀) ζ₀ :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((hf i).differentiableAt (isOpen_halfSpaceSet.mem_nhds hζ₀)).hasFDerivAt
    have hfin_o := Asymptotics.isLittleO_iff.mp
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfin_has) (half_pos hε)
    have hball_nhds : ∀ᶠ h in 𝓝 (0 : InfinitePlace F → ℂ), ζ₀ + h ∈ Metric.ball ζ₀ r :=
      Metric.eventually_nhds_iff.mpr ⟨r, hr, fun h hh ↦ by
        simpa [Metric.mem_ball, dist_zero_right, dist_eq_norm] using hh⟩
    filter_upwards [hfin_o, hball_nhds] with h hh_fin hh_ball
    have hsum_z : Summable fun i ↦ g i (ζ₀ + h) :=
      Summable.of_norm_bounded hu fun i ↦ hU_bd (ζ₀ + h) (hball_sub hh_ball) i
    have hsum_z0 : Summable fun i ↦ g i ζ₀ :=
      Summable.of_norm_bounded hu fun i ↦ hU_bd ζ₀ (hball_sub (Metric.mem_ball_self hr)) i
    have hsum_Lh : Summable fun i ↦ fderiv ℂ (g i) ζ₀ h :=
      Summable.of_norm_bounded ((hu.mul_left C).mul_right ‖h‖) fun i ↦ (ContinuousLinearMap.le_opNorm _ h).trans
        (mul_le_mul_of_nonneg_right (hfderiv_bd ζ₀ (Metric.mem_ball_self hr) i) (norm_nonneg _))
    let rem : ι → ℂ := fun i ↦ g i (ζ₀ + h) - g i ζ₀ - fderiv ℂ (g i) ζ₀ h
    have hrem_eq : (∑' i, g i (ζ₀ + h)) - (∑' i, g i ζ₀) - L h = ∑' i, rem i := by
      rw [show L h = ∑' i, fderiv ℂ (g i) ζ₀ h from (ContinuousLinearMap.apply ℂ ℂ h).map_tsum hsum_L,
        ← hsum_z.tsum_sub hsum_z0, ← (hsum_z.sub hsum_z0).tsum_sub hsum_Lh]
    have hrem_bd : ∀ i, ‖rem i‖ ≤ v i * ‖h‖ := fun i ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := g i) (C := v i)
        (fun ζ hζ ↦ (hf i).differentiableAt (isOpen_halfSpaceSet.mem_nhds (hU_sub (hball_sub hζ))))
        (fun ζ hζ ↦ (norm_sub_le _ _).trans <| by
          have h1 := hfderiv_bd ζ hζ i; have h2 := hfderiv_bd ζ₀ (Metric.mem_ball_self hr) i
          dsimp [v]; linarith)
        (convex_ball ζ₀ r) (Metric.mem_ball_self hr) hh_ball
      simpa only [rem, add_sub_cancel_left] using hmvt
    have hrem_fin : Summable fun i ↦ if i ∈ s then rem i else 0 :=
      summable_of_ne_finset_zero (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hrem_tail : Summable fun i ↦ if i ∈ s then 0 else rem i :=
      Summable.of_norm_bounded (hv.mul_right ‖h‖) fun i ↦ by
        by_cases hi : i ∈ s <;> [ (simp [hi]; positivity); (simp [hi]; exact hrem_bd i) ]
    have hsplit_rem : ∑' i, rem i =
        (∑' i, if i ∈ s then rem i else 0) + ∑' i, (if i ∈ s then 0 else rem i) := by
      rw [← hrem_fin.tsum_add hrem_tail]; exact tsum_congr fun i ↦ by split_ifs <;> simp
    have hfin_sum_eq : (∑' i, if i ∈ s then rem i else 0) =
        ∑ i ∈ s, g i (ζ₀ + h) - ∑ i ∈ s, g i ζ₀ - (∑ i ∈ s, fderiv ℂ (g i) ζ₀) h := by
      rw [tsum_eq_sum (s := s) fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      simp [rem, sum_apply]
    have htail_norm : ‖∑' i, (if i ∈ s then 0 else rem i)‖ ≤ (ε / 2) * ‖h‖ := by
      refine (norm_tsum_le_tsum_norm hrem_tail.norm).trans ?_
      have htail_nn : Summable fun i ↦ (if i ∈ s then 0 else v i) * ‖h‖ :=
        (hv.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ by
          by_cases hi : i ∈ s <;> [ (simp [hi]; positivity); simp [hi] ]).mul_right ‖h‖
      have hle_sum := Summable.tsum_le_tsum (fun i ↦ by
        by_cases hi : i ∈ s <;> [simp [hi]; (simp only [hi, ↓reduceIte]; exact hrem_bd i)])
        hrem_tail.norm htail_nn
      rw [tsum_mul_right] at hle_sum; exact hle_sum.trans (mul_le_mul_of_nonneg_right hs_tail (norm_nonneg h))
    rw [hrem_eq, hsplit_rem, hfin_sum_eq]
    exact (norm_add_le _ _).trans (by linarith [hh_fin, htail_norm])
  exact hhas.differentiableAt.differentiableWithinAt

private def partialEisZeroTerm (k : ℤ) (U : Subgroup (𝓞 F)ˣ)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    (p : Quotient (letI := diagUnitActionF U; MulAction.orbitRel U F) ×
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)})
    (z : HilbertHalfSpace F) : ℂ :=
  letI : MulAction U F := diagUnitActionF U
  open Classical in
  if (Quotient.out p.1 ≠ 0 ∧ Quotient.out p.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)) ∧ p.2.1 ≠ 0 then
    archFourierCont k 0 (Quotient.out p.1) p.2.1 z *
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (p.2.1 * v₀) : ℚ) : ℂ))
  else 0

private lemma norm_partialEisZeroTerm_le {k : ℤ} (U : Subgroup (𝓞 F)ˣ)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    {M : Quotient (letI := diagUnitActionF U; MulAction.orbitRel U F) ×
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)} → ℝ}
    {c y₀ : ℝ} (hc : 0 < c)
    (hbd : ∀ (z : HilbertHalfSpace F) (q : Quotient (letI := diagUnitActionF U; MulAction.orbitRel U F))
        (t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}),
        (∀ w, y₀ ≤ (z w).im) →
        (Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)) →
        t.1 ≠ 0 → ‖archFourierCont k 0 (Quotient.out q) t.1 z‖ ≤
          M (q, t) * Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^
            ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)))
    {z : HilbertHalfSpace F} (hz : ∀ w, y₀ ≤ (z w).im)
    (p : Quotient (letI := diagUnitActionF U; MulAction.orbitRel U F) ×
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}) :
    ‖partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z‖ ≤
      |M p| * Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^
        ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)) ∧
    ‖partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z‖ ≤ |M p| := by
  classical
  rcases p with ⟨q, t⟩
  set E := Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹))
  have h1 : ‖partialEisZeroTerm k U L₁ L₂ u₀ v₀ (q, t) z‖ ≤ |M (q, t)| * E := by
    dsimp [partialEisZeroTerm]; split_ifs with hp
    · have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I *
          ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ))‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ) =
            ((2 * Real.pi * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp_norm, mul_one]
      exact (hbd z q t hz hp.1 hp.2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self (M (q, t))) (Real.exp_pos _).le)
    · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  exact ⟨h1, h1.trans (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (Real.rpow_nonneg (Finset.prod_nonneg fun w _ ↦ (z w).im_pos.le) _))))⟩

private theorem partialEisNonconstCont_zero_eq_tsum {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) :
    partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0 =
      (idealCovolume L₂ : ℂ)⁻¹ * ∑' p, partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z := by
  let _ : MulAction U F := diagUnitActionF U; classical
  let y₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ (z w).im
  have hy₀ : 0 < y₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
  obtain ⟨M, hM, c, hc, hbd⟩ := exists_summable_bound_archFourierCont_zero hk hU hUk hU1 (L₂ := L₂) hy₀
  have hsum : Summable fun p ↦ partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z :=
    Summable.of_norm_bounded hM.abs fun p ↦
      (norm_partialEisZeroTerm_le U L₁ L₂ u₀ v₀ hc hbd (fun w ↦ Finset.inf'_le _ (Finset.mem_univ w)) p).2
  rw [partialEisNonconstCont]; congr 1
  rw [hsum.tsum_prod' fun q ↦ hsum.comp_injective fun t₁ t₂ h ↦ (Prod.ext_iff.mp h).2]
  refine tsum_congr fun q ↦ ?_; split_ifs with hq
  · exact tsum_congr fun t ↦ by dsimp [partialEisZeroTerm]; split_ifs with ht <;> simp_all
  · rw [eq_comm, tsum_congr (fun t ↦ show partialEisZeroTerm k U L₁ L₂ u₀ v₀ (q, t) z = 0 by
      simp [partialEisZeroTerm, hq]), tsum_zero]

theorem isHolomorphic_partialEisNonconstCont_zero {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    IsHolomorphic (fun z ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0) ∧
      Tendsto (fun z ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0) atImInfty (𝓝 0) := by
  let _ := hU2
  have hfun : (fun z ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0) =
      (idealCovolume L₂ : ℂ)⁻¹ • fun z ↦ ∑' p, partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z :=
    funext fun z ↦ partialEisNonconstCont_zero_eq_tsum hk hU hUk hU1 z
  constructor
  · rw [hfun]
    refine IsHolomorphic.smul _ (isHolomorphic_tsum_of_exists_bound _ (fun p ↦ ?_) (fun y₀ hy₀ ↦ ?_))
    · classical
      unfold partialEisZeroTerm; split_ifs with hp
      · obtain ⟨c, hc⟩ := archFourierCont_zero_eq hk hp.1.1 hp.2
        rw [show (fun z ↦ archFourierCont k 0 (Quotient.out p.1) p.2.1 z * Complex.exp (2 * Real.pi *
            Complex.I * ((Algebra.trace ℚ F (p.2.1 * v₀) : ℚ) : ℂ))) = (c * Complex.exp (2 * Real.pi *
            Complex.I * ((Algebra.trace ℚ F (p.2.1 * v₀) : ℚ) : ℂ))) • eF (Quotient.out p.1 * p.2.1) by
          ext z; simp only [Pi.smul_apply, smul_eq_mul, hc z]; ring]
        exact (isHolomorphic_eF _).smul _
      · exact isHolomorphic_zero
    · obtain ⟨M, hM, c, hc, hbd⟩ := exists_summable_bound_archFourierCont_zero hk hU hUk hU1 (L₂ := L₂) hy₀
      exact ⟨fun p ↦ |M p|, hM.abs, fun z p hz ↦ (norm_partialEisZeroTerm_le U L₁ L₂ u₀ v₀ hc hbd hz p).2⟩
  · obtain ⟨M, hM, c, hc, hbd⟩ := exists_summable_bound_archFourierCont_zero hk hU hUk hU1 (L₂ := L₂) zero_lt_one
    let S : ℝ := ‖(idealCovolume L₂ : ℂ)⁻¹‖ * ∑' p, |M p|
    have hcoord : ∀ w : InfinitePlace F, Tendsto (fun z : HilbertHalfSpace F ↦ (z w).im) atImInfty atTop :=
      Filter.tendsto_pi.mp (Filter.tendsto_comap : Tendsto (fun z : HilbertHalfSpace F ↦
        fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))
    have hev1 : ∀ᶠ z in atImInfty, ∀ w : InfinitePlace F, (1 : ℝ) ≤ (z w).im :=
      Filter.eventually_all.mpr fun w ↦ (hcoord w).eventually_ge_atTop 1
    have hprod_atTop : Tendsto (fun z : HilbertHalfSpace F ↦ ∏ w : InfinitePlace F, (z w).im) atImInfty atTop := by
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
      refine Filter.tendsto_atTop_mono' atImInfty ?_ (hcoord w₀)
      filter_upwards [hev1] with z hz
      rw [← Finset.mul_prod_erase Finset.univ (fun w ↦ (z w).im) (Finset.mem_univ w₀)]
      exact le_mul_of_one_le_right (z w₀).im_pos.le
        (by simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun w _ ↦ hz w)
    have hexp_zero : Tendsto (fun z : HilbertHalfSpace F ↦
        S * Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹)))
        atImInfty (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (((tendsto_rpow_atTop (inv_pos.mpr
        (Nat.cast_pos.mpr Fintype.card_pos))).comp hprod_atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hc))).const_mul S
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_zero
    filter_upwards [hev1] with z hz
    rw [congrFun hfun z, Pi.smul_apply, smul_eq_mul, norm_mul]
    set E := Real.exp (-c * (∏ w : InfinitePlace F, (z w).im) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹))
    have hbd_E : ∀ p, ‖partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z‖ ≤ |M p| * E := fun p ↦
      (norm_partialEisZeroTerm_le U L₁ L₂ u₀ v₀ hc hbd hz p).1
    have hsum_term : Summable fun p ↦ ‖partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_E (hM.abs.mul_right E)
    have htsum_le : ‖∑' p, partialEisZeroTerm k U L₁ L₂ u₀ v₀ p z‖ ≤ (∑' p, |M p|) * E :=
      (norm_tsum_le_tsum_norm hsum_term).trans <| by
        rw [← tsum_mul_right]; exact Summable.tsum_le_tsum hbd_E hsum_term (hM.abs.mul_right E)
    exact (mul_le_mul_of_nonneg_left htsum_le (norm_nonneg _)).trans_eq (by ring)

theorem partialEisNonconstCont_zero_fourierCoeff {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hper : IsPeriodic I (fun z ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0)) :
    fourierCoeff I (fun z ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0) 0 = 0 := by
  obtain ⟨hhol, ht⟩ := isHolomorphic_partialEisNonconstCont_zero hk hU hUk hU1 hU2
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨S, hS, hSε⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp ht ε hε)
  obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
  choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
  let y : InfinitePlace F → ℝ := fun _ ↦ max 1 (Finset.univ.sup' Finset.univ_nonempty m)
  have hy : ∀ w, 0 < y w := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [fourierCoeff_eq_integral_shift hhol hper (Submodule.zero_mem _) y hy]
  simp_rw [show ∀ t, eF (0 : F) (realLinCombAt I y hy t) = 1 from fun t ↦ by simp [eF], inv_one, mul_one]
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    fun t _ ↦ (by simpa using hSε (hTS fun w _ ↦ hm w _ (by
      simp only [realLinCombAt_im, y]; exact (Finset.le_sup' m (Finset.mem_univ w)).trans (le_max_right _ _))) :
      ‖partialEisNonconstCont k U L₁ L₂ u₀ v₀ (realLinCombAt I y hy t) 0‖ < ε).le
  rw [Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle; linarith

end Lib.HilbertModularForms