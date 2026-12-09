module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeries
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounds
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareConvergence
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareHolomorphy
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Henselian.Basic

/-!
# Holomorphy of Hilbert Poincaré Series (`PoincareSeriesHolomorphy`)

Proves `isHolomorphic_poincareSeries_and_rem`: multivariable Weierstrass holomorphy of
`poincareFiber`, `poincareRem`, and `poincareSeries` on `ℍ^F`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareSeriesHolomorphy

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Holomorphy of each fiber `poincareFiber`, of `poincareRem`, and of `poincareSeries` on `ℍ^F`. -/
theorem isHolomorphic_poincareSeries_and_rem (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν) :
    IsHolomorphic (poincareRem E k hk ν hνL) ∧ IsHolomorphic (poincareSeries E k hk ν hνL) := by
  have hfib_hol (q : Quotient (rightCosetSetoid (cuspStab Γ))) :
      IsHolomorphic (poincareFiber E k hk ν hνL q) := by
    intro x₀ hx₀
    let z₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (x₀ w)
    have hz₀_coe : (fun w ↦ (z₀ w : ℂ)) = x₀ := funext fun w ↦ by
      simp [z₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hx₀ w)]
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z₀ w).im_pos
    let r : ℝ := m₀ / 4
    have hr_pos : 0 < r := by positivity
    let γ := (fiberRep q).1
    have hball_sub : ball x₀ (2 * r) ⊆ halfSpaceSet F := fun x hx w ↦ by
      have hdist : ‖x w - x₀ w‖ < 2 * r := by
        simpa [dist_eq_norm] using (dist_le_pi_dist x x₀ w).trans_lt (mem_ball.mp hx)
      have him_diff : |(x w).im - (x₀ w).im| ≤ ‖x w - x₀ w‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (x w - x₀ w)
      have hge : m₀ ≤ (x₀ w).im := by
        have := congrFun hz₀_coe w
        rw [show (x₀ w).im = (z₀ w).im from congrArg Complex.im this.symm]
        exact Finset.inf'_le (fun v ↦ (z₀ v).im) (Finset.mem_univ w)
      have h1 := (abs_le.mp (him_diff.trans hdist.le)).1
      dsimp only [r] at h1; linarith
    let r' : ℝ := r / 2
    have hr'_pos : 0 < r' := by positivity
    have hcb_sub : closedBall x₀ (2 * r') ⊆ halfSpaceSet F := fun x hx ↦
      hball_sub (closedBall_subset_ball (by dsimp [r']; linarith) hx)
    have hcont_im (w : InfinitePlace F) :
        ContinuousOn (fun x : InfinitePlace F → ℂ ↦
          ((γ • fun v ↦ UpperHalfPlane.ofComplex (x v)) w).im) (closedBall x₀ (2 * r')) := by
      have hdiff_w : DifferentiableOn ℂ (fun x : InfinitePlace F → ℂ ↦
          (((γ • fun v ↦ UpperHalfPlane.ofComplex (x v)) w : UpperHalfPlane) : ℂ)) (halfSpaceSet F) := by
        intro x hx
        have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
          rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos (E.hΓ_pos (fiberRep q).2) w)]
        have heq : Set.EqOn
            (fun y : InfinitePlace F → ℂ ↦
              (((γ • fun v ↦ UpperHalfPlane.ofComplex (y v)) w : UpperHalfPlane) : ℂ))
            (fun y : InfinitePlace F → ℂ ↦
              ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) * y w +
                (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ)) *
              ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * y w +
                (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ))⁻¹)
            (halfSpaceSet F) := fun y hy ↦ by
          change ((toGLReal w γ • UpperHalfPlane.ofComplex (y w) : UpperHalfPlane) : ℂ) = _
          rw [UpperHalfPlane.coe_smul, hσ, ContinuousAlgEquiv.refl_apply, div_eq_mul_inv]
          simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal,
            UpperHalfPlane.ofComplex_apply_of_im_pos (hy w)]
        have hden_ne : (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * x w +
            (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) ≠ 0 := by
          have h1 : (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * x w +
              (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) =
              UpperHalfPlane.denom (toGLReal w γ) (UpperHalfPlane.ofComplex (x w)) := by
            simp [UpperHalfPlane.denom, toGLReal, UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)]
          rw [h1]; exact UpperHalfPlane.denom_ne_zero _ _
        have hd : DifferentiableAt ℂ (fun y : InfinitePlace F → ℂ ↦
            ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) * y w +
              (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ)) *
            ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * y w +
              (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ))⁻¹) x :=
          ((((differentiableAt_const _).mul (differentiable_apply w x)).add (differentiableAt_const _)).mul
            ((((differentiableAt_const _).mul (differentiable_apply w x)).add
              (differentiableAt_const _)).inv hden_ne))
        exact hd.differentiableWithinAt.congr heq (heq hx)
      exact Complex.continuous_im.comp_continuousOn (hdiff_w.continuousOn.mono hcb_sub)
    have hcont_aut : ContinuousOn (fun x : InfinitePlace F → ℂ ↦
        ‖automorphyFactor k γ (fun v ↦ UpperHalfPlane.ofComplex (x v))‖) (closedBall x₀ (2 * r')) := by
      have h1 : IsHolomorphic (slash k γ (eF 0)) := (isHolomorphic_eF (0 : F)).slash k (E.hΓ_pos (fiberRep q).2)
      have heq : (fun x : InfinitePlace F → ℂ ↦
          automorphyFactor k γ (fun v ↦ UpperHalfPlane.ofComplex (x v))) =
          fun x ↦ slash k γ (eF 0) (fun v ↦ UpperHalfPlane.ofComplex (x v)) :=
        funext fun x ↦ by simp [slash, eF]
      have heq' : (fun x : InfinitePlace F → ℂ ↦
          ‖automorphyFactor k γ (fun v ↦ UpperHalfPlane.ofComplex (x v))‖) =
          fun x ↦ ‖slash k γ (eF 0) (fun v ↦ UpperHalfPlane.ofComplex (x v))‖ :=
        funext fun x ↦ congrArg norm (congrFun heq x)
      rw [heq']; exact continuous_norm.comp_continuousOn (h1.continuousOn.mono hcb_sub)
    obtain ⟨x_aut, _, hx_aut⟩ := (isCompact_closedBall x₀ (2 * r')).exists_isMaxOn
      (nonempty_closedBall.mpr (by positivity)) hcont_aut
    let M_aut : ℝ := ‖automorphyFactor k γ (fun v ↦ UpperHalfPlane.ofComplex (x_aut v))‖
    have hex_min (w : InfinitePlace F) : ∃ η > 0, ∀ x ∈ closedBall x₀ (2 * r'),
        η ≤ ((γ • fun v ↦ UpperHalfPlane.ofComplex (x v)) w).im := by
      obtain ⟨x_min, _, hx_min⟩ := (isCompact_closedBall x₀ (2 * r')).exists_isMinOn
        (nonempty_closedBall.mpr (by positivity)) (hcont_im w)
      exact ⟨((γ • fun v ↦ UpperHalfPlane.ofComplex (x_min v)) w).im,
        ((γ • fun v ↦ UpperHalfPlane.ofComplex (x_min v)) w).im_pos, fun x hx ↦ hx_min hx⟩
    choose η hη_pos hη_le using hex_min
    let z_low : HilbertHalfSpace F := fun w ↦ ⟨(η w : ℂ) * Complex.I, by simp [hη_pos w]⟩
    obtain ⟨_, _, hCU_zlow⟩ := tsum_norm_eF_orbit_le hν_pos
    have hsum_low : Summable fun v : U ↦ M_aut * ‖eF (((v.1 : 𝓞 F) : F) * ν) z_low‖ :=
      (hCU_zlow U hU z_low).1.mul_left M_aut
    refine (differentiableAt_tsum_of_uniform_ball_bound hr'_pos hsum_low
      (g := fun (v : U) (x : InfinitePlace F → ℂ) ↦
        poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (v, q))
          (fun w ↦ UpperHalfPlane.ofComplex (x w)))
      (fun v ↦ ?_) (fun v x hx ↦ ?_)).differentiableWithinAt
    · have hhol_v : IsHolomorphic (poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (v, q))) := by
        have heq : poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (v, q)) =
            slash k (unitLift E v * fiberRep q).1 (eF ν) := rfl
        rw [heq]; exact (isHolomorphic_eF ν).slash k (E.hΓ_pos (unitLift E v * fiberRep q).2)
      exact hhol_v.mono (ball_subset_closedBall.trans hcb_sub)
    · rw [poincareTermQuot_cosetFiberEquiv, norm_mul]
      have hx_cb : x ∈ closedBall x₀ (2 * r') := ball_subset_closedBall hx
      have h1 : ‖automorphyFactor k γ (fun w ↦ UpperHalfPlane.ofComplex (x w))‖ ≤ M_aut :=
        hx_aut hx_cb
      have h2 : ‖eF (((v.1 : 𝓞 F) : F) * ν) (γ • fun w ↦ UpperHalfPlane.ofComplex (x w))‖ ≤
          ‖eF (((v.1 : 𝓞 F) : F) * ν) z_low‖ := by
        unfold eF
        rw [Complex.norm_exp, Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre (z' : HilbertHalfSpace F) :
            (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (((v.1 : 𝓞 F) : F) * ν) : ℂ) * (z' w : ℂ)).re =
            -2 * Real.pi * ∑ w : InfinitePlace F,
              realEmb w (((v.1 : 𝓞 F) : F) * ν) * (z' w).im := by
          rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by simp [Complex.mul_re, Complex.mul_im]
        rw [hre, hre]
        have hsum_le : ∑ w : InfinitePlace F, realEmb w (((v.1 : 𝓞 F) : F) * ν) * (z_low w).im ≤
            ∑ w : InfinitePlace F, realEmb w (((v.1 : 𝓞 F) : F) * ν) *
              ((γ • fun v ↦ UpperHalfPlane.ofComplex (x v)) w).im := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
          · simpa [z_low] using hη_le w x hx_cb
          · rw [map_mul]
            exact mul_nonneg
              (NumberField.isTotallyPositive_iff.mp
                (NumberField.mem_totallyPositiveIntegerUnits.mp (hU v.2)) w
                (IsTotallyReal.isReal w)).le
              (NumberField.isTotallyPositive_iff.mp hν_pos w (IsTotallyReal.isReal w)).le
        nlinarith [Real.pi_pos]
      exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hrem_hol : IsHolomorphic (poincareRem E k hk ν hνL) := by
    intro x₀ hx₀
    let z₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (x₀ w)
    have hz₀_coe : (fun w ↦ (z₀ w : ℂ)) = x₀ := funext fun w ↦ by
      simp [z₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hx₀ w)]
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z₀ w).im_pos
    let r : ℝ := m₀ / 4
    have hr_pos : 0 < r := by positivity
    obtain ⟨u, hu_sum, hu_bd⟩ := exists_poincareRem_ball_majorant E hg hk hk6 hνL hν_pos z₀
    have hball_sub : ball x₀ (2 * r) ⊆ halfSpaceSet F := fun x hx w ↦ by
      have hdist : ‖x w - x₀ w‖ < 2 * r := by
        simpa [dist_eq_norm] using (dist_le_pi_dist x x₀ w).trans_lt (mem_ball.mp hx)
      have him_diff : |(x w).im - (x₀ w).im| ≤ ‖x w - x₀ w‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (x w - x₀ w)
      have hge : m₀ ≤ (x₀ w).im := by
        rw [show (x₀ w).im = (z₀ w).im from congrArg Complex.im (congrFun hz₀_coe w).symm]
        exact Finset.inf'_le (fun v ↦ (z₀ v).im) (Finset.mem_univ w)
      have h1 := (abs_le.mp (him_diff.trans hdist.le)).1
      dsimp only [r] at h1; linarith
    refine (differentiableAt_tsum_of_uniform_ball_bound hr_pos hu_sum
      (g := fun (q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧})
          (x : InfinitePlace F → ℂ) ↦
        poincareFiber E k hk ν hνL q.1 (fun w ↦ UpperHalfPlane.ofComplex (x w)))
      (fun q ↦ (hfib_hol q.1).mono hball_sub)
      (fun q x hx ↦ ?_)).differentiableWithinAt
    have hx' : x ∈ ball (fun w ↦ (z₀ w : ℂ)) (2 * r) := by rwa [hz₀_coe]
    obtain ⟨_, _, hCU⟩ := tsum_norm_poincareFiber_le E hνL hν_pos
    exact (norm_tsum_le_tsum_norm (hCU k hk q.1 (fun w ↦ UpperHalfPlane.ofComplex (x w))).1).trans
      (hu_bd q x hx')
  refine ⟨hrem_hol, ?_⟩
  have hsum_eq : poincareSeries E k hk ν hνL =
      poincareFiber E k hk ν hνL ⟦1⟧ + poincareRem E k hk ν hνL :=
    funext fun z ↦ by
      have h := (poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos z).2.2
      rwa [← poincareFiber_one E hk hνL z] at h
  rw [hsum_eq]
  exact (hfib_hol ⟦1⟧).add hrem_hol

end PoincareSeriesHolomorphy

section CuspBoxHelpers

variable {F : Type} [Field F]

/-- Elementary denominator comparison at `i`: for `|Re z| ≤ B` and `Im z ≥ 1`,
`‖c * i + d‖ ≤ √(2 + 2 B^2) * ‖c * z + d‖`. -/
lemma norm_denom_I_le_of_re_le_im_ge (c d B : ℝ) (hB : 0 ≤ B) (z : UpperHalfPlane)
    (hre : |z.re| ≤ B) (him : 1 ≤ z.im) :
    ‖(c : ℂ) * Complex.I + d‖ ≤ Real.sqrt (2 + 2 * B ^ 2) * ‖(c : ℂ) * (z : ℂ) + d‖ := by
  have hsq_lhs : ‖(c : ℂ) * Complex.I + d‖ ^ 2 = d ^ 2 + c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq_rhs : ‖(c : ℂ) * (z : ℂ) + d‖ ^ 2 = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hre_sq : z.re ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB])
  have hc_re : c ^ 2 * z.re ^ 2 ≤ c ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hre_sq (sq_nonneg c)
  have hc_im : c ^ 2 ≤ (c * z.im) ^ 2 := by
    have h1 : 1 ≤ z.im ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]
  have hd_le : d ^ 2 ≤ 2 * (c * z.re + d) ^ 2 + 2 * c ^ 2 * z.re ^ 2 := by
    nlinarith [sq_nonneg ((c * z.re + d) + c * z.re)]
  have hineq : d ^ 2 + c ^ 2 ≤ (2 + 2 * B ^ 2) * ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) := by
    nlinarith [sq_nonneg (c * z.re + d), sq_nonneg c, sq_nonneg B]
  have hsq : ‖(c : ℂ) * Complex.I + d‖ ^ 2 ≤
      (Real.sqrt (2 + 2 * B ^ 2) * ‖(c : ℂ) * (z : ℂ) + d‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hsq_lhs, hsq_rhs]; exact hineq
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Cocycle identity `denom (g₁ * g₂) z = denom g₁ (g₂ • z) * denom g₂ z` for `det g₂ > 0`. -/
lemma upperHalfPlane_denom_mul (g₁ g₂ : GL (Fin 2) ℝ) (hg₂ : 0 < (g₂.det : ℝ))
    (z : UpperHalfPlane) :
    UpperHalfPlane.denom (g₁ * g₂) z =
      UpperHalfPlane.denom g₁ ((g₂ • z : UpperHalfPlane) : ℂ) * UpperHalfPlane.denom g₂ z := by
  have hden2 : UpperHalfPlane.denom g₂ z ≠ 0 := UpperHalfPlane.denom_ne_zero g₂ z
  rw [UpperHalfPlane.coe_smul_of_det_pos hg₂, UpperHalfPlane.denom, UpperHalfPlane.denom,
    add_mul, mul_assoc, div_mul_cancel₀ _ hden2]
  simp only [UpperHalfPlane.denom, UpperHalfPlane.num, Units.val_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
  ring

variable [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Every matrix `γ₀ ∈ GL₂(F)` has all entries in some nonzero fractional ideal `I_{γ₀}`. -/
lemma exists_fracIdeal_entries_mem (γ₀ : GL (Fin 2) F) :
    ∃ I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ i j : Fin 2, (γ₀ : Matrix (Fin 2) (Fin 2) F) i j ∈ (I₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  choose ad had using fun p : Fin 2 × Fin 2 ↦
    IsLocalization.surj (𝓞 F)⁰ ((γ₀ : Matrix (Fin 2) (Fin 2) F) p.1 p.2)
  let a (p : Fin 2 × Fin 2) : 𝓞 F := (ad p).1
  let d (p : Fin 2 × Fin 2) : (𝓞 F)⁰ := (ad p).2
  let D : (𝓞 F)⁰ := ∏ p : Fin 2 × Fin 2, d p
  have hD0 : ((D : 𝓞 F) : F) ≠ 0 :=
    FaithfulSMul.algebraMap_injective (𝓞 F) F |>.ne_iff' (map_zero _) |>.mpr
      (nonZeroDivisors.ne_zero D.2)
  let I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (((D : 𝓞 F) : F)⁻¹)) (by simp [hD0])
  refine ⟨I₀, fun i j ↦ ?_⟩
  rw [show (I₀ : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (((D : 𝓞 F) : F)⁻¹) from rfl,
    FractionalIdeal.mem_spanSingleton]
  let P : 𝓞 F := ∏ q ∈ Finset.univ.erase (i, j), (d q).1
  refine ⟨a (i, j) * P, ?_⟩
  have hDP : ((D : 𝓞 F) : F) = ((d (i, j) : 𝓞 F) : F) * (P : F) := by
    have hprod : (D : 𝓞 F) = (d (i, j) : 𝓞 F) * P := by
      change (∏ p : Fin 2 × Fin 2, (d p : 𝓞 F)) = _
      exact (Finset.mul_prod_erase Finset.univ (fun p ↦ (d p : 𝓞 F)) (Finset.mem_univ (i, j))).symm
    rw [hprod]; exact map_mul (algebraMap (𝓞 F) F) _ _
  have hmul : (γ₀ : Matrix (Fin 2) (Fin 2) F) i j * ((d (i, j) : 𝓞 F) : F) = (a (i, j) : F) :=
    had (i, j)
  rw [Algebra.smul_def, map_mul]
  field_simp [hD0]
  rw [hDP]
  change (a (i, j) : F) * (P : F) = ((d (i, j) : 𝓞 F) : F) * (P : F) * (γ₀ : Matrix (Fin 2) (Fin 2) F) i j
  rw [← hmul]; ring

/-- Horizontal shift into a bounded-real-part box using periodicity under `I_per`. -/
lemma exists_addReal_re_le (I_per : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ B_re : ℝ, 0 ≤ B_re ∧
      ∀ z : HilbertHalfSpace F, ∃ β ∈ (I_per : FractionalIdeal (𝓞 F)⁰ F),
        ∀ w : InfinitePlace F, |((addReal β z) w).re| ≤ B_re := by
  let e := basisOfFractionalIdeal F I_per
  let B_re : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine ⟨B_re, (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w₀)),
    fun z ↦ ?_⟩
  let t := (basisEmbRealEquiv I_per).symm fun w ↦ (z w).re
  let β : F := ∑ j, (-(⌊t j⌋ : ℤ)) • e j
  have hβ : β ∈ (I_per : FractionalIdeal (𝓞 F)⁰ F) := by
    change β ∈ ((I_per : FractionalIdeal (𝓞 F)⁰ F) : Set F)
    rw [← mem_span_basisOfFractionalIdeal (K := F) (I := I_per)]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨β, hβ, fun w ↦ ?_⟩
  have hzre : (z w).re = ∑ j, t j * realEmb w (e j) := by
    simpa [t, basisEmbRealEquiv_apply, e] using
      (congrFun ((basisEmbRealEquiv I_per).apply_symm_apply fun w ↦ (z w).re) w).symm
  have hre_eq : ((addReal β z) w).re = ∑ j, (t j - (⌊t j⌋ : ℝ)) * realEmb w (e j) := by
    change realEmb w β + (z w).re = _
    rw [hzre, show realEmb w β = ∑ j, (-(⌊t j⌋ : ℝ)) * realEmb w (e j) by
      simp [β, map_sum, zsmul_eq_mul]]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hre_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |(t j - (⌊t j⌋ : ℝ)) * realEmb w (e j)|
      ≤ ∑ j, |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        have h0 : 0 ≤ t j - (⌊t j⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (t j))
        have h1 : t j - (⌊t j⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (t j)]
        rw [abs_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
    _ ≤ B_re := Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)

end CuspBoxHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
