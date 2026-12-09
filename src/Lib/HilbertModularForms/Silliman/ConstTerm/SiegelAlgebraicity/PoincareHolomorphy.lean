module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.TypeStar

/-!
# Multivariable Weierstrass Holomorphy and Single-Term Slash Holomorphy (`PoincareHolomorphy`)

1. `differentiableAt_tsum_of_uniform_ball_bound`: if `g : α → (ι → ℂ) → ℂ` are holomorphic on
   `Metric.ball z₀ (2 * r)` with uniform summable bound `‖g a z‖ ≤ u a`, then `z ↦ ∑' a, g a z`
   is holomorphic at `z₀` (via 1D Cauchy estimates `Complex.cderiv_eq_deriv`/`norm_cderiv_le` +
   `hasFDerivAt_of_tendstoUniformlyOn`).
2. `isHolomorphic_slash_eF`: each single Poincaré term `z ↦ slash k γ (eF ν) z` (`γ ∈ GL₂⁺(F)`)
   is holomorphic on `ℍ^F`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareHolomorphy

/-- Multivariable Weierstrass holomorphy theorem on `ι → ℂ` (`[Fintype ι]`): a series of
holomorphic functions uniformly dominated by a summable sequence on `ball z₀ (2 * r)` defines a
holomorphic function at `z₀`. -/
theorem differentiableAt_tsum_of_uniform_ball_bound {ι α : Type*} [Fintype ι]
    {z₀ : ι → ℂ} {r : ℝ} (hr : 0 < r) {g : α → (ι → ℂ) → ℂ} {u : α → ℝ}
    (hu : Summable u)
    (hg_diff : ∀ a, DifferentiableOn ℂ (g a) (ball z₀ (2 * r)))
    (hg_bd : ∀ a, ∀ z ∈ ball z₀ (2 * r), ‖g a z‖ ≤ u a) :
    DifferentiableAt ℂ (fun z ↦ ∑' a, g a z) z₀ := by
  classical
  have hu_nn : ∀ a, 0 ≤ u a := fun a ↦
    (norm_nonneg (g a z₀)).trans (hg_bd a z₀ (mem_ball_self (by linarith)))
  have hU_open : IsOpen (ball z₀ r) := isOpen_ball
  have hsub : ball z₀ r ⊆ ball z₀ (2 * r) := ball_subset_ball (by linarith)
  have hderiv_bd : ∀ (a : α) (z : ι → ℂ), z ∈ ball z₀ r →
      ‖fderiv ℂ (g a) z‖ ≤ ((Fintype.card ι : ℝ) * (2 / r)) * u a := fun a z hz ↦ by
    have hcoord (w : ι) : ‖fderiv ℂ (g a) z (Pi.single w (1 : ℂ))‖ ≤ (2 / r) * u a := by
      let sl : ℂ → (ι → ℂ) := Function.update z w
      have hsl_eq : sl = fun t ↦ z + (t - z w) • Pi.single w (1 : ℂ) := by
        funext t; ext j
        by_cases hj : j = w
        · subst hj; simp [sl]
        · simp [sl, hj]
      have hsl_hasDeriv : HasDerivAt sl (Pi.single w (1 : ℂ)) (z w) := by
        rw [hsl_eq]
        simpa using (((hasDerivAt_id (z w)).sub_const (z w)).smul_const (Pi.single w (1 : ℂ))).const_add z
      have hsl_ball : ∀ t ∈ closedBall (z w) (r / 2), sl t ∈ ball z₀ (2 * r) := fun t ht ↦ by
        rw [mem_ball, dist_pi_lt_iff (by positivity)]
        intro j
        by_cases hj : j = w
        · subst hj
          simp only [sl, Function.update_self]
          have h1 : dist t (z j) ≤ r / 2 := mem_closedBall.mp ht
          have h2 : dist (z j) (z₀ j) < r := (dist_le_pi_dist z z₀ j).trans_lt (mem_ball.mp hz)
          linarith [dist_triangle t (z j) (z₀ j)]
        · simp only [sl, Function.update_of_ne hj]
          exact (dist_le_pi_dist z z₀ j).trans_lt ((mem_ball.mp hz).trans (by linarith))
      have hsl_diff_all : Differentiable ℂ sl := by
        rw [hsl_eq]
        exact fun t ↦ ((((hasDerivAt_id' t).sub_const (z w)).smul_const
          (Pi.single w (1 : ℂ))).const_add z).differentiableAt
      have hsl_open : IsOpen (sl ⁻¹' ball z₀ (2 * r)) :=
        isOpen_ball.preimage hsl_diff_all.continuous
      have hcomp_diff : DifferentiableOn ℂ (g a ∘ sl) (sl ⁻¹' ball z₀ (2 * r)) :=
        (hg_diff a).comp hsl_diff_all.differentiableOn (fun _ ht ↦ ht)
      have hcomp_hasDeriv : HasDerivAt (g a ∘ sl) (fderiv ℂ (g a) z (Pi.single w (1 : ℂ))) (z w) := by
        have hga : HasFDerivAt (g a) (fderiv ℂ (g a) z) (sl (z w)) := by
          rw [show sl (z w) = z from Function.update_eq_self w z]
          exact ((hg_diff a).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasFDerivAt
        exact hga.comp_hasDerivAt (z w) hsl_hasDeriv
      have hcderiv := Complex.cderiv_eq_deriv hsl_open hcomp_diff (half_pos hr) hsl_ball
      rw [← hcomp_hasDeriv.deriv, ← hcderiv]
      have hle := Complex.norm_cderiv_le (half_pos hr) (f := g a ∘ sl) (z := z w) (M := u a)
        fun t ht ↦ hg_bd a (sl t) (hsl_ball t (sphere_subset_closedBall ht))
      exact hle.trans_eq (by field_simp [hr.ne'])
    have hua : 0 ≤ u a := hu_nn a
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : v = ∑ w : ι, v w • Pi.single w (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ‖fderiv ℂ (g a) z v‖
        = ‖∑ w : ι, v w • fderiv ℂ (g a) z (Pi.single w (1 : ℂ))‖ := by
          conv_lhs => rw [hv]
          rw [map_sum]
          exact congrArg norm (Finset.sum_congr rfl fun w _ ↦ map_smul _ _ _)
      _ ≤ ∑ w : ι, ‖v w • fderiv ℂ (g a) z (Pi.single w (1 : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _w : ι, ‖v‖ * ((2 / r) * u a) := Finset.sum_le_sum fun w _ ↦ by
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm v w) (hcoord w) (norm_nonneg _) (norm_nonneg _)
      _ = ((Fintype.card ι : ℝ) * (2 / r)) * u a * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let u' : α → ℝ := fun a ↦ ((Fintype.card ι : ℝ) * (2 / r)) * u a
  have hu' : Summable u' := hu.mul_left _
  have hsum_val (z : ι → ℂ) (hz : z ∈ ball z₀ r) :
      Tendsto (fun s : Finset α ↦ ∑ a ∈ s, g a z) atTop (𝓝 (∑' a, g a z)) :=
    (Summable.of_norm_bounded hu fun a ↦ hg_bd a z (hsub hz)).hasSum
  have hhasDeriv : HasFDerivAt (fun z ↦ ∑' a, g a z)
      (∑' a, fderiv ℂ (g a) z₀) z₀ :=
    hasFDerivAt_of_tendstoUniformlyOn hU_open
      (tendstoUniformlyOn_tsum hu' fun a z hz ↦ hderiv_bd a z hz)
      (fun s z hz ↦ HasFDerivAt.fun_sum fun a _ ↦
        ((hg_diff a).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasFDerivAt)
      hsum_val (mem_ball_self hr)
  exact hhasDeriv.differentiableAt

/-- Each single term `z ↦ slash k γ (eF ν) z` (`γ ∈ GL₂⁺(F)`) is holomorphic on `ℍ^F`. -/
theorem isHolomorphic_slash_eF {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (k : ℤ) (ν : F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    IsHolomorphic (slash k γ (eF ν)) := by
  intro z hz
  have hz_im : ∀ w : InfinitePlace F, 0 < (z w).im := hz
  let f_denom (w : InfinitePlace F) (x : InfinitePlace F → ℂ) : ℂ :=
    (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * x w +
      (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ)
  let f_num (w : InfinitePlace F) (x : InfinitePlace F → ℂ) : ℂ :=
    (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) * x w +
      (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ)
  have hden_ne (w : InfinitePlace F) (x : InfinitePlace F → ℂ) (hx : x ∈ halfSpaceSet F) :
      f_denom w x ≠ 0 := by
    have h1 : f_denom w x =
        UpperHalfPlane.denom (toGLReal w γ) (UpperHalfPlane.ofComplex (x w)) := by
      simp [f_denom, UpperHalfPlane.denom, toGLReal,
        UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)]
    rw [h1]; exact UpperHalfPlane.denom_ne_zero _ _
  have heq : Set.EqOn
      (fun x : InfinitePlace F → ℂ ↦ slash k γ (eF ν) (fun w ↦ UpperHalfPlane.ofComplex (x w)))
      (fun x : InfinitePlace F → ℂ ↦
        detNormFactor k γ * (∏ w : InfinitePlace F, (f_denom w x) ^ (-k)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (f_num w x / f_denom w x)))
      (halfSpaceSet F) := fun x hx ↦ by
    have hprod : (∏ w : InfinitePlace F,
          (UpperHalfPlane.denom (toGLReal w γ) (UpperHalfPlane.ofComplex (x w))) ^ (-k)) =
        ∏ w : InfinitePlace F, (f_denom w x) ^ (-k) :=
      Finset.prod_congr rfl fun w _ ↦ by
        simp [f_denom, UpperHalfPlane.denom, toGLReal,
          UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)]
    have hsum : (∑ w : InfinitePlace F, (realEmb w ν : ℂ) *
          (((γ • fun v ↦ UpperHalfPlane.ofComplex (x v)) w : UpperHalfPlane) : ℂ)) =
        ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (f_num w x / f_denom w x) := by
      refine Finset.sum_congr rfl fun w _ ↦ congrArg _ ?_
      have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
        rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ w)]
      change ((toGLReal w γ • UpperHalfPlane.ofComplex (x w) : UpperHalfPlane) : ℂ) = _
      rw [UpperHalfPlane.coe_smul, hσ, ContinuousAlgEquiv.refl_apply]
      simp [f_num, f_denom, UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal,
        UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)]
    simp only [slash, automorphyFactor, eF, hprod, hsum]
  have hden_diff (w : InfinitePlace F) : Differentiable ℂ (f_denom w) :=
    ((differentiable_const _).mul (differentiable_apply w)).add (differentiable_const _)
  have hnum_diff (w : InfinitePlace F) : Differentiable ℂ (f_num w) :=
    ((differentiable_const _).mul (differentiable_apply w)).add (differentiable_const _)
  have hprod_diff : DifferentiableAt ℂ
      (fun x : InfinitePlace F → ℂ ↦ ∏ w : InfinitePlace F, (f_denom w x) ^ (-k)) z := by
    have hstep : ∀ s : Finset (InfinitePlace F),
        DifferentiableAt ℂ (fun x : InfinitePlace F → ℂ ↦ ∏ w ∈ s, (f_denom w x) ^ (-k)) z := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert w s hws ih =>
        have heq_s : (fun x : InfinitePlace F → ℂ ↦ ∏ v ∈ insert w s, (f_denom v x) ^ (-k)) =
            fun x ↦ (f_denom w x) ^ (-k) * ∏ v ∈ s, (f_denom v x) ^ (-k) :=
          funext fun x ↦ Finset.prod_insert hws
        rw [heq_s]
        exact ((hden_diff w z).zpow (Or.inl (hden_ne w z hz))).mul ih
    exact hstep Finset.univ
  have hexp_diff : DifferentiableAt ℂ
      (fun x : InfinitePlace F → ℂ ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (f_num w x / f_denom w x))) z := by
    refine DifferentiableAt.cexp ((differentiableAt_const _).mul ?_)
    refine DifferentiableAt.fun_sum fun w _ ↦ ?_
    have hdiv : DifferentiableAt ℂ (fun x : InfinitePlace F → ℂ ↦ f_num w x / f_denom w x) z := by
      simp_rw [div_eq_mul_inv]
      exact (hnum_diff w z).mul ((hden_diff w z).inv (hden_ne w z hz))
    exact (differentiableAt_const _).mul hdiv
  have hmain_at : DifferentiableAt ℂ
      (fun x : InfinitePlace F → ℂ ↦
        detNormFactor k γ * (∏ w : InfinitePlace F, (f_denom w x) ^ (-k)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (f_num w x / f_denom w x))) z :=
    ((differentiableAt_const _).mul hprod_diff).mul hexp_diff
  exact (hmain_at.differentiableWithinAt.congr heq (heq hz))

end PoincareHolomorphy

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
