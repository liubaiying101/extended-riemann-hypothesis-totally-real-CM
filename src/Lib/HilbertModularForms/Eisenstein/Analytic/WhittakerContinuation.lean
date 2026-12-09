module

public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitBalance
import Lib.HilbertModularForms.Eisenstein.Analytic.XiHolomorphy
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Spectral holomorphy of `partialEisNonconstCont` on `{Re s > -1/4}`

Applies the Weierstrass M-test (`exists_summable_bound_archFourierCont`) and
`differentiableOn_xiContinued` to prove `differentiableOn_partialEisNonconstCont`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma differentiableOn_archFourierCont {k : ℤ} (hk : 1 ≤ k) {u t : F}
    (hu : u ≠ 0) (ht : t ≠ 0) (z : HilbertHalfSpace F) :
    DifferentiableOn ℂ (fun s ↦ archFourierCont k s u t z) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  have hprod : DifferentiableOn ℂ
      (fun s ↦ ∏ w : InfinitePlace F,
        xiContinued k s (realEmb w u * (z w).im) (realEmb w t))
      {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
    have heq : (fun s ↦ ∏ w : InfinitePlace F,
        xiContinued k s (realEmb w u * (z w).im) (realEmb w t)) =
        ∏ w ∈ Finset.univ, fun s ↦ xiContinued k s (realEmb w u * (z w).im) (realEmb w t) := by
      ext s
      simp only [Finset.prod_apply]
    rw [heq]
    refine Finset.prod_induction _
      (fun f ↦ DifferentiableOn ℂ f {s : ℂ | -(1 / 2 : ℝ) < s.re})
      (fun _ _ hf hg ↦ hf.mul hg) (differentiableOn_const 1) fun w _ ↦ ?_
    exact differentiableOn_xiContinued hk
      (mul_ne_zero ((map_ne_zero (realEmb w)).mpr hu) (z w).im_pos.ne')
      ((map_ne_zero (realEmb w)).mpr ht)
  exact hprod.mul_const _

theorem differentiableOn_partialEisNonconstCont {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) :
    DifferentiableOn ℂ (partialEisNonconstCont k U L₁ L₂ u₀ v₀ z)
      {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have _ := hU2
  let _ : MulAction U F := diagUnitActionF U
  classical
  let G : Quotient (MulAction.orbitRel U F) ×
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)} → ℂ → ℂ :=
    fun p s ↦
      if Quotient.out p.1 ≠ 0 ∧ Quotient.out p.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
        if p.2.1 = 0 then 0
        else archFourierCont k s (Quotient.out p.1) p.2.1 z *
          Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (p.2.1 * v₀) : ℚ) : ℂ))
      else 0
  intro s₀ hs₀
  have hs₀_re : -(1 / 4 : ℝ) < s₀.re := hs₀
  let r : ℝ := (s₀.re + 1 / 4) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let σ₀ : ℝ := s₀.re - r
  have hσ₀ : -(1 / 2 : ℝ) < σ₀ := by dsimp [σ₀, r]; linarith
  let R : ℝ := ‖s₀‖ + r
  obtain ⟨M, hM, hM_bound⟩ :=
    exists_summable_bound_archFourierCont hk hU hUk hU1 z (L₂ := L₂) (R := R) hσ₀
  have hball_sub : Metric.ball s₀ r ⊆ {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
    intro s hs
    have hre : |s.re - s₀.re| < r := by
      simpa only [Complex.sub_re] using
        (Complex.abs_re_le_norm (s - s₀)).trans_lt (by simpa [dist_eq_norm] using hs)
    have hlt : -(1 / 2 : ℝ) < s₀.re - r := hσ₀
    change -(1 / 2 : ℝ) < s.re
    linarith [(abs_lt.mp hre).1]
  have hG_diff : ∀ p, DifferentiableOn ℂ (G p) (Metric.ball s₀ r) := by
    intro ⟨q, t⟩
    by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)
    · by_cases ht : t.1 = 0
      · simp [G, hq, ht]
      · have hdiff := ((differentiableOn_archFourierCont hk hq.1 ht z).mul_const
          (Complex.exp (2 * Real.pi * Complex.I *
            ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ)))).mono hball_sub
        refine hdiff.congr fun s _ ↦ ?_
        simp [G, hq, ht]
    · simp [G, hq]
  have hG_le : ∀ p (s : ℂ), s ∈ Metric.ball s₀ r → ‖G p s‖ ≤ ‖M p‖ := by
    intro ⟨q, t⟩ s hs
    have hdist : ‖s - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre : σ₀ ≤ s.re := by
      have hsub : |s.re - s₀.re| < r := by
        simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (s - s₀)).trans_lt hdist
      change s₀.re - r ≤ s.re
      linarith [(abs_lt.mp hsub).1]
    have hnorm : ‖s‖ ≤ R := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ r + ‖s₀‖ := add_le_add hdist.le le_rfl
        _ = R := add_comm r _
    dsimp only [G]
    by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)
    · by_cases ht : t.1 = 0
      · simp [hq.1, hq.2, ht]
      · simp only [eq_true hq, eq_false ht, ↓reduceIte]
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I *
            ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre0 : (2 * Real.pi * Complex.I *
              ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ)).re = 0 := by simp
          rw [hre0, Real.exp_zero]
        rw [norm_mul, hexp, mul_one]
        exact (hM_bound s q t hre hnorm hq ht).trans (le_abs_self (M (q, t)))
    · simp [hq]
  have hsum_diff :
      DifferentiableOn ℂ (fun s ↦ (idealCovolume L₂ : ℂ)⁻¹ * ∑' p, G p s) (Metric.ball s₀ r) :=
    (Complex.differentiableOn_tsum_of_summable_norm hM.norm hG_diff Metric.isOpen_ball hG_le).const_mul _
  have hcongr : EqOn (partialEisNonconstCont k U L₁ L₂ u₀ v₀ z)
      (fun s ↦ (idealCovolume L₂ : ℂ)⁻¹ * ∑' p, G p s) (Metric.ball s₀ r) := by
    intro s hs
    have hGs : Summable (fun p ↦ G p s) :=
      Summable.of_norm_bounded hM.norm fun p ↦ hG_le p s hs
    dsimp only [partialEisNonconstCont]
    rw [hGs.tsum_prod]
    congr 1
    refine tsum_congr fun q ↦ ?_
    dsimp only [G]
    split_ifs with hq
    · refine tsum_congr fun t ↦ ?_
      split_ifs <;> rfl
    · simp
  exact ((hsum_diff.congr hcongr).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

end Lib.HilbertModularForms
