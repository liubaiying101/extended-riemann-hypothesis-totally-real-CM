module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0EqOneEvalZero
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Evaluation of the `u ≠ 0, t = 0` Hecke-limit term `cuspSlashedT0` at `k = 1` (`DK21` L978–995)

Combines `cuspSlashedT0_eq_one_rewrite`, `cuspT0_eq_one_eval_zero`, and
`exists_eulerDepletedL_continuation` to analytically continue `cuspSlashedT0` at `k = 1` to `s = 0`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma differentiableOn_xiZeroCont_eq_one {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s ↦ xiZeroCont 1 s y) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hfun : (fun s ↦ xiZeroCont 1 s y) = fun s ↦
      (-2 * (Real.pi : ℂ) * Complex.I) * ((2 * y : ℝ) : ℂ) ^ (-2 * s) *
        (Complex.Gamma (2 * s + 1) / (2 * Complex.Gamma (1 + s) ^ 2)) := by
    ext s
    simp only [xiZeroCont, ↓reduceIte]
    congr 1
    by_cases hs : s = 0
    · subst hs; simp [Complex.Gamma_one]
    · simp only [hs, ↓reduceIte]
      rw [Complex.Gamma_add_one (2 * s) (mul_ne_zero two_ne_zero hs),
        sq, add_comm (1 : ℂ) s, Complex.Gamma_add_one s hs,
        show 2 * (s * Complex.Gamma s * (s * Complex.Gamma s)) =
          (2 * s) * (s * Complex.Gamma s * Complex.Gamma s) by ring,
        mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hs)]
  rw [hfun]
  intro s hs
  have hsre : -(1 / 4 : ℝ) < s.re := hs
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (-2 * s)) s :=
    (differentiableAt_id.const_mul (-2)).const_cpow (Or.inl hy2)
  have hnum : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (2 * s + 1)) s :=
    (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h
      simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re,
        neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_id.const_mul 2).add_const 1)
  have hden : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * Complex.Gamma (1 + s) ^ 2) s :=
    (((Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_const 1).add differentiableAt_id)).pow 2).const_mul 2
  have hden0 : 2 * Complex.Gamma (1 + s) ^ 2 ≠ 0 := by
    refine mul_ne_zero two_ne_zero (pow_ne_zero 2 ?_)
    exact Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)
  exact ((hpow.const_mul _).mul (hnum.div hden hden0)).differentiableWithinAt

/-- Analytic continuation and `s = 0` evaluation of `cuspSlashedT0` at weight `k = 1`
(`DK21` L942–995). -/
theorem exists_cuspSlashedT0_continuation_eq_one (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign 1 χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (hcop : IsCoprime 𝔫₁.1 𝔫₂.1)
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F)) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    ∃ T0 : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (T0 z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (1 : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (T0 z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (1 : ℝ) → T0 z s = cuspSlashedT0 P 1 χ₁ χ₂ 𝒜' z s) ∧
      (∀ z, T0 z 0 =
        deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' *
          eisPVal P 1 χ₂ χ₁ 𝒜' (JSetCompl P 𝔫 𝔞₁ 𝒜') ∅ *
          (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
          (normFactor P 1 𝒜'.cl)⁻¹ *
          (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)) := by
  let T0 : HilbertHalfSpace F → ℂ → ℂ := fun z s ↦
    cuspT0PreFactor P χ₁ χ₂ 𝒜' z s * eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') (2 * s)
  obtain ⟨_, hL⟩ := exists_eulerDepletedL_continuation (F := F)
  have hLdiff : DifferentiableOn ℂ (eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜')) ({(1 : ℂ)}ᶜ) :=
    (hL _ (cuspT0Char P χ₁ χ₂ 𝒜')).1
  let U : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re}
  let S : Set ℂ := U \ {1 - (1 : ℂ) / 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpre_diff : ∀ z, DifferentiableOn ℂ (cuspT0PreFactor P χ₁ χ₂ 𝒜' z) U := fun z ↦ by
    let M : (FractionalIdeal (𝓞 F)⁰ F)ˣ := cuspB P 𝒜' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
    have ht_ne : (((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
      exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t 𝒜'.cl))
    have hM_ne : (((FractionalIdeal.absNorm (M : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
      exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero M)
    have hp1 : Differentiable ℂ (fun s : ℂ ↦
        (((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - s)) :=
      ((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl ht_ne)
    have hp2 : Differentiable ℂ (fun s : ℂ ↦
        (((FractionalIdeal.absNorm (M : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-2 * s)) :=
      (differentiable_id.const_mul (-2)).const_cpow (Or.inl hM_ne)
    have hprod : DifferentiableOn ℂ (fun s : ℂ ↦ ∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im) U := by
      suffices ∀ s : Finset (InfinitePlace F),
          DifferentiableOn ℂ (fun x : ℂ ↦ ∏ w ∈ s, xiZeroCont 1 x (z w).im) U from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp [differentiableOn_const]
      | @insert w s hws ih =>
        simp_rw [Finset.prod_insert hws]
        exact (differentiableOn_xiZeroCont_eq_one (z w).im_pos).mul ih
    unfold cuspT0PreFactor
    dsimp only
    exact (((((((((differentiableOn_const _).mul hp1.differentiableOn).mul
      (differentiableOn_const _)).mul (differentiableOn_const _)).mul
      hp2.differentiableOn).mul (differentiableOn_const _)).mul
      (differentiableOn_const _)).mul (differentiableOn_const _)).mul hprod)
  have hL2_diff : DifferentiableOn ℂ (fun s : ℂ ↦ eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') (2 * s)) S := by
    refine hLdiff.comp (differentiable_id.const_mul 2).differentiableOn ?_
    intro s hs heq
    apply hs.2
    simp only [Set.mem_singleton_iff] at heq ⊢
    linear_combination heq / 2
  refine ⟨T0, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ((hpre_diff z).mono Set.sdiff_subset).mul hL2_diff
  · intro z
    have h0U : (0 : ℂ) ∈ U := by simp [U]
    have hpre0 : ContinuousAt (cuspT0PreFactor P χ₁ χ₂ 𝒜' z) 0 :=
      ((hpre_diff z).differentiableAt (hU_open.mem_nhds h0U)).continuousAt
    have hL0 : ContinuousAt (fun s : ℂ ↦ eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') (2 * s)) 0 := by
      have h0c : (0 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by simp
      have hLat : DifferentiableAt ℂ (eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜')) (2 * (0 : ℂ)) := by
        rw [mul_zero]
        exact hLdiff.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds h0c)
      exact (hLat.comp 0 (differentiableAt_id.const_mul 2)).continuousAt
    exact hpre0.mul hL0
  · intro z s hs hks
    exact (cuspSlashedT0_eq_one_rewrite P χ₁ χ₂ hsgn hprim hcop 𝒜' hdet hβ hδ z hs hks).symm
  · intro z
    dsimp only [T0]
    rw [mul_zero]
    exact cuspT0_eq_one_eval_zero P χ₁ χ₂ hsgn hprim hcop 𝒜' hdet hβ hδ z

end Lib.HilbertModularForms
