module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerZeroHolomorphy
import Lib.Speed
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Cusp boundedness and `GL₂⁺(F)` slash decomposition for individual `partialEis`
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma differentiableOn_xiZeroCont_all {k : ℤ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s ↦ xiZeroCont k s y) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hk1 : k = 1
  · subst hk1
    have hfun : (fun s ↦ xiZeroCont 1 s y) = fun s ↦ (-2 * (Real.pi : ℂ) * Complex.I) * ((2 * y : ℝ) : ℂ) ^ (-2 * s) *
        (Complex.Gamma (2 * s + 1) / (2 * Complex.Gamma (1 + s) ^ 2)) := by
      ext s; simp only [xiZeroCont, ↓reduceIte]; congr 1
      by_cases hs : s = 0
      · subst hs; simp [Complex.Gamma_one]
      · simp only [hs, ↓reduceIte]; rw [Complex.Gamma_add_one (2 * s) (mul_ne_zero two_ne_zero hs), sq,
          add_comm (1 : ℂ) s, Complex.Gamma_add_one s hs, show 2 * (s * Complex.Gamma s * (s * Complex.Gamma s)) =
            (2 * s) * (s * Complex.Gamma s * Complex.Gamma s) by ring, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hs)]
    rw [hfun]; intro s hs; have hsre : -(1 / 4 : ℝ) < s.re := hs
    have hpow := (differentiableAt_id.const_mul (-2)).const_cpow (Or.inl hy2) (x := s)
    have hnum := (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s ((differentiableAt_id.const_mul 2).add_const 1)
    have hden := (((Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s ((differentiableAt_const 1).add differentiableAt_id)).pow 2).const_mul 2
    exact ((hpow.const_mul _).mul (hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)))))).differentiableWithinAt
  · have hk2 : 2 ≤ k := by omega
    have hfun : (fun s ↦ xiZeroCont k s y) = fun s ↦ (-Complex.I) ^ k * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
        Complex.Gamma ((k : ℂ) + 2 * s - 1) * (Complex.Gamma ((k : ℂ) + s))⁻¹ * (Complex.Gamma s)⁻¹ := by
      ext s; simp only [xiZeroCont, hk1, ↓reduceIte, div_eq_mul_inv, mul_inv]; ring
    rw [hfun]; intro s hs; have hsre : -(1 / 4 : ℝ) < s.re := hs
    have hpow := ((differentiableAt_const (1 - (k : ℂ))).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2) (x := s)
    have hgam1 := (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m, show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]).comp s
      (((differentiableAt_const (k : ℂ)).add (differentiableAt_id.const_mul 2)).sub_const 1)
    exact ((((hpow.const_mul _).mul hgam1).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp s ((differentiableAt_const (k : ℂ)).add differentiableAt_id))).mul
      Complex.differentiable_one_div_Gamma.differentiableAt).differentiableWithinAt

private def xiZeroDivS (y : ℝ) (s : ℂ) : ℂ :=
  (-Complex.I) ^ (2 : ℤ) * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (2 : ℂ) - 2 * s) *
    Complex.Gamma ((2 : ℂ) + 2 * s - 1) * (Complex.Gamma ((2 : ℂ) + s))⁻¹ * (Complex.Gamma (s + 1))⁻¹

private lemma xiZeroCont_two_eq (y : ℝ) (s : ℂ) : xiZeroCont 2 s y = s * xiZeroDivS y s := by
  by_cases hs : s = 0
  · subst hs; simp [xiZeroCont, Complex.Gamma_zero]
  · simp only [xiZeroCont, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, xiZeroDivS, Int.cast_ofNat]; rw [Complex.Gamma_add_one s hs]; field_simp [hs]

private lemma differentiableOn_xiZeroDivS {y : ℝ} (hy : 0 < y) : DifferentiableOn ℂ (xiZeroDivS y) {s : ℂ | -(1 / 4 : ℝ) < s.re} := fun s hs ↦ by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity); have hsre : -(1 / 4 : ℝ) < s.re := hs
  have hpow := ((differentiableAt_const (1 - (2 : ℂ))).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2) (x := s)
  have hgam1 := (Complex.differentiableAt_Gamma _ fun m h ↦ by have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s (((differentiableAt_const (2 : ℂ)).add (differentiableAt_id.const_mul 2)).sub_const 1)
  exact (((((hpow.const_mul ((-Complex.I) ^ (2 : ℤ) * (2 * (Real.pi : ℂ)))).mul hgam1).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp s ((differentiableAt_const (2 : ℂ)).add differentiableAt_id))).mul (Complex.differentiable_one_div_Gamma.differentiableAt.comp s (differentiableAt_id.add_const 1))) : DifferentiableAt ℂ (xiZeroDivS y) s).differentiableWithinAt

private lemma differentiable_of_mul_sub {p : ℂ} {Z W : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z ({p}ᶜ))
    (hW : DifferentiableAt ℂ W p) (hWZ : ∀ s : ℂ, s ≠ p → W s = (s - p) * Z s) : Differentiable ℂ W := fun s ↦ by
  by_cases hs : s = p
  · exact hs ▸ hW
  · exact ((differentiableAt_id.sub_const p).mul (hZ.differentiableAt (isOpen_compl_singleton.mem_nhds hs))).congr_of_eventuallyEq (eventually_nhds_iff.mpr ⟨{p}ᶜ, fun x hx ↦ hWZ x hx, isOpen_compl_singleton, hs⟩)

/-- Every individual `partialEis` continues analytically on `{Re s > -1/4} \ {1 - k/2}`, is
continuous at `s = 0`, and its `s = 0` value is `=O[atImInfty] 1`. -/
theorem partialEis_cont_and_isBigO_atImInfty {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ G : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (G z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (G z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → G z s = partialEis k U L₁ L₂ u₀ v₀ z s) ∧
      (fun z ↦ G z 0) =O[atImInfty] (fun _ ↦ (1 : ℂ)) := by
  classical
  let p : ℂ := (1 - (k : ℂ)) / 2
  obtain ⟨c_res, hc_odd, h_unif⟩ := exists_orbitZetaSum_continuation_uniform hk hU hUk L₂
  obtain ⟨Z₂, W₂, hZ₂, hW₂, hWZ₂, hWp₂, hEq₂⟩ := h_unif v₀ hU2
  obtain ⟨Z₁, W₁, hZ₁, hW₁, hWZ₁, hEq₁⟩ := exists_orbitZetaSum_continuation hk hU hUk hU1
  have hW₂_diff := differentiable_of_mul_sub hZ₂ hW₂ hWZ₂; have hW₁_diff := differentiable_of_mul_sub hZ₁ hW₁ hWZ₁
  let U₀ : ℂ → ℂ := fun s ↦ if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then (if k = 1 then dslope W₂ 0 s else Z₂ s) else 0
  let T₀ : HilbertHalfSpace F → ℂ → ℂ := fun z s ↦ if k = 2 then
      (idealCovolume L₂ : ℂ)⁻¹ * (s ^ (Fintype.card (InfinitePlace F) - 1) * ∏ w : InfinitePlace F, xiZeroDivS (z w).im s) * W₁ (s - 1 / 2)
    else (idealCovolume L₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * Z₁ (s - 1 / 2)
  have hprod_diff : ∀ (g : InfinitePlace F → ℂ → ℂ), (∀ w, DifferentiableOn ℂ (g w) {s : ℂ | -(1 / 4 : ℝ) < s.re}) →
      DifferentiableOn ℂ (fun s ↦ ∏ w : InfinitePlace F, g w s) {s : ℂ | -(1 / 4 : ℝ) < s.re} := fun g hg ↦ by
    rw [show (fun s ↦ ∏ w : InfinitePlace F, g w s) = ∏ w ∈ Finset.univ, g w by ext s; simp [Finset.prod_apply]]
    exact Finset.prod_induction _ (fun f ↦ DifferentiableOn ℂ f {s : ℂ | -(1 / 4 : ℝ) < s.re}) (fun _ _ ha hb ↦ ha.mul hb) (differentiableOn_const 1) fun w _ ↦ hg w
  have hopen : IsOpen {s : ℂ | -(1 / 4 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re; have h0mem : (0 : ℂ) ∈ {s : ℂ | -(1 / 4 : ℝ) < s.re} := by simp
  refine ⟨fun z s ↦ U₀ s + T₀ z s + partialEisNonconstCont k U L₁ L₂ u₀ v₀ z s, ?_, ?_, ?_, ?_⟩
  · have hU₀_diff : DifferentiableOn ℂ U₀ {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
      dsimp only [U₀]; split_ifs with hu₀ hk1
      · exact ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hW₂_diff.differentiableOn).mono (Set.subset_univ _)
      · refine hZ₂.mono fun s hs hsp ↦ ?_; have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have hsre : -(1 / 4 : ℝ) < s.re := hs; rw [hsp] at hsre; simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.intCast_re] at hsre; linarith
      · exact differentiableOn_const 0
    intro z; have hT₀_diff : DifferentiableOn ℂ (T₀ z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}) := by
      dsimp only [T₀]; split_ifs with hk2
      · exact ((((differentiableOn_id.pow _).mul (hprod_diff _ fun w ↦ differentiableOn_xiZeroDivS (z w).im_pos)).const_mul _).mul
          (hW₁_diff.comp (differentiable_id.sub_const _)).differentiableOn).mono Set.sdiff_subset
      · exact (((hprod_diff _ fun w ↦ differentiableOn_xiZeroCont_all hk (z w).im_pos).mono Set.sdiff_subset).const_mul _).mul
          (hZ₁.comp (differentiable_id.sub_const _).differentiableOn fun s hs hsp ↦ hs.2 <| by
            simp only [Set.mem_singleton_iff] at hsp ⊢; rw [show (1 - (k : ℂ) / 2 : ℂ) = p + 1 / 2 by dsimp [p]; ring]; linear_combination hsp)
    exact ((hU₀_diff.mono Set.sdiff_subset).add hT₀_diff).add ((differentiableOn_partialEisNonconstCont hk hU hUk hU1 hU2 z).mono Set.sdiff_subset)
  · have hU₀_cont : ContinuousAt U₀ 0 := by
      dsimp only [U₀]; split_ifs with hu₀ hk1
      · exact ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hW₂_diff.differentiableOn).continuousOn.continuousAt Filter.univ_mem
      · refine hZ₂.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds fun h0p ↦ ?_)
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have hre := congrArg Complex.re h0p; simp only [Complex.zero_re, Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.intCast_re] at hre; linarith
      · exact continuousAt_const
    intro z; have hT₀_cont : ContinuousAt (T₀ z) 0 := by
      dsimp only [T₀]; split_ifs with hk2
      · exact (((continuousAt_id.pow _).mul ((hprod_diff _ fun w ↦ differentiableOn_xiZeroDivS (z w).im_pos).differentiableAt
          (hopen.mem_nhds h0mem)).continuousAt).const_mul _).mul (hW₁_diff.comp (differentiable_id.sub_const _)).continuous.continuousAt
      · have hne : (0 : ℂ) - 1 / 2 ≠ (1 - (k : ℂ)) / 2 := fun h ↦ hk2 (by exact_mod_cast (by linear_combination 2 * h : (k : ℂ) = 2))
        exact ((((hprod_diff _ fun w ↦ differentiableOn_xiZeroCont_all hk (z w).im_pos).differentiableAt (hopen.mem_nhds h0mem)).continuousAt).const_mul _).mul
          ((hZ₁.differentiableAt (isOpen_compl_singleton.mem_nhds hne)).comp 0 (differentiableAt_id.sub_const _)).continuousAt
    exact (hU₀_cont.add hT₀_cont).add ((differentiableOn_partialEisNonconstCont hk hU hUk hU1 hU2 z).differentiableAt (hopen.mem_nhds h0mem)).continuousAt
  · intro z s hs hks; dsimp only; rw [partialEis_eq_orbitZeta_add_nonconst hk hU hUk hU1 hU2 z hs hks]
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hks1 : 1 < 2 * s.re + (k : ℝ) := by linarith
    have hks_sub : 1 < 2 * (s - 1 / 2).re + (k : ℝ) := by simp; linarith
    have hU₀_eq : U₀ s = if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ s else 0 := by
      dsimp only [U₀]; split_ifs with hu₀ hk1
      · have hp0 : (1 - (k : ℂ)) / 2 = 0 := by simp [hk1]
        have hWp0 : W₂ 0 = 0 := by rw [hp0] at hWp₂; exact hWp₂.trans (hc_odd (hk1 ▸ odd_one))
        rw [dslope_of_ne _ hs0, slope_def_field, hWp0, sub_zero, sub_zero, hWZ₂ s (by rwa [hp0]), hp0, sub_zero, mul_div_cancel_left₀ _ hs0, hEq₂ s hks1]
      · rw [hEq₂ s hks1]
      · rfl
    have hT₀_eq : T₀ z s = (idealCovolume L₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * orbitZetaSum k U L₁ u₀ (s - 1 / 2) := by
      dsimp only [T₀]; split_ifs with hk2
      · subst hk2; have hprod : ∏ w : InfinitePlace F, xiZeroCont 2 s (z w).im =
            s ^ (Fintype.card (InfinitePlace F) - 1) * (∏ w : InfinitePlace F, xiZeroDivS (z w).im s) * s := by
          simp_rw [xiZeroCont_two_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          (conv_lhs => rw [(Nat.sub_add_cancel Fintype.card_pos).symm, pow_succ]); ring
        have hW : s * Z₁ (s - 1 / 2) = W₁ (s - 1 / 2) := by rw [hWZ₁ (s - 1 / 2) (fun h ↦ hs0 (by linear_combination h))]; ring_nf
        rw [hprod, ← hEq₁ (s - 1 / 2) hks_sub, ← hW]; ring
      · rw [hEq₁ (s - 1 / 2) hks_sub]
    rw [hU₀_eq, hT₀_eq]
  · have hU₀_bd : (fun _ : HilbertHalfSpace F ↦ U₀ 0) =O[atImInfty] (fun _ ↦ (1 : ℂ)) :=
      Asymptotics.isBigO_iff.mpr ⟨‖U₀ 0‖, Eventually.of_forall fun _ ↦ by simp⟩
    have hN_bd : (fun z ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0) =O[atImInfty] (fun _ ↦ (1 : ℂ)) :=
      Asymptotics.isBigO_iff.mpr ⟨1, (Metric.tendsto_nhds.mp (isHolomorphic_partialEisNonconstCont_zero hk hU hUk hU1 hU2).2 1 zero_lt_one).mono
        fun z hz ↦ by simpa [Real.norm_eq_abs] using hz.le⟩
    have hT₀_bd : (fun z ↦ T₀ z 0) =O[atImInfty] (fun _ ↦ (1 : ℂ)) := by
      by_cases hk2 : k = 2
      · subst hk2; have hev1 : ∀ᶠ z in atImInfty, ∀ w : InfinitePlace F, (1 : ℝ) ≤ (z w).im := Filter.eventually_all.mpr fun w ↦
          (Filter.tendsto_pi.mp (Filter.tendsto_comap : Tendsto (fun z : HilbertHalfSpace F ↦ fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop)) w).eventually_ge_atTop 1
        let Cw : ℝ := ‖(-Complex.I) ^ (2 : ℤ) * (2 * (Real.pi : ℂ))‖ * ‖Complex.Gamma 1‖ * ‖(Complex.Gamma 2)⁻¹‖ * ‖(Complex.Gamma 1)⁻¹‖
        refine Asymptotics.isBigO_iff.mpr ⟨‖(idealCovolume L₂ : ℂ)⁻¹‖ * (Cw ^ Fintype.card (InfinitePlace F)) * ‖W₁ (0 - 1 / 2)‖, hev1.mono fun z hz ↦ ?_⟩
        have hdiv : ∀ w : InfinitePlace F, ‖xiZeroDivS (z w).im 0‖ ≤ Cw := fun w ↦ by
          have hpow : ‖((2 * (z w).im : ℝ) : ℂ) ^ (1 - (2 : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hz w])]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hz w]) (by simp)
          simp only [xiZeroDivS, mul_zero, sub_zero, zero_add]; rw [show (2 : ℂ) + 0 - 1 = 1 by ring, show (2 : ℂ) + 0 = 2 by ring, norm_mul, norm_mul, norm_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by dsimp [Cw]; ring)
        have h0pow : ‖((0 : ℂ) ^ (Fintype.card (InfinitePlace F) - 1))‖ ≤ 1 := by
          rcases Nat.eq_zero_or_pos (Fintype.card (InfinitePlace F) - 1) with h0 | hpos <;> [simp [h0]; simp [zero_pow hpos.ne']]
        have hprod : ‖∏ w : InfinitePlace F, xiZeroDivS (z w).im 0‖ ≤ Cw ^ Fintype.card (InfinitePlace F) := by
          rw [norm_prod]; exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hdiv w).trans_eq (by rw [Finset.prod_const, Finset.card_univ])
        simp only [T₀, ↓reduceIte, norm_mul, norm_one, mul_one]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul h0pow hprod (norm_nonneg _) zero_le_one) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
      · by_cases hk1 : k = 1
        · subst hk1; refine Asymptotics.isBigO_iff.mpr ⟨‖(idealCovolume L₂ : ℂ)⁻¹ * ((-(Real.pi : ℂ) * Complex.I) ^ Fintype.card (InfinitePlace F)) * Z₁ (0 - 1 / 2)‖, Eventually.of_forall fun z ↦ ?_⟩
          simp only [T₀, show (1 : ℤ) ≠ 2 by decide, ↓reduceIte, show ∀ w : InfinitePlace F, xiZeroCont 1 0 (z w).im = -(Real.pi : ℂ) * Complex.I from fun w ↦ by simp [xiZeroCont]; ring, Finset.prod_const, Finset.card_univ]; simp
        · refine Asymptotics.isBigO_iff.mpr ⟨0, Eventually.of_forall fun z ↦ ?_⟩
          obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
          simp only [T₀, hk2, ↓reduceIte]; rw [Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [xiZeroCont, hk1, Complex.Gamma_zero])]; simp
    exact (hU₀_bd.add hT₀_bd).add hN_bd

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma inCosetPair_unit_smul {U : Subgroup (𝓞 F)ˣ} {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    {ε : (𝓞 F)ˣ} (hε : ε ∈ U) {p : F × F} (hp : inCosetPair L₁ L₂ u₀ v₀ p) :
    inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2) :=
  ⟨by rw [show ((ε : 𝓞 F) : F) * p.1 - u₀ = ((ε : 𝓞 F) : F) * (p.1 - u₀) + (((ε : 𝓞 F) : F) - 1) * u₀ by ring]; exact (L₁.1 : Submodule (𝓞 F) F).add_mem (by simpa [Algebra.smul_def] using (L₁.1 : Submodule (𝓞 F) F).smul_mem (ε : 𝓞 F) hp.1) (hU1 ε hε),
   by rw [show ((ε : 𝓞 F) : F) * p.2 - v₀ = ((ε : 𝓞 F) : F) * (p.2 - v₀) + (((ε : 𝓞 F) : F) - 1) * v₀ by ring]; exact (L₂.1 : Submodule (𝓞 F) F).add_mem (by simpa [Algebra.smul_def] using (L₂.1 : Submodule (𝓞 F) F).smul_mem (ε : 𝓞 F) hp.2) (hU2 ε hε)⟩

private lemma partialEis_subgroup_index {k : ℤ} {U U' : Subgroup (𝓞 F)ˣ} (hle : U' ≤ U) (hU : U.FiniteIndex)
    (hU' : U'.FiniteIndex) (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    partialEis k U' L₁ L₂ u₀ v₀ z s = ((U'.subgroupOf U).index : ℂ) * partialEis k U L₁ L₂ u₀ v₀ z s := by
  let _ : MulAction U (F × F) := diagUnitAction U; let _ : MulAction U' (F × F) := diagUnitAction U'; classical
  let Q := Quotient (MulAction.orbitRel U (F × F)); let Q' := Quotient (MulAction.orbitRel U' (F × F))
  let f : Q → ℂ := fun q ↦ if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) then eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z else 0
  let f' : Q' → ℂ := fun q' ↦ if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 z else 0
  have hf' : Summable f' := Summable.of_norm ((summable_partialEis hU' (fun ε hε ↦ hUk ε (hle hε)) L₁ L₂ u₀ v₀ z hs).congr fun q' ↦ by dsimp only [f']; split_ifs <;> simp)
  let π : Q' → Q := Quotient.map id fun p₁ p₂ ⟨ε, hε⟩ ↦ ⟨⟨ε.1, hle ε.2⟩, hε⟩
  have hπ_out : ∀ q' : Q', (⟦Quotient.out q'⟧ : Q) = π q' := fun q' ↦ (Quotient.map_mk id _ (Quotient.out q')).symm.trans (congrArg (Quotient.map id _) (Quotient.out_eq q'))
  have hf'_fiber : ∀ q' : Q', f' q' = f (π q') := fun q' ↦ by
    dsimp only [f', f]; rw [← hπ_out q']; obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq (⟦Quotient.out q'⟧ : Q))
    rw [show Quotient.out (⟦Quotient.out q'⟧ : Q) = (((ε.1 : 𝓞 F) : F) * (Quotient.out q').1, ((ε.1 : 𝓞 F) : F) * (Quotient.out q').2) from hε.symm, eisTerm_unit_smul (hUk ε.1 ε.2)]
    simp only [show inCosetPair L₁ L₂ u₀ v₀ (((ε.1 : 𝓞 F) : F) * (Quotient.out q').1, ((ε.1 : 𝓞 F) : F) * (Quotient.out q').2) ↔
      inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q') from ⟨fun h ↦ by simpa [← mul_assoc] using inCosetPair_unit_smul hU1 hU2 ε⁻¹.2 h, inCosetPair_unit_smul hU1 hU2 ε.2⟩]
  have _ : Finite (U ⧸ U'.subgroupOf U) := @Subgroup.finite_quotient_of_finiteIndex _ _ (U'.subgroupOf U) inferInstance; let _ : Fintype (U ⧸ U'.subgroupOf U) := Fintype.ofFinite _
  have hfib : ∀ q : Q, (∑' q' : {q' : Q' // π q' = q}, f' q'.1) = ((U'.subgroupOf U).index : ℂ) * f q := fun q ↦ by
    simp_rw [show ∀ q' : {q' : Q' // π q' = q}, f' q'.1 = f q from fun q' ↦ (hf'_fiber q'.1).trans (congrArg f q'.2)]
    by_cases h0 : Quotient.out q = (0, 0)
    · simp [f, h0, eisTerm]
    · let p₀ := Quotient.out q
      have hex_u : ∀ q' : {q' : Q' // π q' = q}, ∃ u : U, (((u.1 : 𝓞 F) : F) * p₀.1, ((u.1 : 𝓞 F) : F) * p₀.2) = Quotient.out q'.1 :=
        fun q' ↦ Quotient.exact (show (⟦Quotient.out q'.1⟧ : Q) = ⟦p₀⟧ by rw [hπ_out, q'.2, Quotient.out_eq])
      let e : U ⧸ U'.subgroupOf U ≃ {q' : Q' // π q' = q} :=
        { toFun := Quotient.lift (fun u : U ↦ ⟨⟦(((u.1 : 𝓞 F) : F) * p₀.1, ((u.1 : 𝓞 F) : F) * p₀.2)⟧,
            (Quotient.sound (show (MulAction.orbitRel U (F × F)).r (((u.1 : 𝓞 F) : F) * p₀.1, ((u.1 : 𝓞 F) : F) * p₀.2) p₀ from ⟨u, rfl⟩)).trans (Quotient.out_eq q)⟩)
            fun u₁ u₂ hu ↦ Subtype.ext <| Quotient.sound <| by
              refine ⟨⟨(u₂⁻¹ * u₁ : U).1, (U'.subgroupOf U).inv_mem ((QuotientGroup.leftRel_apply (s := U'.subgroupOf U)).mp hu)⟩, ?_⟩
              have hu12 : (u₂⁻¹ * u₁ : U).1 * u₂.1 = u₁.1 := by rw [show (u₂⁻¹ * u₁ : U).1 = u₂.1⁻¹ * u₁.1 from rfl, mul_comm u₂.1⁻¹ u₁.1, mul_assoc, inv_mul_cancel, mul_one]
              ext <;> change ((u₂⁻¹ * u₁ : U).1 : 𝓞 F) • (((u₂.1 : 𝓞 F) : F) * _) = ((u₁.1 : 𝓞 F) : F) * _ <;>
                rw [Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul, hu12]
          invFun := fun q' ↦ (hex_u q').choose
          left_inv := Quotient.ind fun u ↦ by
            let q' : Q' := ⟦(((u.1 : 𝓞 F) : F) * p₀.1, ((u.1 : 𝓞 F) : F) * p₀.2)⟧
            let hq' : π q' = q := (Quotient.sound (show (MulAction.orbitRel U (F × F)).r (((u.1 : 𝓞 F) : F) * p₀.1, ((u.1 : 𝓞 F) : F) * p₀.2) p₀ from ⟨u, rfl⟩)).trans (Quotient.out_eq q)
            let u₁ := (hex_u ⟨q', hq'⟩).choose; obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq q'); have hmul := hε.trans (hex_u ⟨q', hq'⟩).choose_spec.symm
            have h1 := congrArg Prod.fst hmul; have h2 := congrArg Prod.snd hmul
            change ((ε.1 : 𝓞 F) : F) * (((u.1 : 𝓞 F) : F) * p₀.1) = ((u₁.1 : 𝓞 F) : F) * p₀.1 at h1; change ((ε.1 : 𝓞 F) : F) * (((u.1 : 𝓞 F) : F) * p₀.2) = ((u₁.1 : 𝓞 F) : F) * p₀.2 at h2
            have hcoef : ((ε.1 : 𝓞 F) : F) * ((u.1 : 𝓞 F) : F) = ((u₁.1 : 𝓞 F) : F) := by
              by_cases hp1 : p₀.1 = 0
              · exact mul_right_cancel₀ (fun hp2 ↦ h0 (Prod.ext hp1 hp2)) (by rw [mul_assoc, h2])
              · exact mul_right_cancel₀ hp1 (by rw [mul_assoc, h1])
            have heq_u : ε.1 * u.1 = u₁.1 := Units.ext <| IsFractionRing.injective (𝓞 F) F <|
              show algebraMap (𝓞 F) F ↑(ε.1 * u.1) = algebraMap (𝓞 F) F ↑u₁.1 by rw [Units.val_mul, map_mul]; exact hcoef
            exact Quotient.sound ((QuotientGroup.leftRel_apply (s := U'.subgroupOf U)).mpr (show u₁.1⁻¹ * u.1 ∈ U' by
              rw [← heq_u, mul_inv_rev, mul_comm u.1⁻¹ _, mul_assoc, inv_mul_cancel, mul_one]; exact U'.inv_mem ε.2))
          right_inv := fun q' ↦ Subtype.ext <| by change (⟦((((hex_u q').choose.1 : 𝓞 F) : F) * p₀.1, (((hex_u q').choose.1 : 𝓞 F) : F) * p₀.2)⟧ : Q') = q'.1; rw [(hex_u q').choose_spec, Quotient.out_eq] }
      rw [← e.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  have hf_sum : Summable f := Summable.of_norm ((summable_partialEis hU hUk L₁ L₂ u₀ v₀ z hs).congr fun q ↦ by dsimp only [f]; split_ifs <;> simp)
  have hsig := ((Equiv.sigmaFiberEquiv π).tsum_eq f').symm
  change (∑' q' : Q', f' q') = ((U'.subgroupOf U).index : ℂ) * ∑' q : Q, f q
  rw [hsig]; change (∑' p : (b : Q) × { x : Q' // π x = b }, (f' ∘ Equiv.sigmaFiberEquiv π) p) = _
  rw [(hf'.comp_injective (Equiv.sigmaFiberEquiv π).injective).tsum_sigma' fun q ↦ hf'.comp_injective Subtype.coe_injective]
  change (∑' (b : Q) (c : { x : Q' // π x = b }), f' c.1) = _; rw [tsum_congr hfib, hf_sum.tsum_mul_left]

omit [NumberField.IsTotallyReal F] in
private lemma exists_den_mul_le {x : F} {R L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} :
    ∃ d : (𝓞 F)⁰, FractionalIdeal.spanSingleton (𝓞 F)⁰ ((d : 𝓞 F) : F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (R : FractionalIdeal (𝓞 F)⁰ F) ≤ (L : FractionalIdeal (𝓞 F)⁰ F) := by
  let J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (R : FractionalIdeal (𝓞 F)⁰ F) * ((L⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨d, hd0, hdmem⟩ := J.2
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((d : 𝓞 F) : F) * J ≤ 1 := FractionalIdeal.mul_le.mpr fun a ha b hb ↦ by
    rw [FractionalIdeal.mem_spanSingleton] at ha; obtain ⟨r, rfl⟩ := ha; obtain ⟨y, hy⟩ := hdmem b hb; rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def d b, ← hy, ← map_mul]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r * y, rfl⟩
  exact ⟨⟨d, hd0⟩, by simpa only [J, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, one_mul] using mul_le_mul_of_nonneg_right hle1 (FractionalIdeal.zero_le (L : FractionalIdeal (𝓞 F)⁰ F))⟩

/-- For any `γ ∈ GL₂⁺(F)`, `slashSpectral k s γ (partialEis k U L₁ L₂ u₀ v₀ · s)` decomposes into
a finite sum of `partialEis` over a shrunken lattice `(L₁', L₂')` and finite-index `U' ≤ U`. -/
theorem partialEis_slash_eq_finset_sum {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    ∃ (U' : Subgroup (𝓞 F)ˣ) (_hle : U' ≤ U) (_hU' : U'.FiniteIndex)
      (L₁' L₂' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (S : Finset (F × F)),
      (∀ p ∈ S, ∀ ε ∈ U',
        (((ε : 𝓞 F) : F) - 1) * p.1 ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) ∧
        (((ε : 𝓞 F) : F) - 1) * p.2 ∈ (L₂' : FractionalIdeal (𝓞 F)⁰ F)) ∧
      ∀ (z : HilbertHalfSpace F) {s : ℂ}, 2 < 2 * s.re + (k : ℝ) →
        slashSpectral k s γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w s) z =
          detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
            ((U'.subgroupOf U).index : ℂ)⁻¹ *
            ∑ p ∈ S, partialEis k U' L₁' L₂' p.1 p.2 z s := by
  let _ := hk; classical
  let mulR : GL (Fin 2) F → F × F → F × F := fun g p ↦
    (p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 0, p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 1)
  have hmulR_assoc : ∀ g₁ g₂ p, mulR g₂ (mulR g₁ p) = mulR (g₁ * g₂) p := fun g₁ g₂ p ↦ by ext <;> simp [mulR, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let I₁ := Units.mk0 ((L₁ : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀) fun hb ↦ (Units.ne_zero L₁) (le_bot_iff.mp (le_sup_left.trans hb.le))
  let I₂ := Units.mk0 ((L₂ : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ v₀) fun hb ↦ (Units.ne_zero L₂) (le_bot_iff.mp (le_sup_left.trans hb.le))
  let g00 := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let g01 := (γ : Matrix (Fin 2) (Fin 2) F) 0 1; let g10 := (γ : Matrix (Fin 2) (Fin 2) F) 1 0; let g11 := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let R := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ g00 * (I₁ : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ g10 * (I₂ : FractionalIdeal (𝓞 F)⁰ F) ⊔
    FractionalIdeal.spanSingleton (𝓞 F)⁰ g01 * (I₁ : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ g11 * (I₂ : FractionalIdeal (𝓞 F)⁰ F) ⊔ 1) fun hb ↦ one_ne_zero (le_bot_iff.mp (le_sup_right.trans hb.le))
  have hmulR_R : ∀ p : F × F, inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ p) → p.1 ∈ (R : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2 ∈ (R : FractionalIdeal (𝓞 F)⁰ F) := fun p hp ↦ by
    let q := mulR γ⁻¹ p
    have hq1 : q.1 ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := by rw [show q.1 = (q.1 - u₀) + u₀ by ring]; exact (I₁.1 : Submodule (𝓞 F) F).add_mem (Submodule.mem_sup_left hp.1) (Submodule.mem_sup_right (FractionalIdeal.mem_spanSingleton_self _ u₀))
    have hq2 : q.2 ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by rw [show q.2 = (q.2 - v₀) + v₀ by ring]; exact (I₂.1 : Submodule (𝓞 F) F).add_mem (Submodule.mem_sup_left hp.2) (Submodule.mem_sup_right (FractionalIdeal.mem_spanSingleton_self _ v₀))
    have hpq : mulR γ q = p := by rw [hmulR_assoc, inv_mul_cancel]; ext <;> simp [mulR]
    have hm : ∀ (g : F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {y : F}, y ∈ (I : FractionalIdeal (𝓞 F)⁰ F) → y * g ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ g * (I : FractionalIdeal (𝓞 F)⁰ F) :=
      fun g I {y} hy ↦ by rw [mul_comm y g]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ g) hy
    exact ⟨(congrArg Prod.fst hpq).symm ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (hm g00 I₁ hq1)))))
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (hm g10 I₂ hq2))))),
      (congrArg Prod.snd hpq).symm ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (hm g01 I₁ hq1)))) (Submodule.mem_sup_left (Submodule.mem_sup_right (hm g11 I₂ hq2)))⟩
  obtain ⟨d₁, hd₁⟩ := exists_den_mul_le (x := ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0) (R := R) (L := L₁); obtain ⟨d₂, hd₂⟩ := exists_den_mul_le (x := ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0) (R := R) (L := L₁)
  obtain ⟨d₃, hd₃⟩ := exists_den_mul_le (x := ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) (R := R) (L := L₂); obtain ⟨d₄, hd₄⟩ := exists_den_mul_le (x := ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1) (R := R) (L := L₂)
  let d : (𝓞 F)⁰ := d₁ * d₂ * d₃ * d₄; let 𝔪 : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {(d : 𝓞 F)}, mem_nonZeroDivisors_of_ne_zero (by simp [nonZeroDivisors.ne_zero d.2])⟩
  let M : (FractionalIdeal (𝓞 F)⁰ F)ˣ := R * FractionalIdeal.mk0 F 𝔪
  have hMR : (M : FractionalIdeal (𝓞 F)⁰ F) ≤ (R : FractionalIdeal (𝓞 F)⁰ F) := by rw [Units.val_mul, FractionalIdeal.coe_mk0]; simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔪.1)) (FractionalIdeal.zero_le _)
  have hmul_sub : ∀ {x y : F} {L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {di : (𝓞 F)⁰}, di ∣ d → FractionalIdeal.spanSingleton (𝓞 F)⁰ ((di : 𝓞 F) : F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (R : FractionalIdeal (𝓞 F)⁰ F) ≤
        (L : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (M : FractionalIdeal (𝓞 F)⁰ F) → y * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := fun {x y L di} ⟨t, ht⟩ hle hy ↦ by
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((d : 𝓞 F) : F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((di : 𝓞 F) : F) := FractionalIdeal.spanSingleton_le_iff_mem.mpr (by
      rw [show ((d : 𝓞 F) : F) = ((t : 𝓞 F) : F) * ((di : 𝓞 F) : F) by rw [← map_mul, mul_comm]; exact congrArg (algebraMap (𝓞 F) F) (congrArg Subtype.val ht)]
      exact Submodule.smul_mem _ (t : 𝓞 F) (FractionalIdeal.mem_spanSingleton_self _ _))
    have hle' : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (M : FractionalIdeal (𝓞 F)⁰ F) ≤ (L : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_span_singleton, show FractionalIdeal.spanSingleton (𝓞 F)⁰ x * ((R : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ ((d : 𝓞 F) : F)) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((d : 𝓞 F) : F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (R : FractionalIdeal (𝓞 F)⁰ F) by ac_rfl]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsp (FractionalIdeal.zero_le _)) (FractionalIdeal.zero_le _)).trans hle
    rw [mul_comm y x]; exact hle' (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy)
  have hmulR_inv_M : ∀ x y : F, x ∈ (M : FractionalIdeal (𝓞 F)⁰ F) → y ∈ (M : FractionalIdeal (𝓞 F)⁰ F) → (mulR γ⁻¹ (x, y)).1 ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ (mulR γ⁻¹ (x, y)).2 ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun x y hx hy ↦ ⟨(L₁.1 : Submodule (𝓞 F) F).add_mem (hmul_sub ⟨d₂ * d₃ * d₄, by dsimp [d]; ac_rfl⟩ hd₁ hx) (hmul_sub ⟨d₁ * d₃ * d₄, by dsimp [d]; ac_rfl⟩ hd₂ hy),
      (L₂.1 : Submodule (𝓞 F) F).add_mem (hmul_sub ⟨d₁ * d₂ * d₄, by dsimp [d]; ac_rfl⟩ hd₃ hx) (hmul_sub ⟨d₁ * d₂ * d₃, by dsimp [d]; ac_rfl⟩ hd₄ hy)⟩
  have _ : Finite (fracQuot R M) := finite_fracQuot hMR; let _ : Fintype (fracQuot R M) := Fintype.ofFinite _
  let U' : Subgroup (𝓞 F)ˣ := U ⊓ eisUnits 𝔪 k; have hle : U' ≤ U := inf_le_left; have hU'_fin : U'.FiniteIndex := by have := eisUnits_finiteIndex 𝔪 k; infer_instance
  let S : Finset (F × F) := (Finset.univ.filter fun q : fracQuot R M × fracQuot R M ↦ inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ (fracQuotRep q.1, fracQuotRep q.2))).image fun q ↦ (fracQuotRep q.1, fracQuotRep q.2)
  refine ⟨U', hle, hU'_fin, M, M, S, fun p hp ε hε ↦ ?_, fun z s hs ↦ ?_⟩
  · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) := by rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]; exact ⟨(ε : 𝓞 F) - 1, hε.2.1, by simp⟩
    exact ⟨by rw [mul_comm, Units.val_mul]; exact FractionalIdeal.mul_mem_mul (Quotient.out q.1).2 hε1, by rw [mul_comm, Units.val_mul]; exact FractionalIdeal.mul_mem_mul (Quotient.out q.2).2 hε1⟩
  · let _ : MulAction U' (F × F) := diagUnitAction U'; let Q' := Quotient (MulAction.orbitRel U' (F × F))
    have hUk' : ∀ ε ∈ U', (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun ε hε ↦ hUk ε (hle hε)
    have hmulR_sub : ∀ g p₁ p₂, mulR g (p₁.1 - p₂.1, p₁.2 - p₂.2) = ((mulR g p₁).1 - (mulR g p₂).1, (mulR g p₁).2 - (mulR g p₂).2) := fun g p₁ p₂ ↦ by ext <;> simp [mulR] <;> ring
    have hpart : ∀ (x : F × F) (v : ℂ), (if inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ x) then v else 0) = ∑ p ∈ S, if inCosetPair M M p.1 p.2 x then v else 0 := fun x v ↦ by
      have hin_iff : ∀ p ∈ S, inCosetPair M M p.1 p.2 x → inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ x) := fun p hp hpx ↦ by
        obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hp; have hdiff := hmulR_inv_M _ _ hpx.1 hpx.2; rw [hmulR_sub γ⁻¹ x (fracQuotRep q.1, fracQuotRep q.2)] at hdiff
        exact ⟨by simpa [sub_sub_sub_cancel_right] using (L₁.1 : Submodule (𝓞 F) F).add_mem hdiff.1 (Finset.mem_filter.mp hqf).2.1,
               by simpa [sub_sub_sub_cancel_right] using (L₂.1 : Submodule (𝓞 F) F).add_mem hdiff.2 (Finset.mem_filter.mp hqf).2.2⟩
      by_cases hx : inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ x)
      · have hxR := hmulR_R x hx; let q₁ : fracQuot R M := Submodule.Quotient.mk ⟨x.1, hxR.1⟩; let q₂ : fracQuot R M := Submodule.Quotient.mk ⟨x.2, hxR.2⟩
        have hsub : ∀ {y : F} (hy : y ∈ (R : FractionalIdeal (𝓞 F)⁰ F)), y - fracQuotRep (Submodule.Quotient.mk ⟨y, hy⟩ : fracQuot R M) ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := fun hy ↦ by
          have hq := (Submodule.Quotient.eq _).mp (Quotient.out_eq (Submodule.Quotient.mk ⟨_, hy⟩ : fracQuot R M)).symm; rw [Submodule.mem_comap] at hq; simpa [fracQuotRep] using hq
        have hpx : inCosetPair M M (fracQuotRep q₁) (fracQuotRep q₂) x := ⟨hsub hxR.1, hsub hxR.2⟩
        have hpS : (fracQuotRep q₁, fracQuotRep q₂) ∈ S := Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hdiff := hmulR_inv_M _ _ hpx.1 hpx.2; rw [hmulR_sub γ⁻¹ x (fracQuotRep q₁, fracQuotRep q₂)] at hdiff
            exact ⟨by simpa using (L₁.1 : Submodule (𝓞 F) F).sub_mem hx.1 hdiff.1, by simpa using (L₂.1 : Submodule (𝓞 F) F).sub_mem hx.2 hdiff.2⟩⟩, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), Finset.sum_eq_single (fracQuotRep q₁, fracQuotRep q₂)]
        · simp [hpx]
        · intro p' hp' hne; simp only [ite_eq_right_iff]; intro hpx'; exfalso; obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hp'
          have hmk : ∀ {q : fracQuot R M} {y : F} (hy : y ∈ (R : FractionalIdeal (𝓞 F)⁰ F)), y - fracQuotRep q ∈ (M : FractionalIdeal (𝓞 F)⁰ F) → Submodule.Quotient.mk ⟨y, hy⟩ = q :=
            fun {q y} hy hsub' ↦ ((Submodule.Quotient.eq _).mpr (by simpa [Submodule.mem_comap, fracQuotRep] using hsub')).trans (Quotient.out_eq q)
          exact hne (by ext <;> [exact congrArg fracQuotRep (hmk hxR.1 hpx'.1).symm; exact congrArg fracQuotRep (hmk hxR.2 hpx'.2).symm])
        · exact fun hnot ↦ absurd hpS hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]; exact (Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun hpx ↦ (hx (hin_iff p hp hpx)).elim).symm
    have hcompat : ∀ (g : GL (Fin 2) F) (p₁ p₂ : F × F), (MulAction.orbitRel U' (F × F)).r p₁ p₂ → (MulAction.orbitRel U' (F × F)).r (mulR g p₁) (mulR g p₂) := fun g p₁ p₂ ⟨ε, hε⟩ ↦ ⟨ε, by
      rw [← hε]; change (((ε.1 : 𝓞 F) : F) * (mulR g p₂).1, ((ε.1 : 𝓞 F) : F) * (mulR g p₂).2) =
        mulR g (((ε.1 : 𝓞 F) : F) * p₂.1, ((ε.1 : 𝓞 F) : F) * p₂.2); ext <;> dsimp [mulR] <;> ring⟩
    let mapR : GL (Fin 2) F → Q' → Q' := fun g ↦ Quotient.map (mulR g) (hcompat g)
    let e : Q' ≃ Q' := ⟨mapR γ, mapR γ⁻¹,
      Quotient.ind fun p ↦ congrArg (Quotient.mk _) (by rw [hmulR_assoc, mul_inv_cancel]; ext <;> simp [mulR]),
      Quotient.ind fun p ↦ congrArg (Quotient.mk _) (by rw [hmulR_assoc, inv_mul_cancel]; ext <;> simp [mulR])⟩
    have hs1 : Summable fun q' : Q' ↦ if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 (γ • z) else 0 :=
      Summable.of_norm ((summable_partialEis hU'_fin hUk' L₁ L₂ u₀ v₀ (γ • z) hs).congr fun q' ↦ by split_ifs <;> simp)
    have hs2 : ∀ p ∈ S, Summable fun q' : Q' ↦ if inCosetPair M M p.1 p.2 (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 z else 0 :=
      fun p _ ↦ Summable.of_norm ((summable_partialEis hU'_fin hUk' M M p.1 p.2 z hs).congr fun q' ↦ by split_ifs <;> simp)
    let c := detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s)
    have hidx_ne : ((U'.subgroupOf U).index : ℂ) ≠ 0 := by exact_mod_cast (inferInstance : (U'.subgroupOf U).FiniteIndex).index_ne_zero
    let g_mid : Q' → ℂ := fun q' ↦ if inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ (Quotient.out q')) then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 z else 0
    have hs_mid : Summable g_mid := by dsimp only [g_mid]; simp_rw [hpart]; exact summable_sum hs2
    have hsum_comm : (∑' q' : Q', ∑ p ∈ S, if inCosetPair M M p.1 p.2 (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 z else 0) =
        ∑ p ∈ S, partialEis k U' M M p.1 p.2 z s := by
      clear hs1 hs_mid e; revert hs2; refine Finset.induction_on S (fun _ ↦ by simp) fun a t hat ih ht ↦ ?_
      simp_rw [Finset.sum_insert hat]; rw [(ht a (Finset.mem_insert_self _ _)).tsum_add (summable_sum fun p hp ↦ ht p (Finset.mem_insert_of_mem hp)), ih fun p hp ↦ ht p (Finset.mem_insert_of_mem hp)]; rfl
    have hslash_U' : slashSpectral k s γ (fun w ↦ partialEis k U' L₁ L₂ u₀ v₀ w s) z = c * ∑ p ∈ S, partialEis k U' M M p.1 p.2 z s := by
      calc slashSpectral k s γ (fun w ↦ partialEis k U' L₁ L₂ u₀ v₀ w s) z
          = ∑' q' : Q', automorphyFactorSpectral k s γ z * (if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q') then eisTerm k s (Quotient.out q').1 (Quotient.out q').2 (γ • z) else 0) := (hs1.tsum_mul_left _).symm
        _ = ∑' q' : Q', c * g_mid (e q') := tsum_congr fun q' ↦ by
            let pR := mulR γ (Quotient.out q'); have hterm := eisTerm_slashSpectral k s hγ (Quotient.out q').1 (Quotient.out q').2 z
            change automorphyFactorSpectral k s γ z * eisTerm k s (Quotient.out q').1 (Quotient.out q').2 (γ • z) = c * eisTerm k s pR.1 pR.2 z at hterm
            have heq : e q' = ⟦pR⟧ := by
              change mapR γ q' = ⟦pR⟧; conv_lhs => rw [← Quotient.out_eq q']
              exact Quotient.map_mk (mulR γ) (hcompat γ) (Quotient.out q')
            obtain ⟨ε, hε⟩ := Quotient.exact (show (⟦Quotient.out (e q')⟧ : Q') = ⟦pR⟧ from (Quotient.out_eq (e q')).trans heq)
            have hεp : Quotient.out (e q') = (((ε.1 : 𝓞 F) : F) * pR.1, ((ε.1 : 𝓞 F) : F) * pR.2) := hε.symm
            have hsmul_inv : mulR γ⁻¹ (Quotient.out (e q')) = (((ε.1 : 𝓞 F) : F) * (Quotient.out q').1, ((ε.1 : 𝓞 F) : F) * (Quotient.out q').2) := by
              rw [hεp, show (((ε.1 : 𝓞 F) : F) * pR.1, ((ε.1 : 𝓞 F) : F) * pR.2) = ε • pR from rfl]
              have hcomm : ∀ (u : U') (x : F × F), mulR γ⁻¹ (u • x) = u • mulR γ⁻¹ x := fun u x ↦ by
                change mulR γ⁻¹ (((u.1 : 𝓞 F) : F) * x.1, ((u.1 : 𝓞 F) : F) * x.2) = (((u.1 : 𝓞 F) : F) * (mulR γ⁻¹ x).1, ((u.1 : 𝓞 F) : F) * (mulR γ⁻¹ x).2)
                ext <;> dsimp [mulR] <;> ring
              rw [hcomm, show mulR γ⁻¹ pR = Quotient.out q' from by dsimp [pR]; rw [hmulR_assoc, mul_inv_cancel]; ext <;> simp [mulR]]; rfl
            have hcos : inCosetPair L₁ L₂ u₀ v₀ (mulR γ⁻¹ (Quotient.out (e q'))) ↔ inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q') := by
              rw [hsmul_inv]; exact ⟨fun h ↦ by simpa [← mul_assoc] using inCosetPair_unit_smul hU1 hU2 (hle ε⁻¹.2) h, fun h ↦ inCosetPair_unit_smul hU1 hU2 (hle ε.2) h⟩
            dsimp only [g_mid]; rw [mul_ite, mul_zero, hterm, hcos, hεp, eisTerm_unit_smul (hUk' ε.1 ε.2)]; split_ifs <;> simp
        _ = c * ∑' q' : Q', g_mid q' := ((hs_mid.comp_injective e.injective).tsum_mul_left c).trans (congrArg (c * ·) (e.tsum_eq g_mid))
        _ = c * ∑ p ∈ S, partialEis k U' M M p.1 p.2 z s := by congr 1; dsimp only [g_mid]; simp_rw [hpart]; exact hsum_comm
    rw [show (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w s) = ((U'.subgroupOf U).index : ℂ)⁻¹ • fun w ↦ partialEis k U' L₁ L₂ u₀ v₀ w s from
      funext fun w ↦ by rw [Pi.smul_apply, smul_eq_mul, partialEis_subgroup_index hle hU hU'_fin hUk hU1 hU2 w hs, inv_mul_cancel_left₀ hidx_ne]]
    change automorphyFactorSpectral k s γ z * (((U'.subgroupOf U).index : ℂ)⁻¹ * partialEis k U' L₁ L₂ u₀ v₀ (γ • z) s) = _
    rw [mul_left_comm]; change ((U'.subgroupOf U).index : ℂ)⁻¹ * slashSpectral k s γ (fun w ↦ partialEis k U' L₁ L₂ u₀ v₀ w s) z = _; rw [hslash_U']; ring

end Lib.HilbertModularForms