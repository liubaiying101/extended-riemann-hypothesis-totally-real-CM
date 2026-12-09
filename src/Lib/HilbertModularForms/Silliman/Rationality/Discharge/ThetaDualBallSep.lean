module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.RingTheory.FractionalIdeal.Basic
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Dual Lattice Finite-Ball Tail Decay and Vandermonde Separation (`ThetaDualBallSep`)

1. `finite_ball_ideal`: finiteness of `{ξ ∈ I // ∑ w, A w * (realEmb w ξ)² ≤ R}`.
2. `tendsto_dual_tail_zero`: outside a finite ball `S₀`, the dual sum tail decays faster than
   `exp(-π y L₀)`.
3. `exists_vandermonde_weights`: chooses `t ∈ (1/2, 1)^g` separating a finite set of vectors.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DualBallSep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Only finitely many elements of `I` have `∑ w, A w * (realEmb w ξ)^2 ≤ R`. -/
theorem finite_ball_ideal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {A : InfinitePlace F → ℝ}
    (hA : ∀ w, 0 < A w) (R : ℝ) :
    Finite {ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) //
      ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 ≤ R} := by
  classical
  let S := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F I
  let E := basisEmbRealEquiv I
  let Einv : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) :=
    ⟨E.symm.toLinearMap, E.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let A₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty A
  have hA₀ : 0 < A₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hA w
  let hx_span (ξ : S) : ∃ f : ι →₀ ℤ, f.sum (fun i r ↦ r • b i) = (ξ : F) :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr ξ.2)
  let coord : S → (ι → ℤ) := fun ξ i ↦ Classical.choose (hx_span ξ) i
  have hcoord_sum (ξ : S) : ∑ i, coord ξ i • b i = (ξ : F) := by
    simpa [Finsupp.sum_fintype, coord] using Classical.choose_spec (hx_span ξ)
  have hcoord_inj : Function.Injective coord := fun ξ₁ ξ₂ h ↦ Subtype.ext <| by
    rw [← hcoord_sum ξ₁, ← hcoord_sum ξ₂, h]
  let K : ℤ := Nat.ceil (‖Einv‖ * Real.sqrt (max R 0 / A₀)) + 1
  let box : Finset (ι → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-K) K
  refine Finite.of_injective (fun ξ : {ξ : S // ∑ w, A w * (realEmb w (ξ : F)) ^ 2 ≤ R} ↦
      (⟨coord ξ.1, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_⟩ : box))
    (fun ξ₁ ξ₂ h ↦ Subtype.ext (hcoord_inj (congrArg Subtype.val h)))
  have hnorm_v : |(coord ξ.1 i : ℝ)| ≤ ‖Einv‖ * ‖fun w : InfinitePlace F ↦ realEmb w (ξ.1 : F)‖ := by
    have hv : (fun j ↦ (coord ξ.1 j : ℝ)) = Einv (fun w ↦ realEmb w (ξ.1 : F)) := by
      apply E.injective; ext w
      rw [show E (Einv (fun w' ↦ realEmb w' (ξ.1 : F))) = fun w' ↦ realEmb w' (ξ.1 : F) from E.apply_symm_apply _]
      change ∑ j, (coord ξ.1 j : ℝ) * realEmb w (b j) = realEmb w (ξ.1 : F)
      simpa [map_sum, zsmul_eq_mul] using congrArg (realEmb w) (hcoord_sum ξ.1)
    have hi : |(coord ξ.1 i : ℝ)| ≤ ‖Einv (fun w ↦ realEmb w (ξ.1 : F))‖ := by
      change ‖(fun j ↦ (coord ξ.1 j : ℝ)) i‖ ≤ _
      rw [hv]; exact norm_le_pi_norm _ i
    exact hi.trans (Einv.le_opNorm _)
  have hsum_w : ∑ w : InfinitePlace F, (realEmb w (ξ.1 : F)) ^ 2 ≤ max R 0 / A₀ := by
    have h1 : A₀ * ∑ w : InfinitePlace F, (realEmb w (ξ.1 : F)) ^ 2 ≤
        ∑ w : InfinitePlace F, A w * (realEmb w (ξ.1 : F)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le A (Finset.mem_univ w)) (sq_nonneg _)
    rw [le_div_iff₀ hA₀]; linarith [ξ.2, le_max_left R 0]
  have hnorm_w : ‖fun w : InfinitePlace F ↦ realEmb w (ξ.1 : F)‖ ≤ Real.sqrt (max R 0 / A₀) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro w
    exact Real.abs_le_sqrt <| (Finset.single_le_sum (f := fun w' : InfinitePlace F ↦ (realEmb w' (ξ.1 : F)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)).trans hsum_w
  have habs : |(coord ξ.1 i : ℝ)| ≤ (K : ℝ) := by
    calc |(coord ξ.1 i : ℝ)| ≤ ‖Einv‖ * ‖fun w : InfinitePlace F ↦ realEmb w (ξ.1 : F)‖ := hnorm_v
      _ ≤ ‖Einv‖ * Real.sqrt (max R 0 / A₀) := mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg _)
      _ ≤ (K : ℝ) := by
          have := Nat.le_ceil (‖Einv‖ * Real.sqrt (max R 0 / A₀))
          push_cast [K]; linarith
  have habs' : |coord ξ.1 i| ≤ K := by exact_mod_cast habs
  exact abs_le.mp habs'

/-- Tail of a dual-lattice Gaussian sum outside a finite ball decays faster than `exp(-π y L₀)`. -/
theorem tendsto_dual_tail_zero (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (C : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) → ℂ)
    (hC : ∃ B : ℝ, ∀ ξ, ‖C ξ‖ ≤ B) {A φ : InfinitePlace F → ℝ} (hA : ∀ w, 0 < A w)
    (S₀ : Finset ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) {L₀ L_tail : ℝ}
    (hL : L₀ < L_tail)
    (hS₀ : ∀ ξ, ξ ∉ S₀ → L_tail ≤ ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2) :
    Tendsto (fun y : ℝ ↦ (∑' ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
      if ξ ∈ S₀ then 0 else C ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w))) *
        Complex.exp (Real.pi * y * L₀)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hC
  let B₀ : ℝ := max B 0
  have hB₀ : ∀ ξ, ‖C ξ‖ ≤ B₀ := fun ξ ↦ (hB ξ).trans (le_max_left _ _)
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hA1 : ∀ w, 0 < (-Complex.I * ((A w : ℂ) * Complex.I + (φ w : ℂ))).re := fun w ↦ by
    simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using hA w
  have hbound : Summable (fun ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦
      B₀ * Real.exp (Real.pi * L₀) *
        ‖Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I + (φ w : ℂ)))‖) :=
    ((summable_dual_gaussian I hA1 0).congr fun ξ ↦ by simp).norm.mul_left (B₀ * Real.exp (Real.pi * L₀))
  have hre (y : ℝ) (ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :
      (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w)).re =
        -Real.pi * y * ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 := by
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Complex.mul_re, Complex.mul_im, sq]; ring
  have hnorm_term (y : ℝ) (ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :
      ‖C ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w)) *
          Complex.exp (Real.pi * y * L₀)‖ =
        ‖C ξ‖ * Real.exp (-Real.pi * y * (∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀)) := by
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      show ((Real.pi : ℂ) * (y : ℂ) * (L₀ : ℂ)).re = Real.pi * y * L₀ by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re],
      hre y ξ, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hconv : Tendsto (fun y : ℝ ↦ ∑' ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
      (if ξ ∈ S₀ then (0 : ℂ) else C ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * (A w * Complex.I * y + φ w)) *
        Complex.exp (Real.pi * y * L₀)))
      atTop (𝓝 (∑' _ξ : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F), (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun ξ ↦ ?_) ?_
    · by_cases hξ : ξ ∈ S₀
      · simp [hξ]
      · simp only [hξ, ↓reduceIte]
        have hpos : 0 < ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀ := by
          linarith [hS₀ ξ hξ]
        have hexp : Tendsto (fun y : ℝ ↦ B₀ * Real.exp (-Real.pi * y * (∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀)))
            atTop (𝓝 0) := by
          have h0 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (mul_pos Real.pi_pos hpos)))).const_mul B₀
          rw [mul_zero] at h0
          refine h0.congr fun y ↦ ?_
          dsimp only [Function.comp_apply, id_eq]; congr 2; ring
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun y ↦ ?_) hexp
        rw [hnorm_term y ξ]
        exact mul_le_mul_of_nonneg_right (hB₀ ξ) (Real.exp_pos _).le
    · refine eventually_atTop.mpr ⟨1, fun y hy ξ ↦ ?_⟩
      by_cases hξ : ξ ∈ S₀
      · simp only [hξ, ↓reduceIte, norm_zero]
        exact mul_nonneg (mul_nonneg hB₀_nn (Real.exp_pos _).le) (norm_nonneg _)
      · simp only [hξ, ↓reduceIte, hnorm_term y ξ]
        have hpos : 0 ≤ ∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀ := by
          linarith [hS₀ ξ hξ]
        have hmul_le : Real.pi * 1 * (∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀) ≤
            Real.pi * y * (∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy Real.pi_pos.le) hpos
        calc ‖C ξ‖ * Real.exp (-Real.pi * y * (∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀))
            ≤ B₀ * Real.exp (-Real.pi * 1 * (∑ w : InfinitePlace F, A w * (realEmb w (ξ : F)) ^ 2 - L₀)) :=
              mul_le_mul (hB₀ ξ) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hB₀_nn
          _ = B₀ * Real.exp (Real.pi * L₀) *
                ‖Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
                  (realEmb w (ξ : F) : ℂ) ^ 2 * ((A w : ℂ) * Complex.I + (φ w : ℂ)))‖ := by
              have hre1 := hre 1 ξ
              simp only [Complex.ofReal_one, mul_one] at hre1
              rw [Complex.norm_exp, hre1, mul_assoc B₀, ← Real.exp_add]
              congr 2; ring
  simp only [tsum_zero] at hconv
  refine hconv.congr fun y ↦ ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun ξ ↦ ?_
  split_ifs <;> simp

omit [NumberField.IsTotallyReal F] in
/-- Vandermonde weights `t ∈ (1/2, 1)^g` separating a finite set of vectors in `ℝ^g`. -/
theorem exists_vandermonde_weights (S : Finset (InfinitePlace F → ℝ)) :
    ∃ t : InfinitePlace F → ℝ, (∀ w, 1 / 2 < t w ∧ t w < 1) ∧
      Set.InjOn (fun α ↦ ∑ w : InfinitePlace F, t w * α w) (S : Set (InfinitePlace F → ℝ)) := by
  classical
  let g := Fintype.card (InfinitePlace F)
  let e : Fin g ≃ InfinitePlace F := (Fintype.equivFin (InfinitePlace F)).symm
  let D := (S.product S).filter (fun p ↦ p.1 ≠ p.2)
  let N_max : ℕ := D.card * g + 1
  let ε : ℝ := (1 / 4 : ℝ) / ((N_max : ℝ) ^ (g + 1) + 1)
  have hε_pos : 0 < ε := by positivity
  let poly (p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ)) : Polynomial ℝ :=
    Polynomial.C (3 / 4 * ∑ w : InfinitePlace F, (p.1 w - p.2 w)) +
      ∑ i : Fin g, Polynomial.C (ε * (p.1 (e i) - p.2 (e i))) * Polynomial.X ^ ((i : ℕ) + 1)
  have hpoly_ne : ∀ p ∈ D, poly p ≠ 0 := fun p hp ↦ by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hp).2
    intro h0
    have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff ((e.symm w : ℕ) + 1)) h0
    simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, zero_add, Polynomial.coeff_zero] at hc
    have hcs := map_sum (Polynomial.lcoeff ℝ ((e.symm w : ℕ) + 1))
      (fun i : Fin g ↦ Polynomial.C (ε * (p.1 (e i) - p.2 (e i))) * Polynomial.X ^ ((i : ℕ) + 1)) Finset.univ
    change (∑ i : Fin g, Polynomial.C (ε * (p.1 (e i) - p.2 (e i))) * Polynomial.X ^ ((i : ℕ) + 1)).coeff
        ((e.symm w : ℕ) + 1) =
      ∑ i : Fin g, (Polynomial.C (ε * (p.1 (e i) - p.2 (e i))) * Polynomial.X ^ ((i : ℕ) + 1)).coeff
        ((e.symm w : ℕ) + 1) at hcs
    rw [hcs] at hc
    rw [Finset.sum_eq_single (e.symm w) (fun i _ hi ↦ by
      have hne : ((i : ℕ) + 1) ≠ ((e.symm w : ℕ) + 1) := fun h ↦ hi (Fin.ext (Nat.succ.inj h))
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h ↦ absurd h.symm hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hc
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Equiv.apply_symm_apply] at hc
    exact hw (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hε_pos.ne'))
  have hpoly_deg : ∀ p ∈ D, (poly p).natDegree ≤ g := fun p _ ↦
    (Polynomial.natDegree_add_le _ _).trans <| max_le
      ((Polynomial.natDegree_C (3 / 4 * ∑ w : InfinitePlace F, (p.1 w - p.2 w))).symm ▸ Nat.zero_le g)
      ((Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.isLt)
  let bad := D.biUnion fun p ↦ (Finset.range N_max).filter fun s : ℕ ↦ (poly p).IsRoot (s : ℝ)
  have hbad_card : bad.card < N_max := by
    calc bad.card ≤ ∑ p ∈ D, ((Finset.range N_max).filter fun s : ℕ ↦ (poly p).IsRoot (s : ℝ)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ D, g := Finset.sum_le_sum fun p hp ↦ by
          have hc : ((Finset.range N_max).filter fun s : ℕ ↦ (poly p).IsRoot (s : ℝ)).card ≤
              (poly p).roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun s ↦ (s : ℝ)) (fun s hs ↦ Multiset.mem_toFinset.mpr
              ((Polynomial.mem_roots (hpoly_ne p hp)).mpr (Finset.mem_filter.mp hs).2))
              (fun _ _ _ _ h ↦ Nat.cast_injective h)
          exact hc.trans ((Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' (poly p)).trans (hpoly_deg p hp)))
      _ = D.card * g := by simp [Finset.sum_const]
      _ < N_max := by dsimp [N_max]; omega
  obtain ⟨s, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa [Finset.card_range] using hbad_card : bad.card < (Finset.range N_max).card)
  let t : InfinitePlace F → ℝ := fun w ↦ 3 / 4 + ε * (s : ℝ) ^ ((e.symm w : ℕ) + 1)
  refine ⟨t, fun w ↦ ?_, fun α₁ hα₁ α₂ hα₂ heq ↦ ?_⟩
  · have hs_le : (s : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (Finset.mem_range.mp hs.1).le
    have hpow_le : (s : ℝ) ^ ((e.symm w : ℕ) + 1) ≤ (N_max : ℝ) ^ (g + 1) := by
      have h1 : (s : ℝ) ^ ((e.symm w : ℕ) + 1) ≤ (N_max : ℝ) ^ ((e.symm w : ℕ) + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le _
      have hN1 : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_max)
      exact h1.trans (pow_le_pow_right₀ hN1 (Nat.succ_le_succ (e.symm w).isLt.le))
    have hε_bound : ε * (s : ℝ) ^ ((e.symm w : ℕ) + 1) < 1 / 4 := by
      have hNpos : 0 < (N_max : ℝ) ^ (g + 1) + 1 := by positivity
      calc ε * (s : ℝ) ^ ((e.symm w : ℕ) + 1)
          ≤ ε * (N_max : ℝ) ^ (g + 1) := mul_le_mul_of_nonneg_left hpow_le hε_pos.le
        _ < (1 / 4 : ℝ) := by dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hNpos]; linarith
    have hnn : 0 ≤ ε * (s : ℝ) ^ ((e.symm w : ℕ) + 1) := by positivity
    dsimp only [t]; constructor <;> linarith
  · by_contra hne
    have hmemD : (α₁, α₂) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα₁, hα₂⟩, hne⟩
    have hnot : ¬ (poly (α₁, α₂)).IsRoot (s : ℝ) := fun hr ↦ hs.2 <|
      Finset.mem_biUnion.mpr ⟨(α₁, α₂), hmemD, Finset.mem_filter.mpr ⟨hs.1, hr⟩⟩
    apply hnot
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_C,
      show Polynomial.eval (s : ℝ) (∑ i : Fin g, Polynomial.C (ε * ((α₁, α₂).1 (e i) - (α₁, α₂).2 (e i))) *
        Polynomial.X ^ ((i : ℕ) + 1)) = ∑ i : Fin g, Polynomial.eval (s : ℝ)
        (Polynomial.C (ε * ((α₁, α₂).1 (e i) - (α₁, α₂).2 (e i))) * Polynomial.X ^ ((i : ℕ) + 1)) from
        map_sum (Polynomial.evalRingHom (s : ℝ)) _ _]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum : ∑ i : Fin g, ε * (α₁ (e i) - α₂ (e i)) * (s : ℝ) ^ ((i : ℕ) + 1) =
        ∑ w : InfinitePlace F, (t w - 3 / 4) * (α₁ w - α₂ w) := by
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      simp [t, Equiv.symm_apply_apply]; ring
    rw [hsum]
    have hlin : 3 / 4 * ∑ w : InfinitePlace F, (α₁ w - α₂ w) +
        ∑ w : InfinitePlace F, (t w - 3 / 4) * (α₁ w - α₂ w) =
        ∑ w : InfinitePlace F, t w * α₁ w - ∑ w : InfinitePlace F, t w * α₂ w := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; ring
    have heq' : ∑ w : InfinitePlace F, t w * α₁ w = ∑ w : InfinitePlace F, t w * α₂ w := heq
    rw [hlin, heq', sub_self]

end DualBallSep

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
