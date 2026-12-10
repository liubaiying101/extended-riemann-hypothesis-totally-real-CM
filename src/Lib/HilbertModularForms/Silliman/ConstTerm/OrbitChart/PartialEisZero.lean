module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerZeroHolomorphy
import Lib.HilbertModularForms.Eisenstein.Analytic.XiHolomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Evaluation of `partialEis` at `s = 0` for weights `k ≥ 4`

For integer weights `k ≥ 4`, `partialEis k U L₁ L₂ u₀ v₀ z 0` converges absolutely and equals
`(if u₀ ∈ L₁ then orbitZetaSum k U L₂ v₀ 0 else 0) + partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0`.
Hence it is holomorphic on `ℍ^F`, tends to its constant term along `atImInfty`, and satisfies
weight-`k` slash covariance under `GL₂⁺(F)`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section PartialEisZero

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma absNorm_le_norm_of_mem {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hx0 : x ≠ 0) :
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
      ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx) bot_le).trans_eq
      (by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I)])
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hJ0 : J ≠ ⊥ := fun hb ↦ (mul_eq_zero.mp (by rw [← hJ, hb, FractionalIdeal.coeIdeal_bot])).elim
    (fun h ↦ hx0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)) (Units.ne_zero I⁻¹)
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (↑J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ0))
  rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton] at h1
  have hIpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hprod : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I), FractionalIdeal.absNorm_one]
  exact_mod_cast (by have hm := mul_le_mul_of_nonneg_left h1 hIpos.le; rwa [mul_one, mul_left_comm, hprod, mul_one] at hm)

omit [NumberField.IsTotallyReal F] in
private lemma exists_unit_ideal_containing (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ : F) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ x : F, x - u₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) → x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let J := (L : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀
  refine ⟨Units.mk0 J (fun hb ↦ (Units.ne_zero L) (le_bot_iff.mp (le_sup_left.trans hb.le))), fun x hx ↦ ?_⟩
  simpa using (J : Submodule (𝓞 F) F).add_mem ((le_sup_left : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ J) hx)
    ((le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀ ≤ J)
      (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ u₀))

private lemma rpow_neg_le_max {δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    δ ^ (-t) ≤ max 1 (δ ^ (-2 : ℝ)) := by
  by_cases h1 : 1 ≤ δ
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hδ (le_of_not_ge h1) (by linarith)).trans (le_max_right _ _)

private lemma prod_rpow_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_prod_complex {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_inv_succ_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  simpa using h

private lemma inv_succ_re (n : ℕ) : (((n + 1 : ℕ) : ℂ)⁻¹).re = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma norm_orbitZeta_shift {k : ℤ} {x : F} (hx : x ≠ 0) (s₀ t : ℂ) :
    ‖∏ w : InfinitePlace F, (realEmb w x : ℂ) ^ (-k) *
        ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s₀ + t))‖ =
      ‖∏ w : InfinitePlace F, (realEmb w x : ℂ) ^ (-k) *
        ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s₀)‖ *
        (∏ w : InfinitePlace F, |realEmb w x|) ^ (-(2 * t.re)) := by
  rw [norm_prod, norm_prod, prod_rpow_nonneg _ _ _ (fun _ _ ↦ abs_nonneg _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hpos : 0 < |realEmb w x| := abs_pos.mpr ((map_ne_zero _).mpr hx)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hpos),
    Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hpos)]
  simp only [Complex.neg_re, Complex.add_re, ← Real.rpow_natCast |realEmb w x| 2,
    ← Real.rpow_mul hpos.le, mul_assoc, ← Real.rpow_add hpos]
  congr 2; ring

private lemma tendsto_partialEis_zero_nat {k : ℤ} (hk : 4 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F) (z : HilbertHalfSpace F) :
    Tendsto (fun n : ℕ ↦ partialEis k U L₁ L₂ u₀ v₀ z (((n + 1 : ℕ) : ℂ)⁻¹))
      atTop (𝓝 (partialEis k U L₁ L₂ u₀ v₀ z 0)) := by
  let _ : MulAction U (F × F) := diagUnitAction U; classical
  obtain ⟨I₁, hI₁⟩ := exists_unit_ideal_containing L₁ u₀
  obtain ⟨I₂, hI₂⟩ := exists_unit_ideal_containing L₂ v₀
  have hI_pos (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      (0 : ℝ) < (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero J))))
  let δ : ℝ := min (((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
      ∏ w : InfinitePlace F, (z w).im)
    ((FractionalIdeal.absNorm (I₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)
  have hδpos : 0 < δ := lt_min (mul_pos (hI_pos I₁) (Finset.prod_pos fun w _ ↦ (z w).im_pos)) (hI_pos I₂)
  have hδ_lb (u v : F) (hu : u ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F))
      (hv : v ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F)) (huv : (u, v) ≠ (0, 0)) :
      δ ≤ ∏ w : InfinitePlace F, ‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)‖ := by
    have hpa (x : F) : ∏ w : InfinitePlace F, |realEmb w x| = |(Algebra.norm ℚ x : ℝ)| := by
      rw [← Finset.abs_prod, prod_realEmb_eq_norm]
    by_cases hu0 : u = 0
    · refine (min_le_right _ _).trans ((absNorm_le_norm_of_mem hv fun h ↦ huv (Prod.ext hu0 h)).trans ?_)
      rw [← hpa v]; exact le_of_eq (Finset.prod_congr rfl fun w _ ↦ by simp [hu0, Complex.norm_real])
    · refine (min_le_left _ _).trans ?_
      calc ((FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ∏ w : InfinitePlace F, (z w).im
          ≤ |(Algebra.norm ℚ u : ℝ)| * ∏ w : InfinitePlace F, (z w).im := by gcongr; exact absNorm_le_norm_of_mem hu hu0
        _ = ∏ w : InfinitePlace F, (|realEmb w u| * (z w).im) := by rw [← hpa u, Finset.prod_mul_distrib]
        _ ≤ ∏ w : InfinitePlace F, ‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (abs_nonneg _) (z _).im_pos.le) fun w _ ↦ by
              rw [← abs_of_pos (z w).im_pos, ← abs_mul,
                ← show ((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)).im = realEmb w u * (z w).im by simp]
              exact Complex.abs_im_le_norm _
  let C : ℝ := max 1 (δ ^ (-2 : ℝ))
  have hsum0 := (summable_partialEis hU hUk L₁ L₂ u₀ v₀ z (s := 0)
    (by simp; exact_mod_cast (by omega : (2 : ℤ) < k))).mul_left C
  have hζ_ne (u v : F) (h0 : ¬(u = 0 ∧ v = 0)) (w : InfinitePlace F) :
      (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ) ≠ 0 := fun hz ↦ by
    by_cases hu0 : u = 0
    · simp only [hu0, map_zero, Complex.ofReal_zero, zero_mul, zero_add] at hz
      exact h0 ⟨hu0, (map_eq_zero_iff (realEmb w) (realEmb w).injective).mp (Complex.ofReal_eq_zero.mp hz)⟩
    · have him := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him
      exact mul_ne_zero ((map_ne_zero (realEmb w)).mpr hu0) (z w).im_pos.ne' him
  refine tendsto_tsum_of_dominated_convergence hsum0 (fun q ↦ ?_) (Eventually.of_forall fun n q ↦ ?_)
  · by_cases hq : inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q)
    · simp only [hq, ↓reduceIte]
      by_cases h0 : (Quotient.out q).1 = 0 ∧ (Quotient.out q).2 = 0
      · simp [eisTerm, h0]
      · simp only [eisTerm, h0, ↓reduceIte]
        refine tendsto_prod_complex _ _ _ fun w _ ↦ tendsto_const_nhds.mul ?_
        have hbase : ((‖(realEmb w (Quotient.out q).1 : ℂ) * (z w : ℂ) +
            (realEmb w (Quotient.out q).2 : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hζ_ne _ _ h0 w))).ne'
        rw [neg_zero]
        exact ((differentiableAt_id (x := (0 : ℂ))).const_cpow (Or.inl hbase)).continuousAt.tendsto.comp
          (by rw [← neg_zero]; exact tendsto_inv_succ_zero.neg)
    · simp [hq]
  · by_cases hq : inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q)
    · simp only [hq, ↓reduceIte]
      by_cases h0 : (Quotient.out q).1 = 0 ∧ (Quotient.out q).2 = 0
      · simp [eisTerm, h0]
      · let u := (Quotient.out q).1; let v := (Quotient.out q).2
        let ζ : InfinitePlace F → ℂ := fun w ↦ (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)
        have hsn_pos : 0 ≤ (((n + 1 : ℕ) : ℂ)⁻¹).re := by rw [inv_succ_re]; positivity
        have hsn_le : (((n + 1 : ℕ) : ℂ)⁻¹).re ≤ 1 := by
          rw [inv_succ_re]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
        have hnorm_eq : ‖eisTerm k (((n + 1 : ℕ) : ℂ)⁻¹) u v z‖ =
            ‖eisTerm k 0 u v z‖ * (∏ w : InfinitePlace F, ‖ζ w‖) ^ (-(2 * (((n + 1 : ℕ) : ℂ)⁻¹).re)) := by
          have h0' : ¬(u = 0 ∧ v = 0) := h0
          simp only [eisTerm, h0', ↓reduceIte, norm_prod]
          have h1 : ∀ w, ‖ζ w ^ (-k) * ((‖ζ w‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(((n + 1 : ℕ) : ℂ)⁻¹))‖ =
              ‖ζ w ^ (-k) * ((‖ζ w‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(0 : ℂ))‖ *
                ‖ζ w‖ ^ (-(2 * (((n + 1 : ℕ) : ℂ)⁻¹).re)) := fun w ↦ by
            rw [norm_eisTerm_factor_eq (hζ_ne u v h0' w), norm_eisTerm_factor_eq (hζ_ne u v h0' w)]
            simp only [Complex.zero_re, mul_zero, zero_add]
            rw [← Real.rpow_add (norm_pos_iff.mpr (hζ_ne u v h0' w))]; congr 1; ring
          rw [prod_rpow_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _), ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun w _ ↦ h1 w
        change ‖eisTerm k (((n + 1 : ℕ) : ℂ)⁻¹) u v z‖ ≤ C * ‖eisTerm k 0 u v z‖
        rw [hnorm_eq, mul_comm C]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hprod_ge : δ ≤ ∏ w : InfinitePlace F, ‖ζ w‖ :=
          hδ_lb u v (hI₁ u hq.1) (hI₂ v hq.2) (fun hp ↦ h0 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
        exact (Real.rpow_le_rpow_of_nonpos hδpos hprod_ge (by linarith)).trans
          (rpow_neg_le_max hδpos (by linarith) (by linarith))
    · simp only [hq, ↓reduceIte, norm_zero, mul_zero, le_refl]

private lemma tendsto_orbitZetaSum_zero_nat {k : ℤ} (hk : 2 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v₀ : F) :
    Tendsto (fun n : ℕ ↦ orbitZetaSum k U L v₀ (((n + 1 : ℕ) : ℂ)⁻¹))
      atTop (𝓝 (orbitZetaSum k U L v₀ 0)) := by
  let _ : MulAction U F := diagUnitActionF U; classical
  obtain ⟨I, hI⟩ := exists_unit_ideal_containing L v₀
  let δ : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδpos : 0 < δ := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))))
  let C : ℝ := max 1 (δ ^ (-2 : ℝ))
  have hsum0 := (summable_norm_orbitZetaSum hU hUk L v₀ (s := 0)
    (by simp; exact_mod_cast (by omega : (1 : ℤ) < k))).mul_left C
  refine tendsto_tsum_of_dominated_convergence hsum0 (fun q ↦ ?_) (Eventually.of_forall fun n q ↦ ?_)
  · by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)
    · simp only [hq.1, hq.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      refine tendsto_prod_complex _ _ _ fun w _ ↦ tendsto_const_nhds.mul ?_
      have hbase : ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sq_pos_of_ne_zero (abs_ne_zero.mpr ((map_ne_zero _).mpr hq.1))).ne'
      rw [neg_zero]
      exact ((differentiableAt_id (x := (0 : ℂ))).const_cpow (Or.inl hbase)).continuousAt.tendsto.comp
        (by rw [← neg_zero]; exact tendsto_inv_succ_zero.neg)
    · simp [hq]
  · by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)
    · simp only [hq.1, hq.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hsn_pos : 0 ≤ (((n + 1 : ℕ) : ℂ)⁻¹).re := by rw [inv_succ_re]; positivity
      have hsn_le : (((n + 1 : ℕ) : ℂ)⁻¹).re ≤ 1 := by
        rw [inv_succ_re]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      have hnorm := norm_orbitZeta_shift (k := k) hq.1 0 (((n + 1 : ℕ) : ℂ)⁻¹)
      rw [zero_add] at hnorm
      rw [hnorm, mul_comm C]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hprod_ge : δ ≤ ∏ w : InfinitePlace F, |realEmb w (Quotient.out q)| := by
        rw [← Finset.abs_prod, prod_realEmb_eq_norm]; exact absNorm_le_norm_of_mem (hI _ hq.2) hq.1
      exact (Real.rpow_le_rpow_of_nonpos hδpos hprod_ge (by linarith)).trans
        (rpow_neg_le_max hδpos (by linarith) (by linarith))
    · simp only [hq, ↓reduceIte, norm_zero, mul_zero, le_refl]

/-- Exact evaluation of `partialEis` at `s = 0` for weights `k ≥ 4`. -/
theorem partialEis_zero_eq {k : ℤ} (hk : 4 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) :
    open Classical in
    partialEis k U L₁ L₂ u₀ v₀ z 0 =
      (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ 0 else 0) +
      partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0 := by
  classical
  let s : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹
  have hs_pos (n : ℕ) : 0 < (s n).re := by rw [inv_succ_re]; positivity
  have hks (n : ℕ) : 2 < 2 * (s n).re + (k : ℝ) := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hs_pos n]
  have heq : ∀ n : ℕ, partialEis k U L₁ L₂ u₀ v₀ z (s n) =
      (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ (s n) else 0) +
      (idealCovolume L₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k (s n) (z w).im) *
        orbitZetaSum k U L₁ u₀ (s n - 1 / 2) +
      partialEisNonconstCont k U L₁ L₂ u₀ v₀ z (s n) := fun n ↦
    partialEis_eq_orbitZeta_add_nonconst (by omega) hU hUk hU1 hU2 z (hs_pos n) (hks n)
  have hL := tendsto_partialEis_zero_nat hk hU hUk L₁ L₂ u₀ v₀ z
  have h1 : Tendsto (fun n ↦ if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ (s n) else 0)
      atTop (𝓝 (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ 0 else 0)) := by
    split_ifs
    · exact tendsto_orbitZetaSum_zero_nat (by omega) hU hUk L₂ v₀
    · exact tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ (idealCovolume L₂ : ℂ)⁻¹ *
      (∏ w : InfinitePlace F, xiZeroCont k (s n) (z w).im) *
      orbitZetaSum k U L₁ u₀ (s n - 1 / 2)) atTop (𝓝 0) := by
    have hxi : Tendsto (fun n ↦ ∏ w : InfinitePlace F, xiZeroCont k (s n) (z w).im) atTop (𝓝 0) := by
      have h0 : (∏ w : InfinitePlace F, xiZeroCont k 0 (z w).im) = 0 := by
        obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
        exact Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [xiZeroCont, show k ≠ 1 by omega, Complex.Gamma_zero])
      rw [← h0]
      exact tendsto_prod_complex _ _ _ fun w _ ↦
        (differentiableAt_xiZeroCont (by omega) (z w).im_pos).continuousAt.tendsto.comp tendsto_inv_succ_zero
    have hbd : ∃ M : ℝ, ∀ n : ℕ, ‖orbitZetaSum k U L₁ u₀ (s n - 1 / 2)‖ ≤ M := by
      let _ : MulAction U F := diagUnitActionF U
      obtain ⟨I₁, hI₁⟩ := exists_unit_ideal_containing L₁ u₀
      let δ₁ : ℝ := (FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
      have hδ₁pos : 0 < δ₁ := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I₁))))
      let C₁ : ℝ := max 1 (δ₁ ^ (-2 : ℝ))
      have hsum_half := (summable_norm_orbitZetaSum hU hUk L₁ u₀ (s := -(1 / 2 : ℂ)) (by
        have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        simp; linarith)).mul_left C₁
      refine ⟨∑' q : Quotient (MulAction.orbitRel U F),
          C₁ * (if Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
          ‖∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
            ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ)))‖ else 0), fun n ↦ ?_⟩
      have hpt (q : Quotient (MulAction.orbitRel U F)) :
          ‖if Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
            ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
              ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s n - 1 / 2)) else 0‖ ≤
          C₁ * (if Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
            ‖∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
              ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ)))‖ else 0) := by
        by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)
        · simp only [hq.1, hq.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hsn_le : (s n).re ≤ 1 := by rw [inv_succ_re]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
          have hnorm := norm_orbitZeta_shift (k := k) hq.1 (-(1 / 2 : ℂ)) (s n)
          rw [show -(1 / 2 : ℂ) + s n = s n - 1 / 2 by ring] at hnorm
          rw [hnorm, mul_comm C₁]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hprod_ge : δ₁ ≤ ∏ w : InfinitePlace F, |realEmb w (Quotient.out q)| := by
            rw [← Finset.abs_prod, prod_realEmb_eq_norm]; exact absNorm_le_norm_of_mem (hI₁ _ hq.2) hq.1
          exact (Real.rpow_le_rpow_of_nonpos hδ₁pos hprod_ge (by linarith [hs_pos n])).trans
            (rpow_neg_le_max hδ₁pos (by linarith [hs_pos n]) (by linarith))
        · simp only [hq, ↓reduceIte, norm_zero, mul_zero, le_refl]
      exact (norm_tsum_le_tsum_norm (hsum_half.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt)).trans
        (Summable.tsum_le_tsum hpt (hsum_half.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt) hsum_half)
    obtain ⟨M, hM⟩ := hbd
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht0 : Tendsto (fun n ↦ (‖(idealCovolume L₂ : ℂ)⁻¹‖ *
        ‖∏ w : InfinitePlace F, xiZeroCont k (s n) (z w).im‖) * M) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_zero_iff_norm_tendsto_zero.mp hxi).const_mul ‖(idealCovolume L₂ : ℂ)⁻¹‖).mul_const M
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht0
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h3 : Tendsto (fun n ↦ partialEisNonconstCont k U L₁ L₂ u₀ v₀ z (s n))
      atTop (𝓝 (partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0)) := by
    have hcont : ContinuousAt (partialEisNonconstCont k U L₁ L₂ u₀ v₀ z) 0 :=
      ((differentiableOn_partialEisNonconstCont (by omega) hU hUk hU1 hU2 z).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).continuousAt
    exact hcont.tendsto.comp tendsto_inv_succ_zero
  have hR := (h1.add h2).add h3
  rw [add_zero] at hR
  exact tendsto_nhds_unique hL (by simpa only [← heq] using hR)

/-- Holomorphy of `partialEis ... · 0` for weights `k ≥ 4`. -/
theorem isHolomorphic_partialEis_zero {k : ℤ} (hk : 4 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    IsHolomorphic (fun z ↦ partialEis k U L₁ L₂ u₀ v₀ z 0) := by
  classical
  have hfun : (fun z ↦ partialEis k U L₁ L₂ u₀ v₀ z 0) =
      fun z ↦ (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ 0 else 0) +
        partialEisNonconstCont k U L₁ L₂ u₀ v₀ z 0 :=
    funext fun z ↦ partialEis_zero_eq hk hU hUk hU1 hU2 z
  rw [hfun]
  exact IsHolomorphic.add (isHolomorphic_const _)
    (isHolomorphic_partialEisNonconstCont_zero (by omega) hU hUk hU1 hU2).1

/-- Weight-`k` slash covariance of `partialEis ... · 0` under `GL₂⁺(F)` for `k ≥ 4`. -/
theorem slash_partialEis_zero {k : ℤ} (hk : 4 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ L₁' L₂' : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ u₀' v₀' : F}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hU1 : ∀ ε ∈ U, ∀ p, inCosetPair L₁ L₂ u₀ v₀ p →
      inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2))
    (hU2 : ∀ ε ∈ U, ∀ p, inCosetPair L₁' L₂' u₀' v₀' p →
      inCosetPair L₁' L₂' u₀' v₀' (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2))
    (hmap : ∀ p : F × F, inCosetPair L₁ L₂ u₀ v₀ p ↔
      inCosetPair L₁' L₂' u₀' v₀'
        (p.1 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0,
         p.1 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1))
    (z : HilbertHalfSpace F) :
    slash k γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w 0) z =
      detNormFactor k γ * partialEis k U L₁' L₂' u₀' v₀' z 0 := by
  have hsp := partialEis_slashSpectral hU hUk hγ hU1 hU2 hmap z (s := 0)
    (by simp; exact_mod_cast (by omega : (2 : ℤ) < k))
  have h1 : slashSpectral k 0 γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w 0) z =
      slash k γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w 0) z := by
    simp [slashSpectral, automorphyFactorSpectral, slash, automorphyFactor]
  rw [h1] at hsp; simpa using hsp

end PartialEisZero

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
