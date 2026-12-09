module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GammaPartialEis
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Vertical-ray cusp limits of partial Eisenstein series

Computes the limit of `slash (2 * m) g₂ (partialEis (2 * m) (eisUnits 𝔫 4) L₁ L₂ pγ.1 pγ.2 · 0)`
along the vertical ray `vertRay n = (n + 1) * I` via dominated convergence.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section GammaPartialEisVert

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Vertical ray `z_n = (n + 1) * I` tending to `atImInfty`. -/
def vertRay (n : ℕ) : HilbertHalfSpace F :=
  fun _ ↦ ⟨⟨0, (n + 1 : ℝ)⟩, by positivity⟩

omit [NumberField.IsTotallyReal F] in
lemma tendsto_vertRay_atImInfty : Tendsto (vertRay (F := F)) atTop atImInfty := by
  rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
  intro w
  simpa [vertRay, Function.comp_def, Nat.cast_add] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

/-- Single orbit term in the vertical-ray cusp limit at `g₂` for coset representative `γ`. -/
def cuspLimTerm (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (γ : GL (Fin 2) F) (m : ℕ) :
    letI : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
    Quotient (MulAction.orbitRel (eisUnits 𝔫 4) F) → ℝ :=
  letI : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  open Classical in
  let 𝔟₁ := cuspB P ⟨g₁, hg₁, c₀⟩
  let L₁ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let L₂ := FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let pγ := mulRow γ (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
  fun q ↦
    if Quotient.out q ≠ 0 ∧ inCosetPair L₁ L₂ pγ.1 pγ.2 (mulRow g₂⁻¹ (0, Quotient.out q)) then
      |(Algebra.norm ℚ (Quotient.out q) : ℝ)| ^ (-((2 * m : ℕ) : ℤ))
    else 0

/-- Vertical-ray limit of `slash (2 * m) g₂ (partialEis ... · 0)` for `2 ≤ m`. -/
theorem tendsto_slash_partialEis_vert (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c₀) {m : ℕ} (hm : 2 ≤ m) :
    letI : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
    let 𝔟₁ := cuspB P ⟨g₁, hg₁, c₀⟩
    let L₁ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟₁
    let L₂ := FractionalIdeal.mk0 F 𝔫 * 𝔟₁
    let pγ := mulRow γ (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
    Summable (cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m) ∧
    Tendsto (fun n : ℕ ↦ slash ((2 * m : ℕ) : ℤ) g₂
        (fun w ↦ partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4) L₁ L₂ pγ.1 pγ.2 w 0) (vertRay n))
      atTop (𝓝 ((|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m *
        ∑' q, cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m q : ℝ) : ℂ)) := by
  let _ : MulAction (eisUnits 𝔫 4) (F × F) := diagUnitAction (eisUnits 𝔫 4)
  let _ : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  classical
  let U := eisUnits 𝔫 4; let k : ℤ := ((2 * m : ℕ) : ℤ)
  let 𝔟₁ := cuspB P ⟨g₁, hg₁, c₀⟩
  let L₁ := (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let L₂ := FractionalIdeal.mk0 F 𝔫 * 𝔟₁
  let pγ := mulRow γ (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
  have hpγ := mulRow_mem_of_mem_gamma hγ (row_g_mem_cuspB hg₁).1 (row_g_mem_cuspB hg₁).2
  have hUγ := unit_sub_one_mul_mem (𝔫 := 𝔫) hpγ.1 hpγ.2
  have hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun ε _ ↦ norm_unit_even_zpow ε m
  have hU_fin : U.FiniteIndex := eisUnits_finiteIndex 𝔫 4
  have hprod_abs (x : F) : ∏ w : InfinitePlace F, |realEmb w x| ^ (-k) = |(Algebra.norm ℚ x : ℝ)| ^ (-k) := by
    simp only [k, zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, Finset.prod_pow, ← Finset.abs_prod, prod_realEmb_eq_norm]
  have hterm_eq (n : ℕ) : slash k g₂ (fun w ↦ partialEis k U L₁ L₂ pγ.1 pγ.2 w 0) (vertRay n) =
      detNormFactor k g₂ * ∑' q : Quotient (MulAction.orbitRel U (F × F)),
        if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
          eisTerm k 0 (mulRow g₂ (Quotient.out q)).1 (mulRow g₂ (Quotient.out q)).2 (vertRay n)
        else 0 := by
    have hs1 : Summable fun q : Quotient (MulAction.orbitRel U (F × F)) ↦
        if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
          eisTerm k 0 (Quotient.out q).1 (Quotient.out q).2 (g₂ • vertRay n) else 0 :=
      Summable.of_norm ((summable_partialEis hU_fin hUk L₁ L₂ pγ.1 pγ.2 (g₂ • vertRay n) (s := 0)
        (by simp [k]; omega)).congr fun q ↦ by split_ifs <;> simp)
    calc slash k g₂ (fun w ↦ partialEis k U L₁ L₂ pγ.1 pγ.2 w 0) (vertRay n)
        = ∑' q, automorphyFactor k g₂ (vertRay n) *
            (if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
              eisTerm k 0 (Quotient.out q).1 (Quotient.out q).2 (g₂ • vertRay n) else 0) :=
          (hs1.tsum_mul_left _).symm
      _ = ∑' q, detNormFactor k g₂ *
            (if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
              eisTerm k 0 (mulRow g₂ (Quotient.out q)).1 (mulRow g₂ (Quotient.out q)).2 (vertRay n)
            else 0) := tsum_congr fun q ↦ by
          split_ifs with hq
          · have hsp := eisTerm_slashSpectral k 0 hg₂ (Quotient.out q).1 (Quotient.out q).2 (vertRay n)
            simpa [slashSpectral, automorphyFactorSpectral, automorphyFactor, Complex.cpow_zero, mulRow] using hsp
          · simp
      _ = detNormFactor k g₂ * _ := by
          have hs2 : Summable fun q : Quotient (MulAction.orbitRel U (F × F)) ↦
              if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
                eisTerm k 0 (mulRow g₂ (Quotient.out q)).1 (mulRow g₂ (Quotient.out q)).2 (vertRay n)
              else 0 := by
            have hdet_ne : detNormFactor k g₂ ≠ 0 := by
              rw [detNormFactor_even]; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _
                (abs_ne_zero.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₂.det.ne_zero)))
            refine ((hs1.mul_left (automorphyFactor k g₂ (vertRay n))).mul_left (detNormFactor k g₂)⁻¹).congr fun q ↦ ?_
            split_ifs with hq
            · have hsp := eisTerm_slashSpectral k 0 hg₂ (Quotient.out q).1 (Quotient.out q).2 (vertRay n)
              simp only [slashSpectral, Complex.cpow_zero, mul_one] at hsp
              change (detNormFactor k g₂)⁻¹ * (automorphyFactor k g₂ (vertRay n) *
                eisTerm k 0 (Quotient.out q).1 (Quotient.out q).2 (g₂ • vertRay n)) = _
              rw [show automorphyFactor k g₂ (vertRay n) = automorphyFactorSpectral k 0 g₂ (vertRay n) by
                simp [automorphyFactorSpectral, automorphyFactor], hsp, inv_mul_cancel_left₀ hdet_ne]; rfl
            · simp
          exact hs2.tsum_mul_left _
  have hnorm_vert (u v : F) (n : ℕ) :
      ‖eisTerm k 0 u v (vertRay n)‖ ≤ ‖eisTerm k 0 u v (vertRay 0)‖ := by
    by_cases h0 : u = 0 ∧ v = 0
    · simp [eisTerm, h0]
    · simp only [eisTerm, h0, ↓reduceIte, norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
      simp only [neg_zero, Complex.cpow_zero, mul_one, zpow_neg, k, zpow_natCast, norm_inv, norm_pow]
      have hsq : ‖(realEmb w u : ℂ) * (vertRay 0 w : ℂ) + (realEmb w v : ℂ)‖ ^ 2 ≤
          ‖(realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ)‖ ^ 2 := by
        simp only [vertRay, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, sub_zero, add_zero, zero_add, Nat.cast_zero, mul_one]
        have hn : (1 : ℝ) ≤ (n + 1 : ℝ) * (n + 1 : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [mul_self_nonneg (realEmb w u)]
      have hpos0 : 0 < ‖(realEmb w u : ℂ) * (vertRay 0 w : ℂ) + (realEmb w v : ℂ)‖ := by
        refine norm_pos_iff.mpr fun hz ↦ ?_
        by_cases hu0 : u = 0
        · simp only [hu0, map_zero, Complex.ofReal_zero, zero_mul, zero_add] at hz
          exact h0 ⟨hu0, (map_eq_zero_iff (realEmb w) (realEmb w).injective).mp (Complex.ofReal_eq_zero.mp hz)⟩
        · have him := congrArg Complex.im hz
          simp only [vertRay, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.zero_im, Nat.cast_zero, zero_add, mul_one] at him
          exact (map_ne_zero (realEmb w)).mpr hu0 him
      have hle : ‖(realEmb w u : ℂ) * (vertRay 0 w : ℂ) + (realEmb w v : ℂ)‖ ≤
          ‖(realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ)‖ := by
        nlinarith [norm_nonneg ((realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ))]
      exact inv_anti₀ (pow_pos hpos0 _) (pow_le_pow_left₀ hpos0.le hle _)
  have hsum_dom : Summable fun q : Quotient (MulAction.orbitRel U (F × F)) ↦
      if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
        ‖eisTerm k 0 (mulRow g₂ (Quotient.out q)).1 (mulRow g₂ (Quotient.out q)).2 (vertRay 0)‖
      else 0 := by
    have hdet_ne : ‖detNormFactor k g₂‖ ≠ 0 := norm_ne_zero_iff.mpr <| by
      rw [detNormFactor_even]; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _
        (abs_ne_zero.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₂.det.ne_zero)))
    have hs0 := (summable_partialEis hU_fin hUk L₁ L₂ pγ.1 pγ.2 (g₂ • vertRay 0) (s := 0)
      (by simp [k]; omega)).mul_left
      (‖automorphyFactor k g₂ (vertRay 0)‖ / ‖detNormFactor k g₂‖)
    refine hs0.congr fun q ↦ ?_
    split_ifs with hq
    · have hsp := congrArg norm (eisTerm_slashSpectral k 0 hg₂ (Quotient.out q).1 (Quotient.out q).2 (vertRay 0))
      simp only [slashSpectral, Complex.cpow_zero, mul_one, norm_mul] at hsp
      rw [show automorphyFactor k g₂ (vertRay 0) = automorphyFactorSpectral k 0 g₂ (vertRay 0) by
        simp [automorphyFactorSpectral, automorphyFactor]]
      rw [div_mul_eq_mul_div, hsp, mul_div_cancel_left₀ _ hdet_ne]; rfl
    · simp
  let limQ : Quotient (MulAction.orbitRel U (F × F)) → ℂ := fun q ↦
    if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) ∧ (mulRow g₂ (Quotient.out q)).1 = 0 ∧
        (mulRow g₂ (Quotient.out q)).2 ≠ 0 then
      ((|(Algebra.norm ℚ (mulRow g₂ (Quotient.out q)).2 : ℝ)| ^ (-k) : ℝ) : ℂ)
    else 0
  have ht_q (q : Quotient (MulAction.orbitRel U (F × F))) :
      Tendsto (fun n ↦ if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
          eisTerm k 0 (mulRow g₂ (Quotient.out q)).1 (mulRow g₂ (Quotient.out q)).2 (vertRay n) else 0)
        atTop (𝓝 (limQ q)) := by
    by_cases hq : inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q)
    · simp only [limQ, hq, true_and, ↓reduceIte]
      set u := (mulRow g₂ (Quotient.out q)).1; set v := (mulRow g₂ (Quotient.out q)).2
      by_cases hu : u = 0
      · by_cases hv : v = 0
        · simp [eisTerm, hu, hv]
        · simp only [hu, hv, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hconst (n : ℕ) : eisTerm k 0 0 v (vertRay n) = ((|(Algebra.norm ℚ v : ℝ)| ^ (-k) : ℝ) : ℂ) := by
            simp only [eisTerm, hv, and_false, ↓reduceIte, map_zero, Complex.ofReal_zero, zero_mul,
              zero_add, neg_zero, Complex.cpow_zero, mul_one]
            have hprod : ∏ w : InfinitePlace F, (realEmb w v : ℂ) ^ (-k) =
                ∏ w : InfinitePlace F, ((|realEmb w v| : ℝ) : ℂ) ^ (-k) := by
              refine Finset.prod_congr rfl fun w _ ↦ ?_
              simp only [k, zpow_neg, zpow_natCast]; congr 1
              rw [pow_mul, pow_mul]; congr 1; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
            rw [hprod]; simp_rw [← Complex.ofReal_zpow]
            rw [← Complex.ofReal_prod, hprod_abs]
          simp [hconst]
      · simp only [hu, false_and, ↓reduceIte]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd (n : ℕ) : ‖eisTerm k 0 u v (vertRay n)‖ ≤
            ((n + 1 : ℝ)⁻¹ ^ (2 * m * Fintype.card (InfinitePlace F))) *
              |(Algebra.norm ℚ u : ℝ)| ^ (-k) := by
          simp only [eisTerm, hu, false_and, ↓reduceIte, norm_prod]
          have h1 (w : InfinitePlace F) : ‖((realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ)) ^ (-k) *
              ((‖(realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(0 : ℂ))‖ ≤
              ((n + 1 : ℝ)⁻¹ ^ (2 * m)) * |realEmb w u| ^ (-k) := by
            simp only [neg_zero, Complex.cpow_zero, mul_one, k, zpow_neg, zpow_natCast,
              norm_inv, norm_pow, ← inv_pow]
            have hpos : 0 < (n + 1 : ℝ) * |realEmb w u| :=
              mul_pos (by positivity) (abs_pos.mpr ((map_ne_zero _).mpr hu))
            have him : (n + 1 : ℝ) * |realEmb w u| ≤
                ‖(realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ)‖ := by
              have h := Complex.abs_im_le_norm ((realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ))
              simpa [vertRay, abs_mul, abs_of_pos (show (0 : ℝ) < n + 1 by positivity), mul_comm] using h
            calc ‖(realEmb w u : ℂ) * (vertRay n w : ℂ) + (realEmb w v : ℂ)‖⁻¹ ^ (2 * m)
                ≤ ((n + 1 : ℝ) * |realEmb w u|)⁻¹ ^ (2 * m) :=
                  pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos him) _
              _ = ((n + 1 : ℝ)⁻¹ ^ (2 * m)) * (|realEmb w u|⁻¹ ^ (2 * m)) := by rw [mul_inv, mul_pow]
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ h1 w).trans_eq ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, hprod_abs]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
        have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ (2 * m * Fintype.card (InfinitePlace F)))
            atTop (𝓝 (0 ^ (2 * m * Fintype.card (InfinitePlace F)))) := by
          convert (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).pow
              (2 * m * Fintype.card (InfinitePlace F)) using 1
          ext n; simp [Nat.cast_add]
        rw [zero_pow (mul_ne_zero (by omega) Fintype.card_ne_zero)] at hinv
        simpa using hinv.mul_const _
    · simp [limQ, hq]
  have ht_sum := tendsto_tsum_of_dominated_convergence hsum_dom ht_q
    (Eventually.of_forall fun n q ↦ by split_ifs <;> [exact hnorm_vert _ _ n; simp])
  let ι₀ : Quotient (MulAction.orbitRel U F) → Quotient (MulAction.orbitRel U (F × F)) :=
    Quotient.map (fun v ↦ mulRow g₂⁻¹ (0, v)) fun a b ⟨ε, hε⟩ ↦ ⟨ε, by
      have hε' : ((ε.1 : 𝓞 F) : F) * b = a := hε
      rw [← hε']
      change (((ε.1 : 𝓞 F) : F) * (mulRow g₂⁻¹ (0, b)).1, ((ε.1 : 𝓞 F) : F) * (mulRow g₂⁻¹ (0, b)).2) =
        mulRow g₂⁻¹ (0, ((ε.1 : 𝓞 F) : F) * b)
      rw [← mulRow_smul g₂⁻¹ ((ε.1 : 𝓞 F) : F) (0, b)]; simp⟩
  have hι₀_inj : Function.Injective ι₀ := Quotient.ind₂ fun a b hab ↦ by
    obtain ⟨ε, hε⟩ := Quotient.exact hab
    have hε' : (((ε.1 : 𝓞 F) : F) * (mulRow g₂⁻¹ (0, b)).1, ((ε.1 : 𝓞 F) : F) * (mulRow g₂⁻¹ (0, b)).2) =
        mulRow g₂⁻¹ (0, a) := hε
    have h1 := congrArg (mulRow g₂) hε'
    rw [mulRow_smul, mulRow_assoc, mulRow_assoc, inv_mul_cancel, mulRow_one, mulRow_one] at h1
    exact Quotient.sound ⟨ε, congrArg Prod.snd h1⟩
  have hι₀_eq (q : Quotient (MulAction.orbitRel U F)) :
      limQ (ι₀ q) = (cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m q : ℂ) := by
    have heq_out : (⟦Quotient.out (ι₀ q)⟧ : Quotient (MulAction.orbitRel U (F × F))) =
        ⟦mulRow g₂⁻¹ (0, Quotient.out q)⟧ := by
      have hmk : ι₀ ⟦Quotient.out q⟧ = ⟦mulRow g₂⁻¹ (0, Quotient.out q)⟧ := rfl
      rw [Quotient.out_eq, ← hmk, Quotient.out_eq]
    obtain ⟨ε, hε⟩ := Quotient.exact heq_out
    have hε' : Quotient.out (ι₀ q) = (((ε.1 : 𝓞 F) : F) * (mulRow g₂⁻¹ (0, Quotient.out q)).1,
        ((ε.1 : 𝓞 F) : F) * (mulRow g₂⁻¹ (0, Quotient.out q)).2) := hε.symm
    have hcos : inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out (ι₀ q)) ↔
        inCosetPair L₁ L₂ pγ.1 pγ.2 (mulRow g₂⁻¹ (0, Quotient.out q)) := by
      rw [hε']; exact ⟨fun h ↦ by simpa [← mul_assoc] using inCosetPair_unit_smul_of hUγ.1 hUγ.2 ε⁻¹.1 ε⁻¹.2 _ h,
        fun h ↦ inCosetPair_unit_smul_of hUγ.1 hUγ.2 ε.1 ε.2 _ h⟩
    have hmul : mulRow g₂ (Quotient.out (ι₀ q)) = (0, ((ε.1 : 𝓞 F) : F) * Quotient.out q) := by
      rw [hε', mulRow_smul, mulRow_assoc, inv_mul_cancel, mulRow_one]; simp
    have hne_iff : ((ε.1 : 𝓞 F) : F) * Quotient.out q ≠ 0 ↔ Quotient.out q ≠ 0 :=
      mul_ne_zero_iff_left ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr ε.1.ne_zero)
    have hnorm : |(Algebra.norm ℚ (((ε.1 : 𝓞 F) : F) * Quotient.out q) : ℝ)| =
        |(Algebra.norm ℚ (Quotient.out q) : ℝ)| := by
      rw [map_mul, Rat.cast_mul, abs_mul]
      rcases Int.isUnit_iff.mp (ε.1.isUnit.map (Algebra.norm ℤ)) with h | h <;>
        simp [← Algebra.coe_norm_int (K := F) (ε.1 : 𝓞 F), h]
    dsimp only [limQ, cuspLimTerm]
    rw [hcos, hmul]; simp only [true_and, hne_iff, hnorm, and_comm]
    split_ifs <;> simp [k]
  have hsupp : ∀ q', limQ q' ≠ 0 → ∃ q, ι₀ q = q' := fun q' hne ↦ by
    dsimp only [limQ] at hne; split_ifs at hne with h
    · refine ⟨⟦(mulRow g₂ (Quotient.out q')).2⟧, ?_⟩
      change ⟦mulRow g₂⁻¹ (0, (mulRow g₂ (Quotient.out q')).2)⟧ = q'
      rw [← h.2.1, Prod.mk.eta, mulRow_assoc, mul_inv_cancel, mulRow_one, Quotient.out_eq]
    · exact absurd rfl hne
  have hlim_sum : Summable (fun q ↦ (cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m q : ℂ)) := by
    have hlimQ_sum : Summable limQ :=
      Summable.of_norm_bounded hsum_dom fun q ↦
        le_of_tendsto (ht_q q).norm (Eventually.of_forall fun n ↦ by
          split_ifs <;> [exact hnorm_vert _ _ n; simp])
    exact (hlimQ_sum.comp_injective hι₀_inj).congr fun q ↦ hι₀_eq q
  have hsum_real : Summable (cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m) :=
    Complex.summable_ofReal.mp hlim_sum
  have htsum_eq : ∑' q', limQ q' = ((∑' q, cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m q : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_eq_tsum_of_ne_zero_bij (f := limQ)
      (g := fun q ↦ (cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m q : ℂ)) (fun q ↦ ι₀ q.1)
      (fun a b h ↦ Subtype.ext (hι₀_inj h))
      (fun q' hq' ↦ by
        obtain ⟨q, rfl⟩ := hsupp q' hq'
        exact ⟨⟨q, by rw [Function.mem_support, ← hι₀_eq]; exact hq'⟩, rfl⟩)
      (fun q ↦ hι₀_eq q.1)
  refine ⟨hsum_real, ?_⟩
  have hfn : (fun n : ℕ ↦ slash ((2 * m : ℕ) : ℤ) g₂
      (fun w ↦ partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4) L₁ L₂ pγ.1 pγ.2 w 0) (vertRay n)) =
      fun n ↦ detNormFactor k g₂ * ∑' q : Quotient (MulAction.orbitRel U (F × F)),
        if inCosetPair L₁ L₂ pγ.1 pγ.2 (Quotient.out q) then
          eisTerm k 0 (mulRow g₂ (Quotient.out q)).1 (mulRow g₂ (Quotient.out q)).2 (vertRay n)
        else 0 := funext hterm_eq
  rw [hfn, Complex.ofReal_mul, ← detNormFactor_even, ← htsum_eq]
  exact ht_sum.const_mul (detNormFactor k g₂)

/-- Normalized vertical-ray cusp limit of `gammaPartialEis P 𝔫 c₀ hg₁ m` at `g₂`. -/
def gammaCuspLim (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (m : ℕ) : ℝ :=
  letI : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m *
    ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
      ∑' q : Quotient (MulAction.orbitRel (eisUnits 𝔫 4) F),
        cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 m q

lemma tendsto_slash_gammaPartialEis_vert (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ ↦ slash ((2 * m : ℕ) : ℤ) g₂ (gammaPartialEis P 𝔫 c₀ hg₁ m) (vertRay n))
      atTop (𝓝 ((gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m : ℝ) : ℂ)) := by
  let _ : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  have hfun : (fun n : ℕ ↦ slash ((2 * m : ℕ) : ℤ) g₂ (gammaPartialEis P 𝔫 c₀ hg₁ m) (vertRay n)) =
      fun n ↦ ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
        slash ((2 * m : ℕ) : ℤ) g₂ (fun w ↦
          partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4)
            ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
            (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
            (mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).1
            (mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).2 w 0)
          (vertRay n) := funext fun n ↦ by simp only [gammaPartialEis, slash, Finset.mul_sum]
  rw [hfun]
  have hsum : Tendsto (fun n : ℕ ↦ ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
      slash ((2 * m : ℕ) : ℤ) g₂ (fun w ↦
        partialEis ((2 * m : ℕ) : ℤ) (eisUnits 𝔫 4)
          ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
          (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
          (mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).1
          (mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).2 w 0)
        (vertRay n))
      atTop (𝓝 (∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
        ((|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m *
          ∑' q, cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 m q : ℝ) : ℂ))) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀))
      (by simp) fun a s has ih ↦ ?_
    simp_rw [Finset.sum_insert has]
    exact ((tendsto_slash_partialEis_vert P 𝔫 c₀ hg₁ hg₂ (Quotient.out a).2 hm).2).add ih
  convert hsum using 2
  rw [gammaCuspLim, Finset.mul_sum, Complex.ofReal_sum]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma mulRow_inv_zero (g : GL (Fin 2) F) (v : F) :
    mulRow g⁻¹ (0, v) =
      ((v / (g.det : F)) * -(g : Matrix (Fin 2) (Fin 2) F) 1 0,
       (v / (g.det : F)) * (g : Matrix (Fin 2) (Fin 2) F) 0 0) := by
  let Δ : F := (g.det : F)
  have hΔ : Δ ≠ 0 := g.det.ne_zero
  have hinv : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Δ⁻¹ • !![(g : Matrix (Fin 2) (Fin 2) F) 1 1, -(g : Matrix (Fin 2) (Fin 2) F) 0 1;
               -(g : Matrix (Fin 2) (Fin 2) F) 1 0, (g : Matrix (Fin 2) (Fin 2) F) 0 0] := by
    have hdet : (g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0 = Δ := by
      rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply g).symm
    have hmul : (g : Matrix (Fin 2) (Fin 2) F) *
        (Δ⁻¹ • !![(g : Matrix (Fin 2) (Fin 2) F) 1 1, -(g : Matrix (Fin 2) (Fin 2) F) 0 1;
                   -(g : Matrix (Fin 2) (Fin 2) F) 1 0, (g : Matrix (Fin 2) (Fin 2) F) 0 0]) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · calc _ = ((g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0) * Δ⁻¹ := by ring
          _ = 1 := by rw [hdet, mul_inv_cancel₀ hΔ]
      · ring
      · ring
      · calc _ = ((g : Matrix (Fin 2) (Fin 2) F) 0 0 * (g : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (g : Matrix (Fin 2) (Fin 2) F) 0 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 0) * Δ⁻¹ := by ring
          _ = 1 := by rw [hdet, mul_inv_cancel₀ hΔ]
    have h1 := congrArg (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ·) hmul
    rw [← Matrix.mul_assoc, show ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (g : Matrix (Fin 2) (Fin 2) F) = 1 from by
      change ((g⁻¹ * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1; rw [inv_mul_cancel]; rfl,
      Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  ext <;> simp [mulRow, hinv, div_eq_mul_inv, Δ] <;> ring

omit [NumberField.IsTotallyReal F] in
lemma cuspLimTerm_nonneg (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (γ : GL (Fin 2) F)
    (m : ℕ) (q : letI : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
      Quotient (MulAction.orbitRel (eisUnits 𝔫 4) F)) :
    0 ≤ cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) γ m q := by
  let _ : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  dsimp only [cuspLimTerm]; split_ifs
  · positivity
  · exact le_rfl

lemma gammaCuspLim_nonneg (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (m : ℕ) :
    0 ≤ gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m := by
  let _ : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦
    tsum_nonneg fun q ↦ cuspLimTerm_nonneg P 𝔫 c₀ hg₁ (Quotient.out r).1 m q)

end GammaPartialEisVert

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
