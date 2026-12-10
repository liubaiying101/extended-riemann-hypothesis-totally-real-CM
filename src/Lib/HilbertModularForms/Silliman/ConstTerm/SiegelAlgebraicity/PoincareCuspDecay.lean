module

public import Lib.HilbertModularForms.Analytic.FourierShift
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ClassicalModularQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounded
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.NormFiltrationPow
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounds
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareConvergence
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeriesHolomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Exponential Tail Decay of Hilbert Poincaré Series (`PoincareCuspDecay`)

1. `fourierCoeff_poincareFiber_one`: Fourier coefficients of the `c = 0` fiber equal `orbitSumLat ℂ ν`.
2. `exists_poincareRem_height_bound`: uniform bound `≤ C_rem * (δ * Y^g)^{-(k - 5)}` on `unitCube`
   at every height `Y ≥ max 1 ((2 / δ)^{1/g})`.
3. `poincareSeries_qSeries_split_and_decay`: proves `P_{k, ν}` has constant term `0`
   (`∈ FormalRingQ0Lat.augIdeal ℂ`), equals `orbitSumLat ℂ ν + rem_k`, and every Fourier
   coefficient of `rem_k` decays as `O(2^{-(k-5)}) → 0` as even `k → ∞`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareCuspDecay

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section WithStabilizer

variable {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Fourier coefficients of the `c = 0` fiber `poincareFiber ... ⟦1⟧` equal `orbitSumLat ℂ ν`. -/
lemma fourierCoeff_poincareFiber_one (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : PosSupport M_hi} (hνL : ν.1 ∈ L) (hν_pos : NumberField.IsTotallyPositive ν.1)
    (μ : PosSupport M_hi) :
    fourierCoeff (dualFracUnitM M_hi) (poincareFiber E k hk ν.1 hνL ⟦1⟧) μ.1 =
      (orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
        ν hνL).1.1.coeff μ := by
  let I := dualFracUnitM M_hi
  let fib := poincareFiber E k hk ν.1 hνL ⟦1⟧
  have hhol_fib : IsHolomorphic fib := by
    have hhol := isHolomorphic_poincareSeries_and_rem E hg hk hk6 hνL hν_pos
    have heq : fib = poincareSeries E k hk ν.1 hνL - poincareRem E k hk ν.1 hνL := funext fun z ↦ by
      have h := (poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos z).2.2
      rw [← poincareFiber_one E hk hνL z] at h; exact eq_sub_of_add_eq h.symm
    rw [heq]; exact hhol.2.sub hhol.1
  have hper_fib : IsPeriodic I fib := fun β hβ z ↦ by
    dsimp only [fib]; rw [poincareFiber_one, poincareFiber_one]
    refine tsum_congr fun u ↦ ?_
    exact eF_addReal_eq ((dualFracUnitM_dual_eq M_hi).symm ▸ hL (hUL u.1 u.2 ν.1 hνL)) hβ z
  have hbdd_fib : fib =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    obtain ⟨C_U, hCU_pos, hCU⟩ := tsum_norm_eF_orbit_le hν_pos
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_U, ?_⟩
    rw [Filter.Eventually, atImInfty, Filter.mem_comap]
    refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici (1 : ℝ),
      Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop 1, fun z hz ↦ ?_⟩
    change ‖fib z‖ ≤ C_U * ‖(1 : ℂ)‖
    rw [norm_one, mul_one]; dsimp only [fib]; rw [poincareFiber_one]
    have him1 : (1 : ℝ) ≤ ∏ w : InfinitePlace F, (z w).im := by
      have hgen : ∀ s : Finset (InfinitePlace F), (1 : ℝ) ≤ ∏ w ∈ s, (z w).im := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hz a (Set.mem_univ a)) ih
      exact hgen Finset.univ
    have hpow : (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / Fintype.card (InfinitePlace F)) ≤ 1 := by
      calc _ ≤ (1 : ℝ) ^ (-(1 : ℝ) / Fintype.card (InfinitePlace F)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one him1
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = 1 := Real.one_rpow _
    exact ((norm_tsum_le_tsum_norm (hCU U hU z).1).trans (hCU U hU z).2).trans
      (by nlinarith [hCU_pos])
  have hconv_f := isConvergentQSeries_of_fourier hhol_fib hper_fib hbdd_fib
  let q_orb := (orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
    ν hνL).1.1
  have hν_ne : ν.1 ≠ 0 := fun h0 ↦
    (NumberField.isTotallyPositive_iff.mp hν_pos (Classical.arbitrary _) (IsTotallyReal.isReal _)).ne'
      (by rw [h0, map_zero])
  have hconv_o : IsConvergentQSeries q_orb fib := fun z ↦ by
    obtain ⟨_, _, hCU⟩ := tsum_norm_eF_orbit_le hν_pos
    let emb : U → PosSupport M_hi := fun u ↦ PosSupport.smulUnit u.1 (hU u.2) ν
    have hemb_inj : Function.Injective emb := fun u₁ u₂ h ↦ by
      have h1 : ((u₁.1 : 𝓞 F) : F) * ν.1 = ((u₂.1 : 𝓞 F) : F) * ν.1 := congrArg Subtype.val h
      exact Subtype.ext (Units.ext (FaithfulSMul.algebraMap_injective (𝓞 F) F (mul_right_cancel₀ hν_ne h1)))
    have hcoeff_eq (lam : PosSupport M_hi) :
        q_orb.coeff lam = if lam ∈ Set.range emb then (1 : ℂ) else 0 := by
      change (orbitSumLat ℂ ν hνL).1.1.coeff lam = _
      rw [coeff_orbitSumLat]; rfl
    have hzero : ∀ lam : PosSupport M_hi, lam ∉ Set.range emb → q_orb.coeff lam * eF lam.1 z = 0 := fun lam hlam ↦ by
      rw [hcoeff_eq lam, ite_eq_right hlam, zero_mul]
    have hval (u : U) : q_orb.coeff (emb u) * eF (emb u).1 z = eF (((u.1 : 𝓞 F) : F) * ν.1) z := by
      rw [hcoeff_eq (emb u), ite_eq_left ⟨u, rfl⟩, one_mul]; rfl
    refine ⟨?_, ?_⟩
    · have h1 := (Function.Injective.summable_iff
          (f := fun lam : PosSupport M_hi ↦ ‖q_orb.coeff lam * eF lam.1 z‖) hemb_inj
          fun lam hlam ↦ by rw [hzero lam hlam, norm_zero]).mp
        (by simpa only [Function.comp_def, hval] using (hCU U hU z).1)
      exact h1
    · have h1 := (Function.Injective.hasSum_iff hemb_inj hzero).mp
        (by
          change HasSum (fun u : U ↦ q_orb.coeff (emb u) * eF (emb u).1 z) (fib z)
          simp_rw [hval, fib, poincareFiber_one]
          exact (hCU U hU z).1.of_norm.hasSum)
      exact h1
  have hdiff0 : (⟨fun lam : PosSupport M_hi ↦ fourierCoeff I fib lam.1⟩ : FormalQSeries F M_hi ℂ) - q_orb = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_zero (by simpa [sub_self] using hconv_f.sub hconv_o)
  exact sub_eq_zero.mp (congrArg (fun f : FormalQSeries F M_hi ℂ ↦ f.coeff μ) hdiff0)

/-- Uniform exponential decay bound on `poincareRem` along `unitCube` at height `Y ≥ max 1 ((2 / δ)^{1/g})`. -/
theorem exists_poincareRem_height_bound (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {ν : F} (hνL : ν ∈ L)
    (hν_pos : NumberField.IsTotallyPositive ν) :
    let δ : ℝ := (FractionalIdeal.absNorm (E.I_row : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
    let g : ℕ := Fintype.card (InfinitePlace F)
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ (k : ℤ) (hk : Even k), 6 ≤ k →
      ∀ (Y : ℝ) (hY1 : 1 ≤ Y), 2 ≤ δ * Y ^ g →
      ∀ t ∈ unitCube (dualFracUnitM M_hi),
        ‖poincareRem E k hk ν hνL (realLinCombAt (dualFracUnitM M_hi) (fun _ ↦ Y)
          (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) t)‖ ≤
          C_rem * (δ * Y ^ g) ^ (-(k - 5 : ℤ)) := by
  intro δ g
  let I := dualFracUnitM M_hi
  have hδ_pos : 0 < δ := Rat.cast_pos.mpr <| lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero E.I_row)))
  obtain ⟨C_U, hCU_pos, hCU⟩ := tsum_norm_poincareFiber_le E hνL hν_pos
  let e := basisOfFractionalIdeal F I
  let B_cube : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB_nn : 0 ≤ B_cube := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w₀))
  let zI : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  let S₄ : ℝ := ∑' q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧},
    (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ)
  have hS₄_sum : Summable fun q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} ↦
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ) :=
    (summable_denom_inv_pow_four E zI).subtype _
  have hS₄_nn : 0 ≤ S₄ := tsum_nonneg fun _ ↦ zpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _
  let C_rem : ℝ := C_U * (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (S₄ + 1)
  have hC_pos : 0 < C_rem := by positivity
  refine ⟨C_rem, hC_pos, fun k hk hk6 Y hY1 hYδ t ht ↦ ?_⟩
  let z := realLinCombAt I (fun _ ↦ Y) (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) t
  have hz_im (w : InfinitePlace F) : (z w).im = Y := realLinCombAt_im I _ _ t w
  have hz_re (w : InfinitePlace F) : |(z w).re| ≤ B_cube := by
    have hre : (z w).re = ∑ j, t j * realEmb w (e j) := by simp [z, realLinCombAt, e]; rfl
    rw [hre]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |t j * realEmb w (e j)|
        ≤ ∑ j, |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (ht j (Set.mem_univ j)).1]
          exact (mul_le_mul_of_nonneg_right (ht j (Set.mem_univ j)).2 (abs_nonneg _)).trans_eq (one_mul _)
      _ ≤ B_cube := Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)
  have hprod_im : ∏ w : InfinitePlace F, (z w).im = Y ^ g := by
    simp_rw [hz_im, Finset.prod_const, Finset.card_univ]; rfl
  have him_pow_le : (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) ≤ 1 := by
    rw [hprod_im]
    calc (Y ^ g) ^ (-(1 : ℝ) / (g : ℝ)) ≤ (1 : ℝ) ^ (-(1 : ℝ) / (g : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_pow₀ hY1)
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ = 1 := Real.one_rpow _
  have hterm_le (q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧}) :
      ‖poincareFiber E k hk ν hνL q.1 z‖ ≤
        (C_U * (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (δ * Y ^ g) ^ (-(k - 5 : ℤ))) *
          (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ) := by
    have hfib := (norm_tsum_le_tsum_norm (hCU k hk q.1 z).1).trans (hCU k hk q.1 z).2
    set D_z := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w)‖
    set D_I := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (zI w)‖
    have hDz_pos : 0 < D_z := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
    have hDI_pos : 0 < D_I := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
    have hshim : δ * Y ^ g ≤ D_z := by
      have h1 := denom_prod_ge_of_c_ne_zero (E.hrow_mem _ (fiberRep q.1).2 1 0) (fiberRep_10_ne_zero q.2) z
      rwa [hprod_im] at h1
    have hcmp : D_I ≤ (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ g * D_z := by
      dsimp only [g, D_I, D_z]
      rw [← Finset.card_univ, ← Finset.prod_const (b := Real.sqrt (2 + 2 * B_cube ^ 2)), ← Finset.prod_mul_distrib]
      gcongr with w
      have h1 : UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (zI w) =
          (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * Complex.I +
          (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
        simp [UpperHalfPlane.denom, toGLReal, zI]
      have h2 : UpperHalfPlane.denom (toGLReal w (fiberRep q.1).1) (z w) =
          (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (z w : ℂ) +
          (realEmb w (((fiberRep q.1).1 : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
        simp [UpperHalfPlane.denom, toGLReal]
      rw [h1, h2]
      exact norm_denom_I_le_of_re_le_im_ge _ _ B_cube hB_nn (z w) (hz_re w) (by rw [hz_im w]; exact hY1)
    have hexp_le : (2 : ℝ) / (g : ℝ) - (k : ℝ) + 4 ≤ -((k - 5 : ℤ) : ℝ) := by
      have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have h2g : (2 : ℝ) / (g : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hg2
      push_cast; linarith
    have hDz_ge1 : 1 ≤ D_z := by linarith
    have hpow1 : D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ) + 4) ≤ (δ * Y ^ g) ^ (-(k - 5 : ℤ)) := by
      calc D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ) + 4)
          ≤ D_z ^ (-((k - 5 : ℤ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hDz_ge1 hexp_le
        _ ≤ (δ * Y ^ g) ^ (-((k - 5 : ℤ) : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hshim (by
              have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
              push_cast; linarith)
        _ = (δ * Y ^ g) ^ (-(k - 5 : ℤ)) := by rw [← Int.cast_neg, Real.rpow_intCast]
    have hpow2 : D_z ^ (-4 : ℤ) ≤ (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * D_I ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, zpow_natCast]
      have hp4 : D_I ^ 4 ≤ ((Real.sqrt (2 + 2 * B_cube ^ 2)) ^ g * D_z) ^ 4 :=
        pow_le_pow_left₀ hDI_pos.le hcmp 4
      rw [mul_pow, ← pow_mul, mul_comm g 4] at hp4
      rw [le_mul_inv_iff₀ (pow_pos hDI_pos 4), inv_mul_eq_div, div_le_iff₀ (pow_pos hDz_pos 4)]
      linarith
    have hsplit : D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) =
        D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ) + 4) * D_z ^ (-4 : ℤ) := by
      rw [← Real.rpow_intCast D_z (-4 : ℤ), ← Real.rpow_add hDz_pos]; congr 1; push_cast; ring
    have hfib_eq : fiberRep q.1 = Quotient.out q.1 := ite_eq_right q.2
    calc ‖poincareFiber E k hk ν hνL q.1 z‖
        ≤ C_U * (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) *
            D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := hfib
      _ ≤ C_U * 1 * (D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ) + 4) * D_z ^ (-4 : ℤ)) := by
            rw [← hsplit]; gcongr
      _ ≤ C_U * 1 * ((δ * Y ^ g) ^ (-(k - 5 : ℤ)) *
            ((Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * D_I ^ (-4 : ℤ))) := by gcongr
      _ = (C_U * (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (δ * Y ^ g) ^ (-(k - 5 : ℤ))) *
            (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ) := by
            dsimp only [D_I]; rw [hfib_eq]; ring
  have hsum_rem : Summable fun q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧} ↦
      ‖poincareFiber E k hk ν hνL q.1 z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hS₄_sum.mul_left _)
  calc ‖poincareRem E k hk ν hνL z‖
      ≤ ∑' q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧},
          ‖poincareFiber E k hk ν hνL q.1 z‖ := norm_tsum_le_tsum_norm hsum_rem
    _ ≤ ∑' q : {q : Quotient (rightCosetSetoid (cuspStab Γ)) // q ≠ ⟦1⟧},
          (C_U * (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (δ * Y ^ g) ^ (-(k - 5 : ℤ))) *
            (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w (Quotient.out q.1).1) (zI w)‖) ^ (-4 : ℤ) :=
        Summable.tsum_le_tsum hterm_le hsum_rem (hS₄_sum.mul_left _)
    _ = C_U * (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (δ * Y ^ g) ^ (-(k - 5 : ℤ)) * S₄ := by
        rw [tsum_mul_left]
    _ ≤ C_rem * (δ * Y ^ g) ^ (-(k - 5 : ℤ)) := by
        dsimp only [C_rem]
        have hnn : 0 ≤ C_U * (Real.sqrt (2 + 2 * B_cube ^ 2)) ^ (4 * g) * (δ * Y ^ g) ^ (-(k - 5 : ℤ)) :=
          mul_nonneg (mul_nonneg hCU_pos.le (pow_nonneg (Real.sqrt_nonneg _) _))
            (zpow_nonneg (by linarith) _)
        nlinarith

/-- **Main Stage 2 Fourier Split & Exponential Decay:**
For fixed `ν : PosSupport M_hi` with `ν.1 ∈ L` totally positive, there exist `C_rem > 0` and
`Y₀ ≥ 1` independent of `k` and `μ` such that for every even `k ≥ 6`, the formal `q`-series
`P_q := classicalModularFormQSeries E hk (classicalModularForm_poincareSeries ...)` satisfies:
1. `P_q ∈ FormalRingQ0Lat.augIdeal ℂ` (exact constant term `0`),
2. `∀ μ : PosSupport M_hi`,
   `‖(P_q - orbitSumLat ℂ ν hνL).1.1.coeff μ‖ ≤ (C_rem * Real.exp (2 * π * Y₀ * Tr μ)) * 2 ^ (-(k - 5))`. -/
theorem poincareSeries_qSeries_split_and_decay (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {ν : PosSupport M_hi}
    (hνL : ν.1 ∈ L) (hν_pos : NumberField.IsTotallyPositive ν.1) :
    ∃ (C_rem Y₀ : ℝ), 0 < C_rem ∧ 1 ≤ Y₀ ∧
      ∀ (k : ℤ) (hk : Even k) (hk6 : 6 ≤ k),
        let P_q := classicalModularFormQSeries E hk
          (classicalModularForm_poincareSeries E hg hk hk6 hνL hν_pos)
        P_q ∈ FormalRingQ0Lat.augIdeal ℂ ∧
        ∀ μ : PosSupport M_hi,
          ‖(P_q - orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
              (hUL := hUL) ν hνL).1.1.coeff μ‖ ≤
            (C_rem * Real.exp (2 * Real.pi * Y₀ * ∑ w : InfinitePlace F, realEmb w μ.1)) *
              (2 : ℝ) ^ (-(k - 5 : ℤ)) := by
  let I := dualFracUnitM M_hi
  let g : ℕ := Fintype.card (InfinitePlace F)
  let δ : ℝ := (FractionalIdeal.absNorm (E.I_row : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ_pos : 0 < δ := Rat.cast_pos.mpr <| lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero E.I_row)))
  obtain ⟨C_rem, hC_pos, hbd⟩ := exists_poincareRem_height_bound E hg hνL hν_pos
  let Y₀ : ℝ := max 1 ((2 / δ) ^ (1 / (g : ℝ)))
  have hY₀_1 : 1 ≤ Y₀ := le_max_left _ _
  have hY₀_δ : 2 ≤ δ * Y₀ ^ g := by
    have h1 : (2 / δ) ^ (1 / (g : ℝ)) ≤ Y₀ := le_max_right _ _
    have h2 : 2 / δ ≤ Y₀ ^ g := by
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hg_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hg_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
      exact hpow
    rwa [div_le_iff₀ hδ_pos, mul_comm] at h2
  refine ⟨C_rem, Y₀, hC_pos, hY₀_1, fun k hk hk6 ↦ ?_⟩
  have hhol := isHolomorphic_poincareSeries_and_rem E hg hk hk6 hνL hν_pos
  have hper_P : IsPeriodic I (poincareSeries E k hk ν.1 hνL) :=
    isPeriodic_dualFracUnitM_of_mod E (fun γ hγ ↦ slash_poincareSeries E hg hk hk6 hνL hν_pos hγ)
  have hper_fib : IsPeriodic I (poincareFiber E k hk ν.1 hνL ⟦1⟧) := fun β hβ z ↦ by
    rw [poincareFiber_one, poincareFiber_one]
    exact tsum_congr fun u ↦ eF_addReal_eq ((dualFracUnitM_dual_eq M_hi).symm ▸ hL (hUL u.1 u.2 ν.1 hνL)) hβ z
  have hper_rem : IsPeriodic I (poincareRem E k hk ν.1 hνL) := fun β hβ z ↦ by
    have h1 := (poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos (addReal β z)).2.2
    have h2 := (poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos z).2.2
    rw [← poincareFiber_one E hk hνL] at h1 h2
    rw [hper_P β hβ z, hper_fib β hβ z] at h1
    exact add_left_cancel (h1.symm.trans h2)
  have hhol_fib : IsHolomorphic (poincareFiber E k hk ν.1 hνL ⟦1⟧) := by
    have heq : poincareFiber E k hk ν.1 hνL ⟦1⟧ =
        poincareSeries E k hk ν.1 hνL - poincareRem E k hk ν.1 hνL := funext fun z ↦ by
      have h := (poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos z).2.2
      rw [← poincareFiber_one E hk hνL] at h; exact eq_sub_of_add_eq h.symm
    rw [heq]; exact hhol.2.sub hhol.1
  have hfc_split (μ : PosSupport M_hi) :
      ((classicalModularFormQSeries E hk
          (classicalModularForm_poincareSeries E hg hk hk6 hνL hν_pos)) -
        orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
          (hUL := hUL) ν hνL).1.1.coeff μ =
      fourierCoeff I (poincareRem E k hk ν.1 hνL) μ.1 := by
    change fourierCoeff I (poincareSeries E k hk ν.1 hνL) μ.1 - (orbitSumLat ℂ ν hνL).1.1.coeff μ = _
    rw [← fourierCoeff_poincareFiber_one E hg hk hk6 hνL hν_pos μ]
    have hadd : poincareSeries E k hk ν.1 hνL =
        poincareFiber E k hk ν.1 hνL ⟦1⟧ + poincareRem E k hk ν.1 hνL := funext fun z ↦ by
      have h := (poincareSeries_eq_tsum_unip_and_split E hg hk hk6 hνL hν_pos z).2.2
      rwa [← poincareFiber_one E hk hνL] at h
    rw [hadd, fourierCoeff_add I hhol_fib hhol.1 μ.1, add_sub_cancel_left]
  have hrem0 : fourierCoeff I (poincareRem E k hk ν.1 hνL) 0 = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (show Tendsto (fun Y : ℝ ↦ C_rem * (δ * Y ^ g) ^ (-(k - 5 : ℤ))) atTop (𝓝 0) from by
        have hY : Tendsto (fun Y : ℝ ↦ δ * Y ^ g) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hδ_pos (tendsto_pow_atTop (Fintype.card_pos.ne'))
        have hneg : -(k - 5 : ℤ) < 0 := by omega
        have hzp : Tendsto (fun x : ℝ ↦ x ^ (-(k - 5 : ℤ))) atTop (𝓝 0) := by
          have hkpos : (0 : ℝ) < ((k - 5 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k - 5)
          have ht := tendsto_rpow_neg_atTop hkpos
          simpa only [← Real.rpow_intCast, Int.cast_neg] using ht
        simpa using (hzp.comp hY).const_mul C_rem)
      (Filter.eventually_atTop.mpr ⟨Y₀, fun Y hY ↦ ?_⟩))
    have hY1 : 1 ≤ Y := hY₀_1.trans hY
    have hYδ : 2 ≤ δ * Y ^ g := hY₀_δ.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hY g) hδ_pos.le)
    have h1 := norm_fourierCoeff_le_exp hhol.1 hper_rem (fun _ ↦ Y)
      (fun _ ↦ lt_of_lt_of_le zero_lt_one hY1) (hbd k hk hk6 Y hY1 hYδ) 0
    simpa using h1
  refine ⟨?_, fun μ ↦ ?_⟩
  · change fourierCoeff I (poincareSeries E k hk ν.1 hνL) (PosSupport.zero M_hi).1 = 0
    have h1 := hfc_split (PosSupport.zero M_hi)
    have hν0 : ν ≠ PosSupport.zero M_hi := fun h0 ↦
      (NumberField.isTotallyPositive_iff.mp hν_pos (Classical.arbitrary _) (IsTotallyReal.isReal _)).ne'
        (by have := congrArg Subtype.val h0; simpa [PosSupport.zero] using this)
    have horb0 : (orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
        (hUL := hUL) ν hνL).1.1.coeff (PosSupport.zero M_hi) = 0 :=
      orbitSumLat_mem_augIdeal (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL)
        ℂ hνL hν0
    change fourierCoeff I (poincareSeries E k hk ν.1 hνL) (PosSupport.zero M_hi).1 -
      (orbitSumLat ℂ ν hνL).1.1.coeff (PosSupport.zero M_hi) = _ at h1
    rw [horb0, sub_zero, show (PosSupport.zero M_hi).1 = (0 : F) from rfl, hrem0] at h1
    exact h1
  · rw [hfc_split μ]
    have h1 := norm_fourierCoeff_le_exp hhol.1 hper_rem (fun _ ↦ Y₀)
      (fun _ ↦ lt_of_lt_of_le zero_lt_one hY₀_1) (hbd k hk hk6 Y₀ hY₀_1 hY₀_δ) μ.1
    have htr_eq : ∑ w : InfinitePlace F, realEmb w μ.1 * Y₀ =
        Y₀ * ∑ w : InfinitePlace F, realEmb w μ.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hpow_le : (δ * Y₀ ^ g) ^ (-(k - 5 : ℤ)) ≤ (2 : ℝ) ^ (-(k - 5 : ℤ)) := by
      have hkn : k - 5 = ((k - 5).toNat : ℤ) := by omega
      rw [zpow_neg, zpow_neg, hkn, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos two_pos _) (pow_le_pow_left₀ zero_le_two hY₀_δ _)
    rw [htr_eq] at h1
    calc ‖fourierCoeff I (poincareRem E k hk ν.1 hνL) μ.1‖
        ≤ C_rem * (δ * Y₀ ^ g) ^ (-(k - 5 : ℤ)) *
            Real.exp (2 * Real.pi * (Y₀ * ∑ w : InfinitePlace F, realEmb w μ.1)) := h1
      _ = C_rem * Real.exp (2 * Real.pi * Y₀ * ∑ w : InfinitePlace F, realEmb w μ.1) *
            (δ * Y₀ ^ g) ^ (-(k - 5 : ℤ)) := by rw [← mul_assoc (2 * Real.pi) Y₀]; ring
      _ ≤ (C_rem * Real.exp (2 * Real.pi * Y₀ * ∑ w : InfinitePlace F, realEmb w μ.1)) *
            (2 : ℝ) ^ (-(k - 5 : ℤ)) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC_pos.le (Real.exp_nonneg _))

end WithStabilizer

end PoincareCuspDecay

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
