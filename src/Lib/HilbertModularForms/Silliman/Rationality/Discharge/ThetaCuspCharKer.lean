module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspNormSq
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper Subgroup Kernel for Level-`N₂` Theta-Null Cusp Characters (`ThetaCuspCharKer`)

Proves `cuspEvCharKer_lt_top`: the kernel of `s ↦ chi_ev ep ac s` restricted to
`cuspEvBaseInt ep ac` is a proper subgroup of `RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspCharKerEv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma cuspEvCharKer_lt_top (ep : ExtParams P 𝔫 cl) (ac : F) :
    ({ carrier := {s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) |
        ∀ k ∈ cuspEvBaseInt ep ac, chi_ev ep ac s k = 1}
       zero_mem' := fun k _ ↦ by simp [chi_ev, rmLevelU0, rmLevelU1]
       add_mem' := fun ha hb k hk ↦ by rw [chi_ev_add_s ep ac _ _ hk, ha k hk, hb k hk, mul_one]
       neg_mem' := fun {s} hs k hk ↦ by
         have h0 : chi_ev ep ac (s + -s) k = 1 := by simp [chi_ev, rmLevelU0, rmLevelU1]
         rw [chi_ev_add_s ep ac s (-s) hk, hs k hk, one_mul] at h0; exact h0 } :
      AddSubgroup (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))) < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  let N₂ := extEvenLevel F 𝔫; have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hN2_ne : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have h4e : (4 : F) * ep.e ≠ 0 := mul_ne_zero (by norm_num) he0
  have h4_div : 4 ∣ N₂ := ⟨16 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1,
    by dsimp [N₂, extEvenLevel]; ring⟩
  let q : ℕ := N₂ / 4
  have hN2_eq : N₂ = 4 * q := (Nat.mul_div_cancel' h4_div).symm
  have hq_ge : 16 ≤ q := by
    have h1 := extEvenLevel_ne_zero F 𝔫
    have hpos : 0 < 2 ^ Module.finrank ℚ F * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1) :=
      Nat.pos_of_ne_zero fun h0 ↦ h1 (by dsimp [extEvenLevel]; rw [mul_assoc, mul_assoc, h0, mul_zero])
    have hq_eq : q = 16 * (2 ^ Module.finrank ℚ F * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1)) := by
      rw [show q = N₂ / 4 from rfl, show N₂ = (16 * (2 ^ Module.finrank ℚ F *
          ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1))) * 4 from by
        dsimp [N₂, extEvenLevel]; ring, Nat.mul_div_cancel _ (by norm_num : 0 < 4)]
    rw [hq_eq]; exact Nat.le_mul_of_pos_right 16 hpos
  have hall (s : RMLevelIndex (P.t cl) ep.e N₂) (k : 𝓞 F) (hk : k ∈ cuspEvBaseInt ep ac) :
      chi_ev ep ac s k = 1 := by
    have hm : s ∈ (⊤ : AddSubgroup _) := trivial
    rw [← htop] at hm; exact hm k hk
  have hdual_mem : ∀ x ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F),
      ∃ k : 𝓞 F, k ∈ cuspEvBaseInt ep ac ∧ (k : F) = x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (cuspBaseUnit_le_one he0 (by norm_num) ac hx)
    exact ⟨k, show (k : F) ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) from
      hk.symm ▸ hx, hk⟩
  have hJ_d : (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.dual ℤ ℚ 1 ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
        FractionalIdeal.dual ℤ ℚ 1 := by
    refine FractionalIdeal.mul_le.mpr fun x hx d hd ↦ ?_
    obtain ⟨k, hk, rfl⟩ := hdual_mem x hx
    have h4kq : ((4 : F) * (k : F) / (N₂ : F)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← FractionalIdeal.dual_dual (A := ℤ) (K := ℚ) (1 : FractionalIdeal (𝓞 F)⁰ F),
        FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
      intro y hy
      have hy1 : ((N₂ : F) * ep.e)⁻¹ * y ∈ rmDualIdeal1 ep.e N₂ := by
        rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
          FractionalIdeal.spanSingleton_inv]
        exact FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, rfl⟩
      let b : RMDualIndex1 (P.t cl) ep.e N₂ := Submodule.Quotient.mk ⟨_, hy1⟩
      have hb_diff : rmLevelU1 (P.t cl) ep.e N₂ (0, b) - ((N₂ : F) * ep.e)⁻¹ * y ∈ rmLatIdeal1 (P.t cl) := by
        have h0 : rmDualLift1 (P.t cl) ep.e N₂ b - ((N₂ : F) * ep.e)⁻¹ * y ∈ rmLatIdeal1 (P.t cl) :=
          (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N₂))).mp
            (Quotient.out_eq b)
        convert add_mem (u1_sub_rmDualLift1_mem ep (0, b)) h0 using 1; abel
      have hk_e : (4 : F) * ep.e * (k : F) ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
        have hm := ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (4 * k) ep.he.1
        rw [Algebra.smul_def, map_mul, map_ofNat] at hm
        exact FractionalIdeal.mem_coeToSubmodule.mp (by convert hm using 1; ring)
      have hb_d : ((4 : F) * ep.e * (k : F)) * (rmLevelU1 (P.t cl) ep.e N₂ (0, b) -
            ((N₂ : F) * ep.e)⁻¹ * y) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hb' : rmLevelU1 (P.t cl) ep.e N₂ (0, b) - ((N₂ : F) * ep.e)⁻¹ * y ∈
            (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal (P.t cl)]; exact hb_diff
        have hm := FractionalIdeal.mul_mem_mul hk_e hb'
        rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hm
      have hexp := hall (0, b) k hk
      have harg : (∑ w : InfinitePlace F, 2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k : F) : ℂ) *
            ((realEmb w ac : ℂ) * (realEmb w (rmLevelU0 (P.t cl) ep.e N₂ (0, b)) : ℂ) +
              (realEmb w (rmLevelU1 (P.t cl) ep.e N₂ (0, b)) : ℂ))) =
          2 * (∑ w : InfinitePlace F, (realEmb w (((4 : F) * ep.e * (k : F)) *
              rmLevelU1 (P.t cl) ep.e N₂ (0, b)) : ℂ)) := by
        have hu0 : rmLevelU0 (P.t cl) ep.e N₂ (0, b) = 0 := by simp [rmLevelU0]
        simp_rw [hu0, map_zero, Complex.ofReal_zero, mul_zero, zero_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [map_mul, map_ofNat, Complex.ofReal_mul,
          Complex.ofReal_ofNat]; ring
      unfold chi_ev at hexp; rw [harg] at hexp
      have hsub := exp_pi_I_two_trace_eq_one' hb_d
      have htr_1 : Complex.exp (Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
            (realEmb w (((4 : F) * ep.e * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * y)) : ℂ))) = 1 := by
        have hdiv : Complex.exp (Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
            (realEmb w (((4 : F) * ep.e * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * y)) : ℂ))) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              2 * (realEmb w (((4 : F) * ep.e * (k : F)) * (rmLevelU1 (P.t cl) ep.e N₂ (0, b) -
                ((N₂ : F) * ep.e)⁻¹ * y)) : ℂ)) =
            Complex.exp (Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
              (realEmb w (((4 : F) * ep.e * (k : F)) * rmLevelU1 (P.t cl) ep.e N₂ (0, b)) : ℂ))) := by
          rw [← Complex.exp_add]; congr 1
          rw [← Finset.mul_sum, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
          congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [map_mul, map_sub, Complex.ofReal_mul, Complex.ofReal_sub]; ring
        rw [hsub, mul_one, hexp] at hdiv; exact hdiv
      have harg2 : Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
            (realEmb w (((4 : F) * ep.e * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * y)) : ℂ)) =
          ((Algebra.trace ℚ F (((4 : F) * (k : F) / (N₂ : F)) * y) : ℚ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
        rw [← Complex.ofReal_sum, sum_realEmb_eq_trace]
        have heq : ((4 : F) * ep.e * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * y) =
            ((4 : F) * (k : F) / (N₂ : F)) * y := by field_simp [he0, hN2_ne]
        rw [heq]; push_cast; ring
      rw [harg2, Complex.exp_eq_one_iff] at htr_1; obtain ⟨m, hm⟩ := htr_1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact ⟨m, Rat.cast_injective (α := ℂ) (by simpa [Algebra.traceForm_apply] using
        (mul_right_cancel₀ hpi hm).symm)⟩
    have hq0 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkq : (k : F) * (q : F)⁻¹ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      convert h4kq using 1; rw [hN2_eq, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hq0]
    have hm := FractionalIdeal.mul_mem_mul hkq hd
    rw [one_mul] at hm
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨(k : F) * (q : F)⁻¹ * d, hm, by field_simp [hq0]⟩
  have hJ_ac : (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * ac) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) * FractionalIdeal.dual ℤ ℚ 1 := by
    refine FractionalIdeal.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨k, hk, rfl⟩ := hdual_mem x hx
    have hy' : y ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * ac) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rwa [mul_one]
    obtain ⟨z, hz, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hy'
    have hmem4 : ((4 : F) * ep.e * ac * (k : F) / (N₂ : F)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]; intro m hm
      have hm_u0 : ((N₂ : F) * ep.e)⁻¹ * (ep.e * m) ∈ rmDualIdeal0 (P.t cl) ep.e N₂ := by
        rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
          FractionalIdeal.spanSingleton_inv]
        exact FractionalIdeal.mem_singleton_mul.mpr ⟨ep.e * m, by
          simpa [mul_one] using FractionalIdeal.mul_mem_mul ep.he.1 hm, rfl⟩
      let a : RMThetaIndex (P.t cl) ep.e N₂ := Submodule.Quotient.mk ⟨_, hm_u0⟩
      have ha_diff : rmLevelU0 (P.t cl) ep.e N₂ (a, 0) - ((N₂ : F) * ep.e)⁻¹ * (ep.e * m) ∈
          rmLatIdeal0 (F := F) := by
        have h0 : rmThetaLift (P.t cl) ep.e N₂ a - ((N₂ : F) * ep.e)⁻¹ * (ep.e * m) ∈ rmLatIdeal0 (F := F) :=
          (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 (P.t cl) ep.e N₂))).mp
            (Quotient.out_eq a)
        convert add_mem (u0_sub_rmThetaLift_mem ep (a, 0)) h0 using 1; abel
      have hk' : (k : F) ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) := hk
      have hkd := cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
        (FractionalIdeal.mem_singleton_mul.mpr ⟨(k : F), hk', rfl⟩)
      have hkd' : (4 : F) * ep.e * ac * (k : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hkd
      have ha_d := FractionalIdeal.mul_mem_mul hkd' ha_diff
      rw [mul_one] at ha_d
      have hexp := hall (a, 0) k hk
      have harg : (∑ w : InfinitePlace F, 2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k : F) : ℂ) *
            ((realEmb w ac : ℂ) * (realEmb w (rmLevelU0 (P.t cl) ep.e N₂ (a, 0)) : ℂ) +
              (realEmb w (rmLevelU1 (P.t cl) ep.e N₂ (a, 0)) : ℂ))) =
          2 * (∑ w : InfinitePlace F, (realEmb w (((4 : F) * ep.e * ac * (k : F)) *
              rmLevelU0 (P.t cl) ep.e N₂ (a, 0)) : ℂ)) := by
        have hu1 : rmLevelU1 (P.t cl) ep.e N₂ (a, 0) = 0 := by simp [rmLevelU1]
        simp_rw [hu1, map_zero, Complex.ofReal_zero, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [map_mul, map_ofNat, Complex.ofReal_mul,
          Complex.ofReal_ofNat]; ring
      unfold chi_ev at hexp; rw [harg] at hexp
      have htr_1 : Complex.exp (Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
            (realEmb w (((4 : F) * ep.e * ac * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * (ep.e * m))) : ℂ))) = 1 := by
        have hdiv : Complex.exp (Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
            (realEmb w (((4 : F) * ep.e * ac * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * (ep.e * m))) : ℂ))) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              2 * (realEmb w (((4 : F) * ep.e * ac * (k : F)) * (rmLevelU0 (P.t cl) ep.e N₂ (a, 0) -
                ((N₂ : F) * ep.e)⁻¹ * (ep.e * m))) : ℂ)) =
            Complex.exp (Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
              (realEmb w (((4 : F) * ep.e * ac * (k : F)) * rmLevelU0 (P.t cl) ep.e N₂ (a, 0)) : ℂ))) := by
          rw [← Complex.exp_add]; congr 1
          rw [← Finset.mul_sum, ← mul_add, ← mul_add, ← Finset.sum_add_distrib]
          congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [map_mul, map_sub, Complex.ofReal_mul, Complex.ofReal_sub]; ring
        rw [exp_pi_I_two_trace_eq_one' ha_d, mul_one, hexp] at hdiv; exact hdiv
      have harg2 : Real.pi * Complex.I * (2 * ∑ w : InfinitePlace F,
            (realEmb w (((4 : F) * ep.e * ac * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * (ep.e * m))) : ℂ)) =
          ((Algebra.trace ℚ F (((4 : F) * ep.e * ac * (k : F) / (N₂ : F)) * m) : ℚ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
        rw [← Complex.ofReal_sum, sum_realEmb_eq_trace]
        have heq : ((4 : F) * ep.e * ac * (k : F)) * (((N₂ : F) * ep.e)⁻¹ * (ep.e * m)) =
            ((4 : F) * ep.e * ac * (k : F) / (N₂ : F)) * m := by field_simp [he0, hN2_ne]
        rw [heq]; push_cast; ring
      rw [harg2, Complex.exp_eq_one_iff] at htr_1; obtain ⟨n, hn⟩ := htr_1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact ⟨n, Rat.cast_injective (α := ℂ) (by simpa [Algebra.traceForm_apply] using
        (mul_right_cancel₀ hpi hn).symm)⟩
    have h4mul : ((4 : F) * ep.e * ac * (k : F)) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmemN : (N₂ : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
          (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        FractionalIdeal.mem_singleton_mul.mpr ⟨(4 : F), (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨4, rfl⟩,
          by rw [hN2_eq, Nat.cast_mul, Nat.cast_ofNat]; ring⟩
      rw [mul_one] at hmemN
      have hq4 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (N₂ : F) *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hmemN)
          (FractionalIdeal.zero_le _)
      exact hq4 (FractionalIdeal.mem_singleton_mul.mpr ⟨_, hmem4, by field_simp [hN2_ne]⟩)
    obtain ⟨z₀, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hz
    convert FractionalIdeal.mem_coeToSubmodule.mp <|
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem z₀
        (FractionalIdeal.mem_coeToSubmodule.mpr h4mul) using 1
    rw [Algebra.smul_def]; ring
  have hD_le : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) * FractionalIdeal.dual ℤ ℚ 1 := by
    intro w hw
    have hw' : w ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
          (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)) := by
      have heq : (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
            (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
            FractionalIdeal.dual ℤ ℚ 1 =
          (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [Nat.cast_ofNat] using cuspBaseUnit_dual_eq he0 (by norm_num : (4 : ℕ) ≠ 0) ac
      have hprod_eq : (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
            (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)) =
          FractionalIdeal.dual ℤ ℚ 1 := by
        rw [← heq]
        calc _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
                (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)) *
              ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
                (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
                FractionalIdeal.dual ℤ ℚ 1) := by simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = _ := by
            rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr h4e)
              (cuspBaseUnit he0 (by norm_num) ac).ne_zero), one_mul]
      rwa [hprod_eq]
    have hprod_le : (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
          (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)) ≤
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) * FractionalIdeal.dual ℤ ℚ 1 := by
      refine FractionalIdeal.mul_le.mpr fun x hx y hy ↦ ?_
      obtain ⟨u, hu, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp (hu : u ∈ _ ⊔ _)
      have hy₁' : (4 : F) * ep.e * y₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hy₁'' : y₁ ∈ ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e))⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
          rw [Nat.cast_ofNat] at hy₁; exact FractionalIdeal.mem_coeToSubmodule.mp hy₁
        obtain ⟨d, hd, hd_eq⟩ := FractionalIdeal.mem_singleton_mul.mp (by
          rwa [FractionalIdeal.spanSingleton_inv] at hy₁'')
        rwa [hd_eq, mul_inv_cancel_left₀ h4e]
      have hy₂' : (4 : F) * ep.e * y₂ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * ac) := by
        have hy₂'' : y₂ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ac * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [mul_one]; exact hy₂
        obtain ⟨c, hc, hc_eq⟩ := FractionalIdeal.mem_singleton_mul.mp hy₂''
        have hm : (4 : F) * ep.e * y₂ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * ac) *
            (1 : FractionalIdeal (𝓞 F)⁰ F) :=
          FractionalIdeal.mem_singleton_mul.mpr ⟨c, hc, by rw [hc_eq]; ring⟩
        rwa [mul_one] at hm
      rw [mul_add, mul_add]
      exact FractionalIdeal.mem_coeToSubmodule.mp <|
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
            FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
          (FractionalIdeal.mem_coeToSubmodule.mpr (hJ_d (FractionalIdeal.mul_mem_mul hx hy₁')))
          (FractionalIdeal.mem_coeToSubmodule.mpr (hJ_ac (FractionalIdeal.mul_mem_mul hx hy₂')))
    exact hprod_le hw'
  let uD := Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have h1_le : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) := by
    have hmul := mul_le_mul_of_nonneg_right hD_le (FractionalIdeal.zero_le (uD⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    have hmul' : (uD : FractionalIdeal (𝓞 F)⁰ F) * (uD⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = 1 := Units.mul_inv uD
    change (uD : FractionalIdeal (𝓞 F)⁰ F) * (uD⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) * (uD : FractionalIdeal (𝓞 F)⁰ F)) *
        (uD⁻¹ : FractionalIdeal (𝓞 F)⁰ F) at hmul
    rwa [hmul', mul_assoc, hmul', mul_one] at hmul
  have h1_mul : (1 : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (q : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_one]; exact h1_le (FractionalIdeal.one_mem_one _)
  obtain ⟨a, ha, ha_eq⟩ := FractionalIdeal.mem_singleton_mul.mp h1_mul
  obtain ⟨a0, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha
  have haq : (q : 𝓞 F) * a0 = 1 := IsFractionRing.injective (𝓞 F) F <| by
    rw [map_mul, map_natCast, map_one]; exact ha_eq.symm
  have hnorm := congrArg (Algebra.norm ℤ) haq
  rw [map_mul, map_one, show (q : 𝓞 F) = algebraMap ℤ (𝓞 F) (q : ℤ) from
    (map_natCast (algebraMap ℤ (𝓞 F)) q).symm, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank] at hnorm
  have hle : ((q : ℤ) ^ Module.finrank ℚ F).natAbs ≤ 1 :=
    Int.natAbs_le_of_dvd_ne_zero ⟨Algebra.norm ℤ a0, by linarith⟩ one_ne_zero
  have hg : Module.finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hpow : 16 ≤ q ^ Module.finrank ℚ F := le_trans hq_ge (Nat.le_self_pow hg q)
  have hnat : ((q : ℤ) ^ Module.finrank ℚ F).natAbs = q ^ Module.finrank ℚ F := by simp [Int.natAbs_pow]
  omega

end CuspCharKerEv
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
