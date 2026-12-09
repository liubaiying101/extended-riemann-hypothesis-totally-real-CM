module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspPoisson
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Additive Characters and Quadratic Factors for Level-`N₂` Theta Cusp Limits (`ThetaCuspNormSq`)

Defines the base integral ideal `cuspEvBaseInt`, the quadratic phase `Q0_ev`, and the additive
character `chi_ev` on `RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)` arising in the norm-squared
expansion of `cuspEvGaussSum`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspNormSqEv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Integral ideal `J_ev = cuspBaseUnit 4 ep.e ac ∩ 𝓞_F`. -/
def cuspEvBaseInt (ep : ExtParams P 𝔫 cl) (ac : F) : Ideal (𝓞 F) :=
  cuspBaseIntIdeal (ne_zero_of_isTotallyPositive ep.he.2.1) (by norm_num : (4 : ℕ) ≠ 0) ac

lemma cuspEvBaseInt_ne_bot (ep : ExtParams P 𝔫 cl) (ac : F) : cuspEvBaseInt ep ac ≠ ⊥ :=
  cuspBaseIntIdeal_ne_bot (ne_zero_of_isTotallyPositive ep.he.2.1) (by norm_num : (4 : ℕ) ≠ 0) ac

lemma cuspEvPeriodInt_le_base (ep : ExtParams P 𝔫 cl) (ac : F) :
    cuspEvPeriodInt ep ac ≤ cuspEvBaseInt ep ac := fun x hx ↦ by
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hx' : (x : F) ∈ (cuspEvPeriodUnit ep ac : FractionalIdeal (𝓞 F)⁰ F) := hx
  rw [cuspEvPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hx'
  obtain ⟨j, hj, hj_eq⟩ := hx'
  change (x : F) ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)
  have hm := ((cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).smul_mem (2 * (extEvenLevel F 𝔫 : 𝓞 F) * (cuspEvDenom ep).1) hj
  rw [Algebra.smul_def, map_mul, map_mul, map_ofNat, map_natCast, ← hj_eq] at hm
  exact hm

lemma finset_sum_char_eq_ev {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A → ℂ) (hadd : ∀ x y, f (x + y) = f x * f y) :
    ∑ x : A, f x = if ∀ x, f x = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with hall
  · simp [hall]
  · push Not at hall; obtain ⟨a, ha⟩ := hall
    have hshift : f a * ∑ x : A, f x = ∑ x : A, f x := by
      rw [Finset.mul_sum]
      calc ∑ x : A, f a * f x = ∑ x : A, f (a + x) := Finset.sum_congr rfl fun x _ ↦ (hadd a x).symm
        _ = ∑ x : A, f x := Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl
    exact (mul_eq_zero.mp (show (f a - 1) * ∑ x : A, f x = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr ha)

lemma mem_cuspEvBaseInt_iff_forall_exp_eq_one (ep : ExtParams P 𝔫 cl) (ac : F) (h : 𝓞 F) :
    h ∈ cuspEvBaseInt ep ac ↔
      ∀ v : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (h : F) : ℂ) *
          (realEmb w ac : ℂ) * (realEmb w (v : F) : ℂ)) = 1 := by
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have h4e : (4 : F) * ep.e ≠ 0 := mul_ne_zero (by norm_num) he0
  have hmem_iff : h ∈ cuspEvBaseInt ep ac ↔
      (4 : F) * ep.e * (h : F) * ac ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    constructor
    · intro hh
      have h1 := cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
        (FractionalIdeal.mem_singleton_mul.mpr ⟨(h : F), hh, rfl⟩)
      convert h1 using 1; push_cast; ring
    · intro hh
      change (h : F) ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)
      have hneI : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr h4e
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * (h : F)) *
            (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) ≤
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        intro x hx; rw [FractionalIdeal.mem_singleton_mul] at hx; obtain ⟨y, hy, rfl⟩ := hx
        have hy_sup : y ∈ ((((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e))⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
              Submodule (𝓞 F) F) ⊔
            ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) := hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy_sup
        rw [mul_add]; refine FractionalIdeal.mem_coeToSubmodule.mp <|
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
        · have hy₁' : y₁ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e))⁻¹ *
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.mem_coeToSubmodule.mp hy₁
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy₁'
          obtain ⟨d₁, hd₁, hd₁_eq⟩ := hy₁'
          have hhd := FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨h, rfl⟩) hd₁
          rw [one_mul] at hhd
          refine FractionalIdeal.mem_coeToSubmodule.mpr (by convert hhd using 1; rw [hd₁_eq]; field_simp [h4e])
        · have hy₂' : y₂ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ac * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [mul_one]; exact FractionalIdeal.mem_coeToSubmodule.mp hy₂
          obtain ⟨u, hu, hu_eq⟩ := FractionalIdeal.mem_singleton_mul.mp hy₂'
          have hhu := FractionalIdeal.mul_mem_mul hu hh; rw [one_mul] at hhu
          refine FractionalIdeal.mem_coeToSubmodule.mpr (by convert hhu using 1; rw [hu_eq]; ring)
      rw [cuspBaseUnit_val]
      have hmul := mul_le_mul_of_nonneg_left hle (FractionalIdeal.zero_le
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
          (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹))
      have hleft : (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
            (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * (h : F)) *
              (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F)) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (h : F) := by
        rw [show FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e * (h : F)) =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (h : F) from map_mul _ _ _]
        calc _ = ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
              (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
              (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((4 : F) * ep.e) *
                (cuspDualUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F))) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (h : F) := by simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = _ := by rw [inv_mul_cancel₀ (mul_ne_zero hneI (cuspDualUnit he0 (by norm_num) ac).ne_zero), one_mul]
      rw [hleft] at hmul; exact hmul (FractionalIdeal.mem_spanSingleton_self _ _)
  rw [hmem_iff, FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]; constructor
  · intro hdual v
    have htv : ((4 : F) * ep.e * (h : F) * ac) * (v : F) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]; intro x hx
      have hvx : (v : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [one_mul] using FractionalIdeal.mul_mem_mul
          ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨v, rfl⟩) hx
      simpa [Algebra.traceForm_apply, mul_assoc] using hdual ((v : F) * x) hvx
    convert exp_pi_I_two_trace_eq_one' htv using 2; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  · intro hexp x hx; obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
    have hv := hexp v
    have harg : Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (h : F) : ℂ) *
            (realEmb w ac : ℂ) * (realEmb w (v : F) : ℂ) =
        (((Algebra.trace ℚ F (((4 : F) * ep.e * (h : F) * ac) * (v : F)) : ℚ) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      rw [← sum_realEmb_eq_trace, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [harg, Complex.exp_eq_one_iff] at hv; obtain ⟨m, hm⟩ := hv
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmq : Algebra.trace ℚ F (((4 : F) * ep.e * (h : F) * ac) * (v : F)) = (m : ℚ) := by
      exact_mod_cast mul_right_cancel₀ hpi hm
    exact ⟨m, by simpa [Algebra.traceForm_apply] using hmq.symm⟩

def Q0_ev (ep : ExtParams P 𝔫 cl) (ac : F) (k : 𝓞 F) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
    (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k : F) : ℂ) ^ 2 * (realEmb w ac : ℂ))

def chi_ev (ep : ExtParams P 𝔫 cl) (ac : F)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (k : 𝓞 F) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
    2 * (4 * (realEmb w ep.e : ℂ)) * (realEmb w (k : F) : ℂ) *
      ((realEmb w ac : ℂ) * (realEmb w (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) : ℂ) +
        (realEmb w (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) : ℂ)))

lemma u0_sub_rmThetaLift_mem (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s -
      rmThetaLift (P.t cl) ep.e (extEvenLevel F 𝔫) s.1 ∈ rmLatIdeal0 (F := F) := by
  by_cases hs : s.1 = 0
  · simp only [rmLevelU0, hs, ↓reduceIte, zero_sub, neg_mem_iff]
    exact rmThetaLift_zero_mem_lat (P.t cl) ep.e (extEvenLevel F 𝔫)
  · simp only [rmLevelU0, hs, ↓reduceIte, sub_self]; exact zero_mem _

lemma u1_sub_rmDualLift1_mem (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s -
      rmDualLift1 (P.t cl) ep.e (extEvenLevel F 𝔫) s.2 ∈ rmLatIdeal1 (P.t cl) := by
  by_cases hs : s.2 = 0
  · simp only [rmLevelU1, hs, ↓reduceIte, zero_sub, neg_mem_iff]
    exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t cl)).submoduleOf
      (rmDualIdeal1 ep.e (extEvenLevel F 𝔫)))).mp
      (Quotient.out_eq (0 : RMDualIndex1 (P.t cl) ep.e (extEvenLevel F 𝔫)))
  · simp only [rmLevelU1, hs, ↓reduceIte, sub_self]; exact zero_mem _

lemma chi_ev_add_s (ep : ExtParams P 𝔫 cl) (ac : F)
    (s₁ s₂ : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) {k : 𝓞 F}
    (hk : k ∈ cuspEvBaseInt ep ac) :
    chi_ev ep ac (s₁ + s₂) k = chi_ev ep ac s₁ k * chi_ev ep ac s₂ k := by
  let N₂ := extEvenLevel F 𝔫; let u0 := rmLevelU0 (P.t cl) ep.e N₂; let u1 := rmLevelU1 (P.t cl) ep.e N₂
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have h0_lift : rmThetaLift (P.t cl) ep.e N₂ (s₁ + s₂).1 -
      (rmThetaLift (P.t cl) ep.e N₂ s₁.1 + rmThetaLift (P.t cl) ep.e N₂ s₂.1) ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq (rmLatIdeal0.submoduleOf (rmDualIdeal0 (P.t cl) ep.e N₂))).mp
      ((Quotient.out_eq (s₁ + s₂).1).trans ((Submodule.Quotient.mk_add _).trans
        (congrArg₂ (· + ·) (Quotient.out_eq s₁.1) (Quotient.out_eq s₂.1))).symm)
  have h1_lift : rmDualLift1 (P.t cl) ep.e N₂ (s₁ + s₂).2 -
      (rmDualLift1 (P.t cl) ep.e N₂ s₁.2 + rmDualLift1 (P.t cl) ep.e N₂ s₂.2) ∈ rmLatIdeal1 (P.t cl) :=
    (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N₂))).mp
      ((Quotient.out_eq (s₁ + s₂).2).trans ((Submodule.Quotient.mk_add _).trans
        (congrArg₂ (· + ·) (Quotient.out_eq s₁.2) (Quotient.out_eq s₂.2))).symm)
  have h0_mem : u0 (s₁ + s₂) - (u0 s₁ + u0 s₂) ∈ rmLatIdeal0 (F := F) := by
    have h := add_mem (u0_sub_rmThetaLift_mem ep (s₁ + s₂))
      (sub_mem h0_lift (add_mem (u0_sub_rmThetaLift_mem ep s₁) (u0_sub_rmThetaLift_mem ep s₂)))
    convert h using 1; abel
  have h1_mem : u1 (s₁ + s₂) - (u1 s₁ + u1 s₂) ∈ rmLatIdeal1 (P.t cl) := by
    have h := add_mem (u1_sub_rmDualLift1_mem ep (s₁ + s₂))
      (sub_mem h1_lift (add_mem (u1_sub_rmDualLift1_mem ep s₁) (u1_sub_rmDualLift1_mem ep s₂)))
    convert h using 1; abel
  have hk_ac : (4 : F) * ep.e * (k : F) * ac ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hk' : (k : F) ∈ (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) := hk
    have h1 := cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
      (FractionalIdeal.mem_singleton_mul.mpr ⟨(k : F), hk', rfl⟩)
    convert h1 using 1; push_cast; ring
  have hk_e : (4 : F) * ep.e * (k : F) ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (4 * k) ep.he.1
    rw [Algebra.smul_def, map_mul, map_ofNat] at hm
    refine FractionalIdeal.mem_coeToSubmodule.mp (by convert hm using 1; ring)
  have h1_dual : (u1 (s₁ + s₂) - (u1 s₁ + u1 s₂)) ∈
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal (P.t cl)]; exact h1_mem
  have hterm0 : ((4 : F) * ep.e * (k : F) * ac) * (u0 (s₁ + s₂) - (u0 s₁ + u0 s₂)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [mul_one] using FractionalIdeal.mul_mem_mul hk_ac h0_mem
  have hterm1 : ((4 : F) * ep.e * (k : F)) * (u1 (s₁ + s₂) - (u1 s₁ + u1 s₂)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul hk_e h1_dual
    rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hm
  have h1 := exp_pi_I_two_trace_eq_one' (FractionalIdeal.mem_coeToSubmodule.mp <|
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hterm0 hterm1)
  unfold chi_ev; symm
  rw [← Complex.exp_add, ← mul_one (Complex.exp _), ← h1, ← Complex.exp_add]
  congr 1; rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_add, map_sub, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  dsimp only [N₂, u0, u1]; ring

lemma Q0_mul_chi_ev_add (ep : ExtParams P 𝔫 cl) (ac : F)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) {k₁ k₂ : 𝓞 F}
    (_hk₁ : k₁ ∈ cuspEvBaseInt ep ac) (hk₂ : k₂ ∈ cuspEvBaseInt ep ac) :
    Q0_ev ep ac (k₁ + k₂) * chi_ev ep ac s (k₁ + k₂) =
      (Q0_ev ep ac k₁ * chi_ev ep ac s k₁) * (Q0_ev ep ac k₂ * chi_ev ep ac s k₂) := by
  have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hcross : (4 : F) * ep.e * ac * (k₂ : F) * (k₁ : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hk2d := cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
      (FractionalIdeal.mem_singleton_mul.mpr ⟨(k₂ : F), hk₂, rfl⟩)
    have hm := FractionalIdeal.mul_mem_mul hk2d ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨k₁, rfl⟩)
    rw [mul_one] at hm; convert hm using 1
  have h1 := exp_pi_I_two_trace_eq_one' hcross
  symm; calc
    (Q0_ev ep ac k₁ * chi_ev ep ac s k₁) * (Q0_ev ep ac k₂ * chi_ev ep ac s k₂) =
      ((Q0_ev ep ac k₁ * chi_ev ep ac s k₁) * (Q0_ev ep ac k₂ * chi_ev ep ac s k₂)) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (realEmb w ((4 : F) * ep.e * ac * (k₂ : F) * (k₁ : F)) : ℂ)) := by rw [h1, mul_one]
    _ = Q0_ev ep ac (k₁ + k₂) * chi_ev ep ac s (k₁ + k₂) := by
      unfold Q0_ev chi_ev
      simp only [← Complex.exp_add]; congr 1
      simp only [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring

lemma Q0_mul_chi_ev_period (ep : ExtParams P 𝔫 cl) (ac : F)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (k : 𝓞 F) {z : 𝓞 F}
    (hz : z ∈ cuspEvPeriodInt ep ac) :
    Q0_ev ep ac (k + z) * chi_ev ep ac s (k + z) = Q0_ev ep ac k * chi_ev ep ac s k := by
  have h01 : Q0_ev ep ac z = 1 := by
    have h2 := cuspCosetPhase_ev_add_period ep ac 0 0 hz
    have h00 : cuspCosetPhase ep.e 4 ac (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) 0)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) 0) 0 = 1 := by
      simp [cuspCosetPhase, rmLevelU0, rmLevelU1]
    rw [zero_add, h00] at h2
    unfold Q0_ev; rw [← h2]; unfold cuspCosetPhase
    congr 1; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [rmLevelU0, rmLevelU1]; ring
  have h_chi : chi_ev ep ac s z = 1 := by
    have h1 := cuspCosetPhase_ev_add_period ep ac s 0 hz
    have h2 : cuspCosetPhase ep.e 4 ac (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) z =
        chi_ev ep ac s z * Q0_ev ep ac z *
          cuspCosetPhase ep.e 4 ac (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
            (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) 0 := by
      unfold cuspCosetPhase chi_ev Q0_ev
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_zero, zero_add, map_add, Complex.ofReal_add]; norm_num; ring
    rw [zero_add, h2, h01, mul_one] at h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans (one_mul _).symm)
  have hkz : (4 : F) * ep.e * ac * (z : F) * (k : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hk := cuspEvPeriodInt_le_base ep ac hz
    have he0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hzd := cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
      (FractionalIdeal.mem_singleton_mul.mpr ⟨(z : F), hk, rfl⟩)
    have hm := FractionalIdeal.mul_mem_mul hzd ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨k, rfl⟩)
    rw [mul_one] at hm; exact hm
  have h1 := exp_pi_I_two_trace_eq_one' hkz
  symm; calc
    Q0_ev ep ac k * chi_ev ep ac s k =
      ((Q0_ev ep ac k * chi_ev ep ac s k) * Q0_ev ep ac z) * chi_ev ep ac s z *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          2 * (realEmb w ((4 : F) * ep.e * ac * (z : F) * (k : F)) : ℂ)) := by
        rw [h01, h_chi, h1, mul_one, mul_one, mul_one]
    _ = Q0_ev ep ac (k + z) * chi_ev ep ac s (k + z) := by
      unfold Q0_ev chi_ev
      simp only [← Complex.exp_add]; congr 1
      simp only [← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring

end CuspNormSqEv
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
