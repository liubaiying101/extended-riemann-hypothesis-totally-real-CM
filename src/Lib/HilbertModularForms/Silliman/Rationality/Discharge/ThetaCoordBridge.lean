module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoisson
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Nagata

/-!
# Level Theta Coordinate Bridge (`ThetaCoordBridge`)

Bridges `rmLevelThetaCoord (P.t cl) ep.e 1 ep.r' τ s 0` to `rmThetaAb ep.e 1 (r' u₀) (r' u₁) τ`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CoordBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Exact bridge between `rmLevelThetaCoord (P.t cl) ep.e 1 ep.r' τ s 0` and `rmThetaAb`. -/
theorem rmLevelThetaCoord_eq_mu_mul_rmThetaAb {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) (τ : HilbertHalfSpace F) :
    let N := ep.r' * ep.r' * 1
    let M := Nat.card (RMLevelIndex (P.t cl) ep.e N)
    let u₀ := rmLevelU0 (P.t cl) ep.e N s
    let u₁ := rmLevelU1 (P.t cl) ep.e N s
    rmLevelThetaCoord (P.t cl) ep.e 1 ep.r' τ s 0 =
      Complex.exp (-Real.pi * Complex.I * ((M : ℂ) + 1) * (N : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w (ep.e * u₀ * u₁) : ℂ)) *
        rmThetaAb ep.e 1 (ep.r' * u₀) (ep.r' * u₁) τ := by
  classical
  intro N M u₀ u₁
  have hN0 : N ≠ 0 := ep.hr2n_ne_zero
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hNe0 : (N : F) * ep.e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0
  have hM_card : M = (N ^ Module.finrank ℚ F * polDegree (P.t cl) ep.e) ^ 2 :=
    card_rmLevelIndex (P.t cl) ep.he hN0
  have hM_odd : Odd M := by
    rw [hM_card]; exact (((ep.hr'.mul ep.hr').mul odd_one).pow.mul (odd_polDegree_of_isOddPolChoice ep.he)).pow
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hM_div2 : (M : ℂ) + 1 = 2 * ((M / 2 : ℕ) : ℂ) + 2 := by
    exact_mod_cast (show M + 1 = 2 * (M / 2) + 2 by
      have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; omega)
  have hM_divr : ((M / ep.r' : ℕ) : ℂ) * (ep.r' : ℂ) = (M : ℂ) := by
    have hrM : ep.r' ∣ M := by
      rw [hM_card]; exact dvd_trans (dvd_trans ⟨ep.r' * 1, by ring⟩
        (dvd_pow_self N (by have := Module.finrank_pos (R := ℚ) (M := F); omega)))
        (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero))
    exact_mod_cast Nat.div_mul_cancel hrM
  have h0_mem : u₀ ∈ rmDualIdeal0 (P.t cl) ep.e N := by
    by_cases h1 : s.1 = 0 <;> simp [u₀, rmLevelU0, h1, rmThetaLift_mem]
  have h1_mem : u₁ ∈ rmDualIdeal1 ep.e N := by
    by_cases h2 : s.2 = 0 <;> simp [u₁, rmLevelU1, h2]
    exact (Quotient.out s.2 : rmDualIdeal1 ep.e N).2
  have hu1_dual : ((N : F) * ep.e) * u₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := h1_mem
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨_, _, hyz⟩ := h; change ((N : F) * ep.e) * u₁ ∈ _
    rwa [hyz, ← mul_assoc, mul_inv_cancel₀ hNe0, one_mul]
  have hu0_int : (M : F) * u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice (P.t cl) ep.he hN0 τ₀ <|
      (mem_rmDualLattice_periodMap_iff (P.t cl) he0 hN0 τ₀ ![u₀, u₁]).mpr ⟨h0_mem, h1_mem⟩
    have hMy : M • ![u₀, u₁] = y := rmPeriodMap_injective τ₀ (by rw [map_nsmul, hy_eq])
    have h1 := (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1
    rwa [← hMy, Pi.smul_apply, nsmul_eq_mul] at h1
  let S_u : ℂ := ∑ w : InfinitePlace F, (realEmb w (ep.e * u₀ * u₁) : ℂ)
  have hrat_num : ∀ {z : F}, z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) →
      ((Algebra.trace ℚ F z).num : ℚ) = Algebra.trace ℚ F z := fun {z} hz ↦ by
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hz 1 (FractionalIdeal.one_mem_one _)
    rw [← (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = Algebra.trace ℚ F z), Rat.num_intCast]
  have htr_pair : (((Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * ep.e) * u₁))).num : ℤ) : ℂ) =
      (M : ℂ) * (N : ℂ) * S_u := by
    have hm := FractionalIdeal.mul_mem_mul hu0_int hu1_dual; rw [one_mul] at hm
    have hq : ((Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * ep.e) * u₁))).num : ℚ) =
        (M : ℚ) * (N : ℚ) * Algebra.trace ℚ F (ep.e * u₀ * u₁) := by
      rw [hrat_num hm, show ((M : F) * u₀) * (((N : F) * ep.e) * u₁) = ((M : ℚ) * (N : ℚ)) • (ep.e * u₀ * u₁) by
        rw [Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq; push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  have hterm (x : 𝓞 F) :
      Complex.exp (-Real.pi * Complex.I * ((M : ℂ) + 1) * (N : ℂ) * S_u) *
          rmThetaTerm ep.e 1 τ ((ep.r' : F) * u₀) (fun w ↦ (realEmb w ((ep.r' : F) * u₁) : ℂ)) x =
        ((zetaLevelComplex (P.t cl) ep.e 1 ep.r' ^ rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x : ℂˣ) : ℂ) *
          eF (rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s x) τ := by
    let S_x : ℂ := ∑ w : InfinitePlace F, (realEmb w (ep.e * (x : F) * u₁) : ℂ)
    have htr_term : (((Algebra.trace ℚ F ((x : F) * (((N : F) * ep.e) * u₁))).num : ℤ) : ℂ) = (N : ℂ) * S_x := by
      have hm : (x : F) * (((N : F) * ep.e) * u₁) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← Algebra.smul_def]; exact Submodule.smul_mem _ x hu1_dual
      have hq : ((Algebra.trace ℚ F ((x : F) * (((N : F) * ep.e) * u₁))).num : ℚ) =
          (N : ℚ) * Algebra.trace ℚ F (ep.e * (x : F) * u₁) := by
        rw [hrat_num hm, show (x : F) * (((N : F) * ep.e) * u₁) = (N : ℚ) • (ep.e * (x : F) * u₁) by
          rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
      have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq; push_cast at hc
      rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
    have hζ : ((zetaLevelComplex (P.t cl) ep.e 1 ep.r' ^
          rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x : ℂˣ) : ℂ) =
        Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (N : ℂ) * S_u +
          2 * Real.pi * Complex.I * (ep.r' : ℂ) * S_x) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaLevelComplex, Units.val_mk0, ← Complex.exp_intCast_mul]
      congr 1; dsimp only [rmLevelPhaseInt]
      rw [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      dsimp only [M, N, u₀, u₁] at htr_pair htr_term hM0 hM_divr
      rw [htr_pair, htr_term]
      have h_mr : ((Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) / ep.r' : ℕ) : ℂ) *
          ((↑(ep.r' * ep.r' * 1) : ℂ) * S_x) =
          (Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) : ℂ) * ((ep.r' : ℂ) * S_x) := by
        rw [show (↑(ep.r' * ep.r' * 1) : ℂ) = (ep.r' : ℂ) * (ep.r' : ℂ) by push_cast; ring]
        linear_combination ((ep.r' : ℂ) * S_x) * hM_divr
      rw [h_mr]; field_simp [hM0]; ring
    rw [rmThetaTerm, hζ, eF, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hN_eq : (N : ℂ) = (ep.r' : ℂ) * (ep.r' : ℂ) := by push_cast [N]; ring
    have hq_sum : ∑ w : InfinitePlace F, (realEmb w (rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s x) : ℂ) * (τ w : ℂ) =
        ∑ w : InfinitePlace F, ((1 : ℝ) * realEmb w ep.e : ℂ) *
          (realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) ^ 2 * (τ w : ℂ) / 2 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change (realEmb w (((1 : ℕ) : F) / 2 * ep.e * ((x : F) + (ep.r' : F) * u₀) ^ 2) : ℂ) * (τ w : ℂ) = _
      simp only [map_div₀, map_mul, map_add, map_pow, map_natCast, map_ofNat]; push_cast; ring
    have hlin_sum : ∑ w : InfinitePlace F, ((1 : ℝ) * realEmb w ep.e : ℂ) *
        (2 * (realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) * (realEmb w ((ep.r' : F) * u₁) : ℂ)) =
        2 * (ep.r' : ℂ) * S_x + 2 * (N : ℂ) * S_u := by
      rw [show 2 * (ep.r' : ℂ) * S_x + 2 * (N : ℂ) * S_u = ∑ w : InfinitePlace F,
          (2 * (ep.r' : ℂ) * (realEmb w (ep.e * (x : F) * u₁) : ℂ) +
            2 * ((ep.r' : ℂ) * (ep.r' : ℂ)) * (realEmb w (ep.e * u₀ * u₁) : ℂ)) by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hN_eq]]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_one, one_mul]; ring
    have htau_split : ∑ w : InfinitePlace F, ((1 : ℕ) : ℝ) * realEmb w ep.e *
        ((realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) ^ 2 * (τ w : ℂ) +
          2 * (realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) * (realEmb w ((ep.r' : F) * u₁) : ℂ)) =
        (∑ w : InfinitePlace F, ((1 : ℝ) * realEmb w ep.e : ℂ) *
          (realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) ^ 2 * (τ w : ℂ)) +
          (2 * (ep.r' : ℂ) * S_x + 2 * (N : ℂ) * S_u) := by
      rw [← hlin_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ by push_cast; ring
    rw [htau_split, hq_sum]
    have htau_2 : Real.pi * Complex.I * ∑ w : InfinitePlace F, ((1 : ℝ) * realEmb w ep.e : ℂ) *
        (realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) ^ 2 * (τ w : ℂ) =
        2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((1 : ℝ) * realEmb w ep.e : ℂ) *
          (realEmb w ((x : F) + (ep.r' : F) * u₀) : ℂ) ^ 2 * (τ w : ℂ) / 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination htau_2 - (Real.pi * Complex.I * (N : ℂ) * S_u) * hM_div2
  have hsum_lhs : HasSum (fun x : 𝓞 F ↦
      Complex.exp (-Real.pi * Complex.I * ((M : ℂ) + 1) * (N : ℂ) * S_u) *
        rmThetaTerm ep.e 1 τ ((ep.r' : F) * u₀) (fun w ↦ (realEmb w ((ep.r' : F) * u₁) : ℂ)) x)
      (Complex.exp (-Real.pi * Complex.I * ((M : ℂ) + 1) * (N : ℂ) * S_u) *
        rmThetaAb ep.e 1 (ep.r' * u₀) (ep.r' * u₁) τ) :=
    (summable_rmThetaTerm ep.he.2.1 one_ne_zero τ _ _).hasSum.mul_left _
  let proj : 𝓞 F → PosSupport (rmThetaQLattice (P.t cl) ep.he.2.1 hN0) := fun x ↦
    ⟨rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s x, rmLevelQuadExp_mem_posSupport (P.t cl) ep.he odd_one ep.hr' s x⟩
  have hsum_fib : HasSum (fun ν : PosSupport (rmThetaQLattice (P.t cl) ep.he.2.1 hN0) ↦
      (rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' s (zetaLevelComplex (P.t cl) ep.e 1 ep.r')).coeff ν *
        eF ν.1 τ)
      (Complex.exp (-Real.pi * Complex.I * ((M : ℂ) + 1) * (N : ℂ) * S_u) *
        rmThetaAb ep.e 1 (ep.r' * u₀) (ep.r' * u₁) τ) := by
    refine ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr
      (hsum_lhs.congr_fun fun x ↦ (hterm x).symm)).sigma fun ν ↦ ?_
    let s_fib := (finite_rmLevelQuadExp_fiber (P.t cl) ep.he.2.1 one_ne_zero s ν.1).toFinset
    have : Finite {x // proj x = ν} :=
      ((finite_rmLevelQuadExp_fiber (P.t cl) ep.he.2.1 one_ne_zero s ν.1).subset
        (t := {x | proj x = ν}) fun _ hx ↦ congrArg Subtype.val hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _
    let e_fib : {x // proj x = ν} ≃ s_fib :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hfib : ∑ y : {x // proj x = ν},
        ((zetaLevelComplex (P.t cl) ep.e 1 ep.r' ^ rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s y.1 : ℂˣ) : ℂ) *
          eF (rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s y.1) τ =
        (rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' s (zetaLevelComplex (P.t cl) ep.e 1 ep.r')).coeff ν *
          eF ν.1 τ := by
      rw [Fintype.sum_equiv e_fib
        (fun y ↦ ((zetaLevelComplex (P.t cl) ep.e 1 ep.r' ^
            rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s y.1 : ℂˣ) : ℂ) *
          eF (rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s y.1) τ)
        (fun x ↦ ((zetaLevelComplex (P.t cl) ep.e 1 ep.r' ^
            rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x.1 : ℂˣ) : ℂ) *
          eF (rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s x.1) τ)
        (fun _ ↦ rfl),
        Finset.sum_coe_sort s_fib (fun x ↦ ((zetaLevelComplex (P.t cl) ep.e 1 ep.r' ^
            rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x : ℂˣ) : ℂ) *
          eF (rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s x) τ)]
      change (∑ x ∈ s_fib, _) = (∑ x ∈ s_fib, _) * _
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by
        rw [show rmLevelQuadExp (P.t cl) ep.e 1 ep.r' s x = ν.1 from (Set.Finite.mem_toFinset _).mp hx]
    rw [← hfib]; exact hasSum_fintype _
  exact (hasSum_rmLevelThetaCoord_zero_eq_qSeries (P.t cl) ep.he odd_one ep.hr' τ s).unique hsum_fib

end CoordBridge

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
