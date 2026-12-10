module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalLat
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivision
import Mathlib.Tactic.Lemma

/-!
# Global Convergence of Orbit Sums `orbitSumLat ℂ` on `ℍ^F` (`M2a`)

Proves:
1. `summable_norm_eF_posSupport_any`: for ANY fractional ideal `M_hi` and `z : HilbertHalfSpace F`,
   `Summable fun ν : PosSupport M_hi ↦ ‖eF ν.1 z‖`.
2. `isConvergentQSeries_orbitSumLat`: every `U`-orbit indicator series `orbitSumLat ℂ ν₀ hν₀L`
   converges absolutely on all of `HilbertHalfSpace F`.
3. `isConvergentQSeries_of_normDivisionSystem_span`: supplies the explicit finite set of globally
   convergent orbit-sum generators of `FormalRingQ0Lat ... ℂ` over `MvPowerSeries (Fin K) ℂ`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section OrbitSumConvergent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma mem_dual_dualFractionalIdeal' (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x : F}
    (hx : x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)) :
    x ∈ FractionalIdeal.dual ℤ ℚ (dualFractionalIdeal J : FractionalIdeal (𝓞 F)⁰ F) :=
  (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero (dualFractionalIdeal J))).mpr fun y hy ↦ by
    simpa [Algebra.traceForm_apply, mul_comm] using
      (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero J)).mp hy x hx

/-- Absolute summability of `eF ν z` over `PosSupport M_hi` for any fractional ideal `M_hi` and
any `z : HilbertHalfSpace F`. -/
theorem summable_norm_eF_posSupport_any (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (z : HilbertHalfSpace F) :
    Summable fun ν : PosSupport M_hi ↦ ‖eF ν.1 z‖ := by
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z w).im
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
  let ιD : PosSupport M_hi →
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (dualFractionalIdeal M_hi : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun ν ↦ ⟨ν.1, mem_dual_dualFractionalIdeal' M_hi ν.2.1⟩
  have hι : Function.Injective ιD := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hg : Summable fun ν : PosSupport M_hi ↦
      if NumberField.IsTotallyPositive ν.1 then
        Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1)
      else 0 :=
    (summable_exp_neg_trace_dual (dualFractionalIdeal M_hi) (by positivity : 0 < 2 * Real.pi * δ)).comp_injective hι
  have hg0 : Summable fun ν : PosSupport M_hi ↦
      if ν = PosSupport.zero M_hi then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {PosSupport.zero M_hi}) fun ν hν ↦
      ite_eq_right (Finset.notMem_singleton.mp hν)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) (hg0.add hg)
  rcases ν.2.2 with h0 | hpos
  · have hν0 : ν = PosSupport.zero M_hi := Subtype.ext h0
    have heF0 : ‖eF (0 : F) z‖ = 1 := by simp [eF]
    have h1 : 0 ≤ (if NumberField.IsTotallyPositive (0 : F) then
        Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w (0 : F)) else 0) := by
      split_ifs <;> positivity
    rw [h0, heF0, ite_eq_left hν0]
    linarith
  · have hnn (w : InfinitePlace F) : 0 ≤ realEmb w ν.1 :=
      (NumberField.isTotallyPositive_iff.mp hpos w (IsTotallyReal.isReal w)).le
    have hsum : (2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1 ≤
        2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 * (z w).im := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [mul_assoc (2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun w ↦ (z w).im) (Finset.mem_univ w)) (hnn w)
    have hnorm : ‖eF ν.1 z‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 * (z w).im) := by
      rw [eF, Complex.norm_exp]
      congr 1
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show 2 * Real.pi * Complex.I * ((realEmb w ν.1 : ℂ) * (z w : ℂ)) =
          ((2 * Real.pi * realEmb w ν.1 : ℝ) : ℂ) * (Complex.I * (z w : ℂ)) by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_im, zero_mul, sub_zero, one_mul]
      ring
    have hle : ‖eF ν.1 z‖ ≤ Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1) := by
      rw [hnorm]; exact Real.exp_le_exp.mpr (by linarith)
    have h0 : 0 ≤ if ν = PosSupport.zero M_hi then (1 : ℝ) else 0 := by split_ifs <;> positivity
    rw [ite_eq_left hpos]
    linarith

/-- Every `U`-orbit indicator series `orbitSumLat ℂ ν₀ hν₀L` converges absolutely on all of
`HilbertHalfSpace F`. -/
theorem isConvergentQSeries_orbitSumLat
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (ν₀ : PosSupport M_hi) (hν₀L : ν₀.1 ∈ L) :
    IsConvergentQSeries
      (orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
        ν₀ hν₀L).1.1
      (fun z ↦ ∑' ν : PosSupport M_hi,
        (orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
          ν₀ hν₀L).1.1.coeff ν * eF ν.1 z) := by
  intro z
  have hsum : Summable fun ν : PosSupport M_hi ↦
      ‖(orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
        ν₀ hν₀L).1.1.coeff ν * eF ν.1 z‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      (summable_norm_eF_posSupport_any M_hi z)
    rw [coeff_orbitSumLat, norm_mul]
    split_ifs
    · rw [norm_one, one_mul]
    · rw [norm_zero, zero_mul]; exact norm_nonneg _
  exact ⟨hsum, hsum.of_norm.hasSum⟩

/-- **Complex Convergent Finite-Generation Bridge (`M2a`):**
Given a `NormDivisionSystem` over `ℂ`, `FormalRingQ0Lat ... ℂ` is spanned over
`MvPowerSeries (Fin K) ℂ` by a finite set of orbit sums every one of which is globally
convergent on all of `HilbertHalfSpace F`. -/
theorem exists_convergent_orbitSumLat_span_top
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {K : ℕ} (S : NormDivisionSystem L M_hi hL_hi U hU hUL ℂ K) :
    let : Algebra (MvPowerSeries (Fin K) ℂ) (FormalRingQ0Lat L M_hi hL_hi U hU hUL ℂ) :=
      (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
    ∃ (G : Finset (FormalRingQ0Lat L M_hi hL_hi U hU hUL ℂ)),
      (∀ g ∈ G, ∃ Ffn : HilbertHalfSpace F → ℂ, IsConvergentQSeries g.1.1 Ffn) ∧
      Submodule.span (MvPowerSeries (Fin K) ℂ) (G : Set (FormalRingQ0Lat L M_hi hL_hi U hU hUL ℂ)) = ⊤ := by
  intro _
  obtain ⟨S₀, hS₀, hspan⟩ := exists_orbitSumLat_span_top S
  refine ⟨_, ?_, hspan⟩
  intro g hg
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨_, isConvergentQSeries_orbitSumLat s.1 (hS₀ s.1 s.2)⟩

end OrbitSumConvergent

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
