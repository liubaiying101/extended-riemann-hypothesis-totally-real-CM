module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaDualLattice
import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugCuspSeries
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionUnipInv
import Mathlib.Tactic.TypeStar

/-!
# Fourier Support of `rmAugE0QSeries` and `rmLevelThetaNullQSeries` in `rmThetaDualLat`

1. `coeff_eq_zero_of_notMem_traceDualLat_of_addReal`: general Fourier-uniqueness support theorem
   forcing all nonzero coefficients of an `addReal L`-invariant convergent `q`-series to lie in
   `traceDualLat L`.
2. `rmAugE0QSeries_coeff_eq_zero_of_notMem_rmThetaDualLat` (over ANY `CommRing R`, including
   characteristic `2`) and `rmLevelThetaNullQSeries_coeff_eq_zero_of_notMem_rmThetaDualLat`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TrueAugE0Support

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- If a convergent complex formal `q`-series `f` sums to `Ffn` on `ℍ^F` and
`Ffn (addReal b τ) = Ffn τ` for all `b ∈ L`, then every nonzero Fourier coefficient of `f`
has exponent in `traceDualLat L`. -/
theorem coeff_eq_zero_of_notMem_traceDualLat_of_addReal {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {L : Submodule ℤ F} {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) (hinv : ∀ b ∈ L, ∀ τ, Ffn (addReal b τ) = Ffn τ)
    {ν : PosSupport M} (hν : ν.1 ∉ traceDualLat L) :
    f.coeff ν = 0 := by
  have hnb : ¬ ∀ b ∈ L, ∃ k : ℤ, Algebra.trace ℚ F (b * ν.1) = (k : ℚ) := hν
  push Not at hnb
  obtain ⟨b, hbL, hbn⟩ := hnb
  let c_b (μ : PosSupport M) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (μ.1 * b) : ℂ))
  have hc_norm (μ : PosSupport M) : ‖c_b μ‖ = 1 := by
    dsimp [c_b]
    rw [show 2 * Real.pi * Complex.I * (Algebra.trace ℚ F (μ.1 * b) : ℂ) =
      ((2 * Real.pi * (Algebra.trace ℚ F (μ.1 * b) : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let f_b : FormalQSeries F M ℂ := ⟨fun μ ↦ f.coeff μ * c_b μ⟩
  have hconv_b : IsConvergentQSeries f_b Ffn := fun τ ↦ by
    refine ⟨(hf τ).1.congr fun μ ↦ ?_, ?_⟩
    · dsimp [f_b]; rw [mul_right_comm, norm_mul (f.coeff μ * eF μ.1 τ) (c_b μ),
        hc_norm, mul_one, norm_mul]
    · have hadd : (fun μ : PosSupport M ↦ f_b.coeff μ * eF μ.1 τ) =
          fun μ ↦ f.coeff μ * eF μ.1 (addReal b τ) := funext fun μ ↦ by
        dsimp [f_b, c_b]; rw [eF_addReal]; ring
      rw [hadd, ← hinv b hbL τ]
      exact (hf (addReal b τ)).2
  have hzero := formalQSeries_eq_zero_of_isConvergentQSeries_zero
    (by simpa [sub_self] using hconv_b.sub hf)
  have hcoeff := congrArg (fun s : FormalQSeries F M ℂ ↦ s.coeff ν) hzero
  change f.coeff ν * c_b ν - f.coeff ν = 0 at hcoeff
  have hmul : f.coeff ν * (c_b ν - 1) = 0 := by linear_combination hcoeff
  refine (mul_eq_zero.mp hmul).resolve_right fun hc0 ↦ ?_
  have hc1 : c_b ν = 1 := sub_eq_zero.mp hc0
  rw [Complex.exp_eq_one_iff] at hc1
  obtain ⟨k, hk⟩ := hc1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have htr : (Algebra.trace ℚ F (ν.1 * b) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hk
  have htr_q : Algebra.trace ℚ F (b * ν.1) = (k : ℚ) := by
    rw [mul_comm]
    exact_mod_cast htr
  exact hbn k htr_q

/-- Every nonzero coefficient of `rmAugE0QSeries P he hn hr R` over ANY commutative ring `R`
(including characteristic `2`) has exponent in `rmThetaDualLat P e n r`. -/
theorem rmAugE0QSeries_coeff_eq_zero_of_notMem_rmThetaDualLat
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R]
    {ν : PosSupport (rmAugQLattice P he hn hr)} (hν : ν.1 ∉ rmThetaDualLat P e n r) :
    (rmAugE0QSeries P he hn hr R).coeff ν = 0 := by
  have hC : (rmAugE0QSeries P he hn hr ℂ).coeff ν = 0 :=
    coeff_eq_zero_of_notMem_traceDualLat_of_addReal
      (isConvergentQSeries_rmAugNullNum P he hn hr (Sum.inr ()))
      (fun b hb τ ↦ rmAugE0_addReal_eq P he hn hr τ hb) hν
  have hZ : (rmAugE0QSeries P he hn hr ℤ).coeff ν = 0 := by
    apply Int.cast_injective (α := ℂ)
    have hm := congrArg (fun s : FormalQSeries F _ ℂ ↦ s.coeff ν)
      (rmAugE0QSeries_map P he hn hr (Int.castRingHom ℂ))
    rw [Int.cast_zero, ← hC, ← hm]
    rfl
  have hmR := congrArg (fun s : FormalQSeries F _ R ↦ s.coeff ν)
    (rmAugE0QSeries_map P he hn hr (Int.castRingHom R))
  rw [← hmR]
  change ((rmAugE0QSeries P he hn hr ℤ).coeff ν : R) = 0
  rw [hZ, Int.cast_zero]

/-- Every nonzero coefficient of `rmLevelThetaNullQSeries P he hn hr s ζ` over ANY commutative
ring `R` has exponent in `rmThetaDualLat P e n r`. -/
theorem rmLevelThetaNullQSeries_coeff_eq_zero_of_notMem_rmThetaDualLat
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ : Rˣ)
    {ν : PosSupport (rmThetaQLattice P he.2.1
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))}
    (hν : ν.1 ∉ rmThetaDualLat P e n r) :
    (rmLevelThetaNullQSeries P he hn hr s ζ).coeff ν = 0 := by
  classical
  dsimp [rmLevelThetaNullQSeries]
  have hfin : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) s ν.1).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
    exact hν (hx ▸ rmLevelQuadExp_mem_rmThetaDualLat P he hn hr s x)
  rw [hfin, Finset.sum_empty]

end TrueAugE0Support

end Lib.HilbertModularForms.Geometry.Engine
