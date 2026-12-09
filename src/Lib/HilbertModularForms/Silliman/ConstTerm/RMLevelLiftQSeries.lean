module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Formal `q`-Series Definitions for Level-Torsion Theta Coordinates

Defines `rmLevelLiftQuadExp`, `rmLevelLiftQLattice`, `rmLevelLiftPhaseInt`, `rmLevelLiftQSeries`,
`zetaLevelComplex'`, and the `s`-independent analytic scaling factor `rmLevelScaleFactor` for
`rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r^i * (r * r * n)) τ ω)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section LevelLiftQSeriesDefs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Quadratic `q`-exponent `((n : F) / 2) * e * (x + r * (u₀(ω) + v₀(s)))²`. -/
def rmLevelLiftQuadExp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n)))
    (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) : F :=
  ((n : F) / 2) * e *
    ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ^ 2

omit [NumberField F] [IsTotallyReal F] in
private lemma finite_sq_shift_fiber' {c : F} (hc : c ≠ 0) (a ν : F) :
    {x : 𝓞 F | c * ((x : F) + a) ^ 2 = ν}.Finite := by
  by_cases hne : ({x : 𝓞 F | c * ((x : F) + a) ^ 2 = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : {x : 𝓞 F | c * ((x : F) + a) ^ 2 = ν} ⊆
        (Subtype.val ⁻¹' ({(x₀ : F), -(x₀ : F) - 2 * a} : Set F)) := fun x hx ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (hx.trans hx₀.symm)) with h | h
      · exact Or.inl (show (x : F) = (x₀ : F) by linear_combination h)
      · exact Or.inr (Set.mem_singleton_iff.mpr (show (x : F) = -(x₀ : F) - 2 * a by linear_combination h))
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

theorem finite_rmLevelLiftQuadExp_fiber (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {n r : ℕ} (hn : n ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) (ν : F) :
    {x : 𝓞 F | rmLevelLiftQuadExp P e n r i ω s x = ν}.Finite :=
  finite_sq_shift_fiber'
    (mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero)
      (ne_zero_of_isTotallyPositive he))
    ((r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ν

omit [IsTotallyReal F] in
theorem rmLevelU0_mem_dualIdeal0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (s : RMLevelIndex P e N) : rmLevelU0 P e N s ∈ rmDualIdeal0 P e N := by
  classical by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]

omit [IsTotallyReal F] in
theorem rmLevelU1_mem_dualIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (s : RMLevelIndex P e N) : rmLevelU1 P e N s ∈ rmDualIdeal1 e N := by
  classical by_cases h : s.2 = 0 <;> simp [rmLevelU1, h]
  exact (Quotient.out s.2 : rmDualIdeal1 e N).2

omit [IsTotallyReal F] in
theorem mul_rmLevelU0_mem_P (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : e ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (s : RMLevelIndex P e N) :
    (N : F) * e * rmLevelU0 P e N s ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := rmLevelU0_mem_dualIdeal0 P e N s
  rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
  obtain ⟨p, hp, hy⟩ := h
  rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN) he), one_mul]

omit [IsTotallyReal F] in
theorem mul_rmLevelU1_mem_dual (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : e ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (s : RMLevelIndex P e N) :
    ((N : F) * e) * rmLevelU1 P e N s ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := rmLevelU1_mem_dualIdeal1 P e N s
  rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
  obtain ⟨z, hz, hyz⟩ := h
  rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN) he), one_mul]

omit [IsTotallyReal F] in
theorem rat_num_of_trace_mem_dual_one {u v : F} (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F (u * v)).num : ℚ) = Algebra.trace ℚ F (u * v) := by
  have huv : u * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [one_mul] using FractionalIdeal.mul_mem_mul hu hv
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp huv 1
    (FractionalIdeal.one_mem_one _)
  have hk' : (k : ℚ) = Algebra.trace ℚ F (u * v) := by simpa [Algebra.traceForm_apply] using hk
  rw [← hk', Rat.num_intCast]

/-- Ambient `q`-lattice `rmThetaQLattice` at level `r ^ (2 * i) * (r * r * n)` containing every
`rmLevelLiftQuadExp P e n r i ω s x`. -/
def rmLevelLiftQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  rmThetaQLattice P he.2.1
    (mul_ne_zero (pow_ne_zero (2 * i) hr.pos.ne')
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))

theorem rmLevelLiftQuadExp_mem_posSupport (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) :
    rmLevelLiftQuadExp P e n r i ω s x ∈
        (rmLevelLiftQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) ∧
      (rmLevelLiftQuadExp P e n r i ω s x = 0 ∨
        NumberField.IsTotallyPositive (rmLevelLiftQuadExp P e n r i ω s x)) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN'0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  have hri0 : ((r ^ i : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero i hr.pos.ne')
  have hu0 := mul_rmLevelU0_mem_P P he0 hN'0 ω
  have hv0 := mul_rmLevelU0_mem_P P he0 hN0 s
  have hsumP : ((r ^ i * r * n : ℕ) : F) * e *
      ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ∈
      (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((r ^ i * r * n : ℕ) : F) * e *
        ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) =
      (((r ^ i * r * n : ℕ) : 𝓞 F) * x : 𝓞 F) • e +
        (((r ^ i * (r * r * n) : ℕ) : F) * e * rmLevelU0 P e (r ^ i * (r * r * n)) ω +
          ((r ^ i : ℕ) : 𝓞 F) • (((r * r * n : ℕ) : F) * e * rmLevelU0 P e (r * r * n) s)) by
      simp only [Algebra.smul_def, map_mul, map_natCast]; push_cast; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he.1)
      (Submodule.add_mem _ hu0 (Submodule.smul_mem _ _ hv0))
  have hsumJ : ((r ^ i * r * n : ℕ) : F) * e *
      ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r ^ (2 * i) * (r * r * n) : ℕ) : F) * e) ⊔
        (P : FractionalIdeal (𝓞 F)⁰ F) := (le_sup_right : (P : FractionalIdeal (𝓞 F)⁰ F) ≤ _) hsumP
  have hinv : ((2 * (r ^ (2 * i) * (r * r * n) : ℕ) : F) * e)⁻¹ ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r ^ (2 * i) * (r * r * n) : ℕ) : F) * e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem : rmLevelLiftQuadExp P e n r i ω s x ∈
      (rmLevelLiftQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((n : F) / 2) * e *
        ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ^ 2 ∈ _
    have hpow2 : ((r ^ (2 * i) : ℕ) : F) = ((r ^ i : ℕ) : F) ^ 2 := by
      rw [Nat.pow_mul', Nat.cast_pow, Nat.cast_pow]
    rw [show ((n : F) / 2) * e *
        ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s)) ^ 2 =
      ((2 * (r ^ (2 * i) * (r * r * n) : ℕ) : F) * e)⁻¹ *
        (((r ^ i * r * n : ℕ) : F) * e *
          ((x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s))) ^ 2 by
      push_cast [hpow2]; field_simp [hn0, hr0, hri0, he0]]
    exact FractionalIdeal.mul_mem_mul hinv (by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hsumJ hsumJ)
  refine ⟨hmem, ?_⟩
  have hc : NumberField.IsTotallyPositive (((n : F) / 2) * e) := by
    have hn2 : NumberField.IsTotallyPositive ((n : F) / 2) := by
      rw [show (n : F) / 2 = (((n : ℚ) / 2 : ℚ) : F) by push_cast; rfl]
      exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr hn.pos))
    exact hn2.mul he.2.1
  by_cases hz : (x : F) + (r : F) * (rmLevelU0 P e (r ^ i * (r * r * n)) ω + rmLevelU0 P e (r * r * n) s) = 0
  · exact Or.inl (by simp [rmLevelLiftQuadExp, hz])
  · exact Or.inr (hc.mul (NumberField.isTotallyPositive_sq hz))

/-- Integer exponent of `ζ_{M'}` (`M' = |RMLevelIndex P e (r^i * (r*r*n))|`) for the `x`-th term. -/
def rmLevelLiftPhaseInt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n)))
    (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) : ℤ :=
  let N := r * r * n
  let N' := r ^ i * N
  let M_T := Nat.card (RMLevelIndex P e N)
  let M' := Nat.card (RMLevelIndex P e N')
  let u₁ := rmLevelU1 P e N' ω
  let v₀ := rmLevelU0 P e N s
  let v₁ := rmLevelU1 P e N s
  (-((M' / M_T * (M_T / 2) : ℕ) : ℤ)) *
      (Algebra.trace ℚ F (((M_T : F) * v₀) * (((N : F) * e) * v₁))).num +
    ((M' / (M_T * r ^ i) : ℕ) : ℤ) *
      (Algebra.trace ℚ F (((M_T : F) * v₀) * (((N' : F) * e) * u₁))).num +
    ((M' / r ^ (i + 1) : ℕ) : ℤ) *
      (Algebra.trace ℚ F ((x : F) * (((N' : F) * e) * u₁))).num +
    ((M' / r : ℕ) : ℤ) *
      (Algebra.trace ℚ F ((x : F) * (((N : F) * e) * v₁))).num

/-- Formal `q`-series of `rmLevelScaleFactor ... ω τ * rmLevelThetaCoord ... s (rmLevelLift ... ω)`. -/
def rmLevelLiftQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmLevelLiftQLattice P he hn hr i) R where
  coeff ν := ∑ x ∈ (finite_rmLevelLiftQuadExp_fiber P he.2.1 hn.pos.ne' i ω s ν.1).toFinset,
    ((ζ ^ rmLevelLiftPhaseInt P e n r i ω s x : Rˣ) : R)

/-- Primitive complex `M'`-th root of unity `exp(2πi / |RMLevelIndex P e (r^i * (r*r*n))|)`. -/
def zetaLevelComplex' (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ) : ℂˣ :=
  Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I / (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ)))
    (Complex.exp_ne_zero _)

theorem rmLevelLiftQSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmLevelLiftQSeries P he hn hr i ω s ζ) =
      rmLevelLiftQSeries P he hn hr i ω s (Units.map φ.toMonoidHom ζ) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

/-- `s`-independent nonzero analytic scaling factor turning `rmLevelThetaCoord ... s (rmLevelLift ... ω)`
into a holomorphic `q`-series on `ℍ^F`. -/
def rmLevelScaleFactor (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) : ℂ :=
  (rmGaussFactor e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹ *
    Complex.exp (Real.pi * Complex.I * ((r * r * n : ℕ) : ℂ) *
      ∑ w : InfinitePlace F, (realEmb w e : ℂ) *
        (realEmb w (rmLevelU0 P e (r ^ i * (r * r * n)) ω) : ℂ) ^ 2 * (τ w : ℂ))

theorem rmLevelScaleFactor_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
    rmLevelScaleFactor P e n r i ω τ ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

theorem rmLevelScaleFactor_mul_analyticAt_tau (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        rmLevelScaleFactor P e n r i ω hτ *
          rmLevelThetaCoord P e n r hτ s (rmLevelLift P e (r ^ i * (r * r * n)) hτ ω)) τ₀ := by
  have h1 := rmLevelThetaCoord_levelLift_scaled_analyticAt_tau P he hn (r ^ i * (r * r * n)) ω s hτ₀
  have h2 : AnalyticAt ℂ (fun τ : InfinitePlace F → ℂ ↦
      Complex.exp (Real.pi * Complex.I * ((r * r * n : ℕ) : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) *
          (realEmb w (rmLevelU0 P e (r ^ i * (r * r * n)) ω) : ℂ) ^ 2 * τ w)) τ₀ :=
    AnalyticAt.cexp (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun w _ ↦
      analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) w).analyticAt τ₀)))
  refine (h2.mul h1).congr ?_
  filter_upwards [isOpen_halfSpaceSet.mem_nhds hτ₀] with τ hτ
  have hτ_eq (w : InfinitePlace F) : ((UpperHalfPlane.ofComplex (τ w) : UpperHalfPlane) : ℂ) = τ w :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hτ w))
  simp only [Pi.mul_apply, rmLevelScaleFactor, hτ_eq]; ring

end LevelLiftQSeriesDefs

end Lib.HilbertModularForms.Silliman.ConstTerm
