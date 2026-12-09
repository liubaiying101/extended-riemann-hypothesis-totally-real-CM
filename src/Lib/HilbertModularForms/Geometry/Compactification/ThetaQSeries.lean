module

public import Lib.HilbertModularForms.Analytic.FourierTorus
public import Lib.HilbertModularForms.Geometry.Compactification.AdmissibleFan
public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Odd-Level-`mr` Theta-Null Formal `q`-Series and `p = 2` Smoke Test (`R4`)

Constructs explicit formal `q`-series of odd-level-`mr` theta-nulls
`θ_u(0, q) ∈ R[[q^ν : ν ∈ (M_θ)_+ ∪ {0}]]` for `r ∈ {3, 5}`, odd `m`, and totally positive odd
polarization factor `e`, proves `θ_0(0, q) = 1 + O(q)` is a unit in `R[[q^ν]]` over every
commutative ring `R` — including `ℤ_{(2)}[ζ_m]` and `𝔽_2[ζ_m]` at `p = 2` — verifies unit
invariance, and matches the complex Fourier series of `θ_u(0, τ)` on `ℍ^g`.
-/

@[expose] public section

noncomputable section

open Complex NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Data for odd-level-`mr` RM theta-nulls (`r ∈ {3, 5}`, odd `m`, totally positive `e`). -/
structure ThetaSetup (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] where
  /-- Odd auxiliary principal level `m`. -/
  m : ℕ
  hm_pos : 0 < m
  hm_odd : Odd m
  /-- Odd theta level `r ∈ {3, 5}`. -/
  r : ℕ
  hr_odd : r = 3 ∨ r = 5
  /-- Cusp lattice `𝔟`. -/
  𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  /-- Totally positive polarization factor `e ∈ 𝒫⁺`. -/
  e : F
  he_pos : NumberField.IsTotallyPositive e

namespace ThetaSetup

lemma e_ne_zero (S : ThetaSetup F) : S.e ≠ 0 := fun h ↦ by
  have := NumberField.isTotallyPositive_iff.mp S.he_pos (Classical.arbitrary _) (IsTotallyReal.isReal _)
  simp [h] at this

lemma r_pos (S : ThetaSetup F) : 0 < S.r := by
  rcases S.hr_odd with h | h <;> omega

/-- The ambient fractional ideal `M_θ = (2 m² r)⁻¹ · e · 𝔟²` containing all theta `q`-exponents. -/
def qLattice (S : ThetaSetup F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (((2 * S.m ^ 2 * S.r : ℕ) : F)⁻¹ * S.e) *
      ((S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) ^ 2))
    (mul_ne_zero
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
        (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (by
          have := S.hm_pos; have := S.r_pos; positivity))) S.e_ne_zero))
      (pow_ne_zero 2 (Units.ne_zero S.𝔟)))

end ThetaSetup

/-- Level-`mr` theta characteristic `u = (a, b)` with `mr · a ∈ 𝔟` and `Tr(mr · e · 𝔟 · b) ⊆ ℤ`. -/
structure ThetaChar (S : ThetaSetup F) where
  /-- Rational shift `a ∈ (mr)⁻¹ 𝔟`. -/
  a : F
  ha : ((S.m * S.r : ℕ) : F) * a ∈ (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)
  /-- Phase parameter `b` paired via trace into `(1/m) ℤ`. -/
  b : F
  hb : ∀ x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F),
    ∃ n : ℤ, Algebra.trace ℚ F (((S.m * S.r : ℕ) : F) * S.e * x.1 * b) = n

/-- The trivial theta characteristic `u = (0, 0)`. -/
def ThetaChar.zero (S : ThetaSetup F) : ThetaChar S where
  a := 0
  ha := by rw [mul_zero]; exact FractionalIdeal.zero_mem _
  b := 0
  hb _ := ⟨0, by simp⟩

namespace ThetaSetup

/-- The quadratic `q`-exponent `ν(x) = (r / 2) · e · (x + a)²`. -/
def quadExp (S : ThetaSetup F) (u : ThetaChar S) (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : F :=
  ((S.r : F) / 2) * S.e * (x.1 + u.a) ^ 2

/-- Every fiber `{x ∈ 𝔟 | quadExp u x = ν}` has cardinality at most `2`, hence is finite. -/
theorem finite_quadExp_fiber (S : ThetaSetup F) (u : ThetaChar S) (ν : F) :
    {x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) | S.quadExp u x = ν}.Finite := by
  by_cases hne : ({x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) | S.quadExp u x = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hcoeff : ((S.r : F) / 2) * S.e ≠ 0 :=
      mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr S.r_pos.ne') two_ne_zero) S.e_ne_zero
    have hsub : {x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) | S.quadExp u x = ν} ⊆
        (Subtype.val ⁻¹' ({x₀.1, -x₀.1 - 2 * u.a} : Set F)) := by
      intro x hx
      have hsq : (x.1 + u.a) ^ 2 = (x₀.1 + u.a) ^ 2 :=
        mul_left_cancel₀ hcoeff (hx.trans hx₀.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (Set.mem_singleton_iff.mpr (by linear_combination h))
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- The exact integer trace phase `Tr_{F/ℚ}(mr · e · x · b) ∈ ℤ`. -/
def phaseInt (S : ThetaSetup F) (u : ThetaChar S) (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : ℤ :=
  Classical.choose (u.hb x)

/-- Formal `q`-series of the odd-level-`mr` theta-null `θ_u(0, q) ∈ R[[q^ν]]` for any ring `R`
equipped with a unit `ζ : Rˣ` (such as `ζ_m ∈ ℤ[ζ_m]ˣ`, `ℤ_{(p)}[ζ_m]ˣ`, or `𝔽_2[ζ_m]ˣ`). -/
def thetaNullQSeries (S : ThetaSetup F) (u : ThetaChar S) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F S.qLattice R where
  coeff ν := ∑ x ∈ (S.finite_quadExp_fiber u ν.1).toFinset, ((ζ ^ S.phaseInt u x : Rˣ) : R)

/-- The complex-analytic odd-level-`mr` theta-null `θ_u(0, τ)` on `ℍ^g`. -/
def thetaNullComplex (S : ThetaSetup F) (u : ThetaChar S) (z : HilbertHalfSpace F) : ℂ :=
  ∑' x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F),
    Complex.exp (2 * Real.pi * Complex.I * ((S.phaseInt u x : ℤ) : ℂ) / (S.m : ℂ)) *
      eF (S.quadExp u x) z

/-- The primitive complex `m`-th root of unity `exp(2πi / m)` as a unit of `ℂ`. -/
def zetaComplex (S : ThetaSetup F) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (S.m : ℂ))) (Complex.exp_ne_zero _)

end ThetaSetup

/-! ### Main theorems (including `R4` smoke test at `p = 2`) -/

private lemma quadExp_coeff_ne_zero (S : ThetaSetup F) : ((S.r : F) / 2) * S.e ≠ 0 :=
  mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr S.r_pos.ne') two_ne_zero) S.e_ne_zero

omit [IsTotallyReal F] in
private lemma mem_dual_dualFractionalIdeal (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x : F}
    (hx : x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)) :
    x ∈ FractionalIdeal.dual ℤ ℚ (dualFractionalIdeal J : FractionalIdeal (𝓞 F)⁰ F) :=
  (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero (dualFractionalIdeal J))).mpr fun y hy ↦ by
    simpa [Algebra.traceForm_apply, mul_comm] using
      (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero J)).mp hy x hx

private lemma card_quadExp_fiber_le_two (S : ThetaSetup F) (u : ThetaChar S) (ν : F) : (S.finite_quadExp_fiber u ν).toFinset.card ≤ 2 := by
  classical
  set s := (S.finite_quadExp_fiber u ν).toFinset
  rcases s.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · simp [h]
  · have hsub : s.image Subtype.val ⊆ {x₀.1, -x₀.1 - 2 * u.a} := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; rw [Set.Finite.mem_toFinset] at hx hx₀; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (quadExp_coeff_ne_zero S) (hx.trans hx₀.symm)) with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    exact ((Finset.card_image_of_injective s Subtype.val_injective).symm.trans_le (Finset.card_le_card hsub)).trans Finset.card_le_two

open Classical in
private lemma summable_norm_eF_posSupport (S : ThetaSetup F) (z : HilbertHalfSpace F) : Summable fun ν : PosSupport S.qLattice ↦ ‖eF ν.1 z‖ := by
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z w).im
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
  let ιD : PosSupport S.qLattice → {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (dualFractionalIdeal S.qLattice : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun ν ↦ ⟨ν.1, mem_dual_dualFractionalIdeal S.qLattice ν.2.1⟩
  have hι : Function.Injective ιD := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hg : Summable fun ν : PosSupport S.qLattice ↦ if NumberField.IsTotallyPositive ν.1 then
      Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w ν.1) else 0 :=
    (summable_exp_neg_trace_dual (dualFractionalIdeal S.qLattice) (by positivity : 0 < 2 * Real.pi * δ)).comp_injective hι
  have hg0 : Summable fun ν : PosSupport S.qLattice ↦ if ν = PosSupport.zero S.qLattice then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {PosSupport.zero S.qLattice}) fun ν hν ↦ by simp_all
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) (hg0.add hg)
  rcases ν.2.2 with h0 | hpos
  · have hν0 : ν = PosSupport.zero S.qLattice := Subtype.ext h0; have heF0 : ‖eF (0 : F) z‖ = 1 := by simp [eF]
    have h1 : 0 ≤ (if NumberField.IsTotallyPositive (0 : F) then Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w (0 : F)) else 0) := by split_ifs <;> positivity
    rw [h0, heF0]; simp only [hν0, ↓reduceIte]; linarith
  · have hnn (w : InfinitePlace F) : 0 ≤ realEmb w ν.1 := (NumberField.isTotallyPositive_iff.mp hpos w (IsTotallyReal.isReal w)).le
    have hsum : (2 * Real.pi * δ) * ∑ w, realEmb w ν.1 ≤ 2 * Real.pi * ∑ w, realEmb w ν.1 * (z w).im := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [mul_assoc (2 * Real.pi)]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun w ↦ (z w).im) (Finset.mem_univ w)) (hnn w)
    have hnorm : ‖eF ν.1 z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w ν.1 * (z w).im) := by simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Finset.mul_sum]
    have hle : ‖eF ν.1 z‖ ≤ Real.exp (-(2 * Real.pi * δ) * ∑ w, realEmb w ν.1) := by rw [hnorm]; exact Real.exp_le_exp.mpr (by linarith)
    have h0 : 0 ≤ if ν = PosSupport.zero S.qLattice then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    simp only [hpos, ↓reduceIte]; linarith

open MeasureTheory in
private lemma integral_prod_fourier {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
    simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (n : ℕ) (g : Fin n → ℤ), ∫ x : Fin n → UnitAddCircle, (∏ i, fourier (g i) (x i)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
      ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun n g ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ), integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (ν := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) : (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) = ∏ i, fourier (k (e i)) (x i) :=
    (Fintype.prod_equiv e (fun i ↦ fourier (k (e i)) (x i)) (fun j ↦ fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]; split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Every quadratic theta exponent `quadExp u x` lies in `PosSupport S.qLattice`. -/
theorem quadExp_mem_posSupport (S : ThetaSetup F) (u : ThetaChar S) (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
    S.quadExp u x ∈ (S.qLattice : FractionalIdeal (𝓞 F)⁰ F) ∧ (S.quadExp u x = 0 ∨ NumberField.IsTotallyPositive (S.quadExp u x)) := by
  have hm : (S.m : F) ≠ 0 := Nat.cast_ne_zero.mpr S.hm_pos.ne'; have hr : (S.r : F) ≠ 0 := Nat.cast_ne_zero.mpr S.r_pos.ne'
  have hy : ((S.m * S.r : ℕ) : F) * (x.1 + u.a) ∈ (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_add]; exact Submodule.add_mem _ (by simpa [Algebra.smul_def] using Submodule.smul_mem _ ((S.m * S.r : ℕ) : 𝓞 F) x.2) u.ha
  refine ⟨?_, ?_⟩
  · rw [show S.quadExp u x = (((2 * S.m ^ 2 * S.r : ℕ) : F)⁻¹ * S.e) * (((S.m * S.r : ℕ) : F) * (x.1 + u.a)) ^ 2 by
      simp only [ThetaSetup.quadExp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hm, hr]]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) (by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hy hy)
  · by_cases hxa : x.1 + u.a = 0
    · exact Or.inl (by simp [ThetaSetup.quadExp, hxa])
    · have hr2 : NumberField.IsTotallyPositive ((S.r : F) / 2) := by
        rw [show (S.r : F) / 2 = (((S.r : ℚ) / 2 : ℚ) : F) by push_cast; rfl]; exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr S.r_pos))
      exact Or.inr ((hr2.mul S.he_pos).mul (NumberField.isTotallyPositive_sq hxa))

/-- The principal theta-null `θ_0(0, q)` has constant term `1`. -/
theorem thetaNullQSeries_constCoeff_zero (S : ThetaSetup F) {R : Type*} [CommRing R] (ζ : Rˣ) :
    (S.thetaNullQSeries (ThetaChar.zero S) ζ).coeff (PosSupport.zero S.qLattice) = 1 := by
  let z₀ : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) := ⟨0, FractionalIdeal.zero_mem _⟩
  have hfin : (S.finite_quadExp_fiber (ThetaChar.zero S) (PosSupport.zero S.qLattice).1).toFinset = {z₀} := by
    ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, Subtype.ext_iff, ThetaSetup.quadExp, ThetaChar.zero, PosSupport.zero, add_zero]
    rw [mul_eq_zero, or_iff_right (quadExp_coeff_ne_zero S), sq_eq_zero_iff]
  have hph : S.phaseInt (ThetaChar.zero S) z₀ = 0 := Int.cast_injective (α := ℚ) <| by
    have hs : Algebra.trace ℚ F (((S.m * S.r : ℕ) : F) * S.e * 0 * 0) = ((S.phaseInt (ThetaChar.zero S) z₀ : ℤ) : ℚ) := Classical.choose_spec ((ThetaChar.zero S).hb z₀)
    simpa using hs.symm
  change ∑ x ∈ _, _ = 1; rw [hfin, Finset.sum_singleton, hph, zpow_zero, Units.val_one]

/-- For a characteristic with `-a ∉ 𝔟`, `θ_u(0, q)` has constant term `0`. -/
theorem thetaNullQSeries_constCoeff_of_notMem (S : ThetaSetup F) (u : ThetaChar S)
    (ha : -u.a ∉ (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) {R : Type*} [CommRing R] (ζ : Rˣ) :
    (S.thetaNullQSeries u ζ).coeff (PosSupport.zero S.qLattice) = 0 := by
  have hfin : (S.finite_quadExp_fiber u (PosSupport.zero S.qLattice).1).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ThetaSetup.quadExp, PosSupport.zero] at hx
    rw [mul_eq_zero, or_iff_right (quadExp_coeff_ne_zero S), sq_eq_zero_iff] at hx; exact ha (by rw [← eq_neg_of_add_eq_zero_left hx]; exact x.2)
  change ∑ x ∈ _, _ = 0; rw [hfin, Finset.sum_empty]

/-- **Early smoke test (`R4`):** `θ_0(0, q) = 1 + O(q)` is a unit in `R[[q^ν]]` over EVERY
commutative ring `R` (including `ℤ[ζ_m]`, `ℤ_{(p)}[ζ_m]` for all primes `p`, and **`p = 2`**!). -/
theorem isUnit_thetaNullQSeries_zero (S : ThetaSetup F) {R : Type*} [CommRing R] (ζ : Rˣ) :
    IsUnit (S.thetaNullQSeries (ThetaChar.zero S) ζ) :=
  (isUnit_iff_constCoeff_formalQSeries _).mpr (by rw [thetaNullQSeries_constCoeff_zero]; exact isUnit_one)

/-- Explicit `p = 2` smoke test specialization: `θ_0(0, q)` is a unit in characteristic `2`. -/
theorem isUnit_thetaNullQSeries_zero_charTwo (S : ThetaSetup F) {R : Type*} [CommRing R]
    [CharP R 2] (ζ : Rˣ) :
    IsUnit (S.thetaNullQSeries (ThetaChar.zero S) ζ) :=
  isUnit_thetaNullQSeries_zero S ζ

/-- Unit invariance: `θ_u(0, q)` is invariant under squares of units `v ≡ 1 (mod m² r)`. -/
theorem thetaNullQSeries_smul_sq_unit (S : ThetaSetup F) (u : ThetaChar S) {R : Type*}
    [CommRing R] {ζ : Rˣ} (hζ : ζ ^ S.m = 1) {v : (𝓞 F)ˣ}
    (hv : (v : 𝓞 F) - 1 ∈ Ideal.span {((S.m ^ 2 * S.r : ℕ) : 𝓞 F)}) :
    FormalQSeries.smulUnit (v ^ 2) (NumberField.sq_mem_totallyPositiveIntegerUnits v)
      (S.thetaNullQSeries u ζ) = S.thetaNullQSeries u ζ := by
  let shift (w : (𝓞 F)ˣ) (hw : (w : 𝓞 F) - 1 ∈ Ideal.span {((S.m ^ 2 * S.r : ℕ) : 𝓞 F)}) (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) :=
    ⟨((w : 𝓞 F) : F) * x.1 + (((w : 𝓞 F) : F) - 1) * u.a, by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hw; have hcast := congrArg (algebraMap (𝓞 F) F) hc; simp only [map_sub, map_one, map_mul, map_natCast] at hcast
      refine Submodule.add_mem _ (by simpa [Algebra.smul_def] using Submodule.smul_mem _ (w : 𝓞 F) x.2) ?_
      rw [show (((w : 𝓞 F) : F) - 1) * u.a = (((S.m : 𝓞 F) * c : 𝓞 F) : F) * (((S.m * S.r : ℕ) : F) * u.a) by rw [hcast]; push_cast; ring]
      simpa [Algebra.smul_def] using Submodule.smul_mem _ ((S.m : 𝓞 F) * c) u.ha⟩
  have hvinv : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ Ideal.span {((S.m ^ 2 * S.r : ℕ) : 𝓞 F)} := by
    have hvv : ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (v : 𝓞 F) = 1 := by exact_mod_cast v.inv_mul
    rw [show ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -(((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((v : 𝓞 F) - 1)) by linear_combination hvv]; exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hv)
  have hquad (w : (𝓞 F)ˣ) (hw) (x) : S.quadExp u (shift w hw x) = ((w : 𝓞 F) : F) ^ 2 * S.quadExp u x := by
    simp only [ThetaSetup.quadExp, shift]; rw [show ((w : 𝓞 F) : F) * x.1 + (((w : 𝓞 F) : F) - 1) * u.a + u.a = ((w : 𝓞 F) : F) * (x.1 + u.a) by ring, mul_pow]; ring
  have hvv_F : ((v : 𝓞 F) : F) * ((v⁻¹ : (𝓞 F)ˣ) : F) = 1 := by exact_mod_cast congrArg (algebraMap (𝓞 F) F) v.mul_inv
  have hinv_s (w₁ w₂ : (𝓞 F)ˣ) (h₁) (h₂) (h12 : ((w₁ : 𝓞 F) : F) * ((w₂ : 𝓞 F) : F) = 1) (x) : shift w₁ h₁ (shift w₂ h₂ x) = x := Subtype.ext <| by
    change ((w₁ : 𝓞 F) : F) * (((w₂ : 𝓞 F) : F) * x.1 + (((w₂ : 𝓞 F) : F) - 1) * u.a) + (((w₁ : 𝓞 F) : F) - 1) * u.a = x.1; linear_combination (x.1 + u.a) * h12
  have hlr := hinv_s v⁻¹ v hvinv hv (by rw [mul_comm, hvv_F]); have hrl := hinv_s v v⁻¹ hv hvinv hvv_F
  ext ν; change ∑ x ∈ (S.finite_quadExp_fiber u _).toFinset, _ = ∑ y ∈ (S.finite_quadExp_fiber u ν.1).toFinset, _
  refine Finset.sum_bij (fun x _ ↦ shift v hv x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ by rw [← hlr x₁, ← hlr x₂, h]) (fun y hy ↦ ⟨shift v⁻¹ hvinv y, ?_, hrl y⟩) (fun x _ ↦ ?_)
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, PosSupport.smulUnit] at hx ⊢
    rw [hquad v hv x, hx, show ((((v ^ 2)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = ((v⁻¹ : (𝓞 F)ˣ) : F) ^ 2 by push_cast [inv_pow]; rfl, ← mul_assoc, ← mul_pow, hvv_F, one_pow, one_mul]
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, PosSupport.smulUnit] at hy ⊢; rw [hquad v⁻¹ hvinv y, hy]; push_cast [inv_pow]; rfl
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hv
    have hz_mem : (c : F) * (((S.m * S.r : ℕ) : F) * (x.1 + u.a)) ∈ (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_add]; exact Submodule.smul_mem _ c (Submodule.add_mem _ (by simpa [Algebra.smul_def] using Submodule.smul_mem _ ((S.m * S.r : ℕ) : 𝓞 F) x.2) u.ha)
    obtain ⟨k, hk⟩ := u.hb ⟨_, hz_mem⟩
    have hdiff : S.phaseInt u (shift v hv x) = S.phaseInt u x + (S.m : ℤ) * k := Int.cast_injective (α := ℚ) <| by
      have hy_tr : Algebra.trace ℚ F (((S.m * S.r : ℕ) : F) * S.e * (shift v hv x).1 * u.b) = ((S.phaseInt u (shift v hv x) : ℤ) : ℚ) := Classical.choose_spec (u.hb _)
      have hx_tr : Algebra.trace ℚ F (((S.m * S.r : ℕ) : F) * S.e * x.1 * u.b) = ((S.phaseInt u x : ℤ) : ℚ) := Classical.choose_spec (u.hb _)
      have hcast := congrArg (algebraMap (𝓞 F) F) hc; simp only [map_sub, map_one, map_mul, map_natCast] at hcast
      have halg : ((S.m * S.r : ℕ) : F) * S.e * ((shift v hv x).1 - x.1) * u.b = (S.m : ℚ) • (((S.m * S.r : ℕ) : F) * S.e * ((c : F) * (((S.m * S.r : ℕ) : F) * (x.1 + u.a))) * u.b) := by
        simp only [Algebra.smul_def, map_natCast, shift]; rw [show ((v : 𝓞 F) : F) * x.1 + (((v : 𝓞 F) : F) - 1) * u.a - x.1 = (((v : 𝓞 F) : F) - 1) * (x.1 + u.a) by ring, hcast]; push_cast; ring
      have htr : ((S.phaseInt u (shift v hv x) : ℤ) : ℚ) - ((S.phaseInt u x : ℤ) : ℚ) = (S.m : ℚ) * (k : ℚ) := by
        rw [← hy_tr, ← hx_tr, ← map_sub, show ((S.m * S.r : ℕ) : F) * S.e * (shift v hv x).1 * u.b - ((S.m * S.r : ℕ) : F) * S.e * x.1 * u.b =
          ((S.m * S.r : ℕ) : F) * S.e * ((shift v hv x).1 - x.1) * u.b by ring, halg, map_smul, hk, smul_eq_mul]
      push_cast; linarith
    rw [hdiff, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

/-- Absolute summability of the complex theta-null series `θ_u(0, τ)` on `ℍ^g`. -/
theorem summable_thetaNullComplex (S : ThetaSetup F) (u : ThetaChar S) (z : HilbertHalfSpace F) :
    Summable fun x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F) ↦ Complex.exp (2 * Real.pi * Complex.I * ((S.phaseInt u x : ℤ) : ℂ) / (S.m : ℂ)) * eF (S.quadExp u x) z := by
  classical
  have hnorm_phase (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : ‖Complex.exp (2 * Real.pi * Complex.I * ((S.phaseInt u x : ℤ) : ℂ) / (S.m : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * ((S.phaseInt u x : ℤ) : ℂ) / (S.m : ℂ) = ((2 * Real.pi * (S.phaseInt u x : ℝ) / (S.m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsum_pos := summable_norm_eF_posSupport S z; let π (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : PosSupport S.qLattice := ⟨S.quadExp u x, quadExp_mem_posSupport S u x⟩
  refine Summable.of_norm <| summable_of_sum_le (c := 2 * ∑' ν : PosSupport S.qLattice, ‖eF ν.1 z‖) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  simp_rw [norm_mul, hnorm_phase, one_mul]; rw [← Finset.sum_fiberwise_of_maps_to (t := s.image π) (g := π) (fun x hx ↦ Finset.mem_image_of_mem π hx)]
  calc ∑ ν ∈ s.image π, ∑ x ∈ s with π x = ν, ‖eF (S.quadExp u x) z‖
      ≤ ∑ ν ∈ s.image π, 2 * ‖eF ν.1 z‖ := Finset.sum_le_sum fun ν _ ↦ by
        have hsub : s.filter (fun x ↦ π x = ν) ⊆ (S.finite_quadExp_fiber u ν.1).toFinset := fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val (Finset.mem_filter.mp hx).2)
        have hcon : ∑ x ∈ s with π x = ν, ‖eF (S.quadExp u x) z‖ = ((s.filter (fun x ↦ π x = ν)).card : ℝ) * ‖eF ν.1 z‖ := by
          rw [Finset.sum_congr rfl fun x hx ↦ congrArg (fun a : F ↦ ‖eF a z‖) (congrArg Subtype.val (Finset.mem_filter.mp hx).2), Finset.sum_const, nsmul_eq_mul]
        rw [hcon]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans (card_quadExp_fiber_le_two S u ν.1)) (norm_nonneg _)
    _ = 2 * ∑ ν ∈ s.image π, ‖eF ν.1 z‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑' ν : PosSupport S.qLattice, ‖eF ν.1 z‖ := mul_le_mul_of_nonneg_left (hsum_pos.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) zero_le_two

/-- Grouping by `ν = quadExp u λ` matches the complex theta-null with the formal `q`-series. -/
theorem hasSum_thetaNullComplex_eq_qSeries (S : ThetaSetup F) (u : ThetaChar S) (z : HilbertHalfSpace F) :
    HasSum (fun ν : PosSupport S.qLattice ↦ (S.thetaNullQSeries u S.zetaComplex).coeff ν * eF ν.1 z) (S.thetaNullComplex u z) := by
  classical
  let term (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((S.phaseInt u x : ℤ) : ℂ) / (S.m : ℂ)) * eF (S.quadExp u x) z
  let π (x : (S.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) : PosSupport S.qLattice := ⟨S.quadExp u x, quadExp_mem_posSupport S u x⟩
  refine ((Equiv.sigmaFiberEquiv π).hasSum_iff.mpr (summable_thetaNullComplex S u z).hasSum).sigma fun ν ↦ ?_
  have : Finite {x // π x = ν} := ((S.finite_quadExp_fiber u ν.1).subset (t := {x | π x = ν}) fun x hx ↦ congrArg Subtype.val hx).to_subtype
  let : Fintype {x // π x = ν} := Fintype.ofFinite _
  have hfib : ∑ y : {x // π x = ν}, term y.1 = (S.thetaNullQSeries u S.zetaComplex).coeff ν * eF ν.1 z := by
    let e : {x // π x = ν} ≃ (S.finite_quadExp_fiber u ν.1).toFinset :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩, fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun y ↦ term y.1) (fun x ↦ term x.1) fun _ ↦ rfl, Finset.sum_coe_sort]; simp only [ThetaSetup.thetaNullQSeries, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hζ : ((S.zetaComplex ^ S.phaseInt u x : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((S.phaseInt u x : ℤ) : ℂ) / (S.m : ℂ)) := by
      simp only [Units.val_zpow_eq_zpow_val, ThetaSetup.zetaComplex, Units.val_mk0, ← Complex.exp_intCast_mul]; congr 1; ring
    dsimp only [term]; rw [hζ, (Set.Finite.mem_toFinset _).mp hx]
  rw [← hfib]; exact hasSum_fintype _

open MeasureTheory Module in
/-- The complex Fourier coefficients of `θ_u(0, τ)` match the formal `q`-series coefficients. -/
theorem fourierCoeff_thetaNullComplex (S : ThetaSetup F) (u : ThetaChar S)
    (ν : PosSupport S.qLattice) :
    fourierCoeff (dualFractionalIdeal S.qLattice) (S.thetaNullComplex u) ν.1 =
      (S.thetaNullQSeries u S.zetaComplex).coeff ν := by
  classical
  set I := dualFractionalIdeal S.qLattice; let y : InfinitePlace F → ℝ := fun _ ↦ 1; have hy : ∀ w, 0 < y w := fun _ ↦ zero_lt_one
  rw [fourierCoeff_of_mem_dual _ (mem_dual_dualFractionalIdeal S.qLattice ν.2.1)]
  let c : PosSupport S.qLattice → ℂ := fun μ ↦ (S.thetaNullQSeries u S.zetaComplex).coeff μ
  let f (μ : PosSupport S.qLattice) (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) : ℂ := (c μ * eF μ.1 (realLinComb I t)) * (eF ν.1 (realLinComb I t))⁻¹
  have hsum_t : (fun t ↦ S.thetaNullComplex u (realLinComb I t) * (eF ν.1 (realLinComb I t))⁻¹) = fun t ↦ ∑' μ : PosSupport S.qLattice, f μ t :=
    funext fun t ↦ ((hasSum_thetaNullComplex_eq_qSeries S u (realLinComb I t)).mul_right _).tsum_eq.symm
  have hint (μ) : Integrable (f μ) (volume.restrict (unitCube I)) :=
    ((continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF μ.1))).mul ((continuous_comp_realLinComb (isHolomorphic_eF ν.1)).inv₀ fun _ ↦ Complex.exp_ne_zero _)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hnorm_sum : Summable fun μ : PosSupport S.qLattice ↦ ∫ t in unitCube I, ‖f μ t‖ := by
    have hnorm_eq (μ t) : ‖f μ t‖ = ‖c μ‖ * ‖eF μ.1 (realLinComb I 0)‖ * ‖eF ν.1 (realLinComb I 0)‖⁻¹ := by simp only [f, norm_mul, norm_inv, ← realLinCombAt_one, norm_eF_realLinCombAt]
    simp_rw [hnorm_eq, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, volume_unitCube, ENNReal.toReal_one, one_mul]
    have hc_le (μ) : ‖c μ‖ ≤ 2 := by
      have hterm1 : ‖((S.zetaComplex : ℂˣ) : ℂ)‖ = 1 := by dsimp [ThetaSetup.zetaComplex]; rw [show 2 * Real.pi * Complex.I / (S.m : ℂ) = ((2 * Real.pi / (S.m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have h1 : ‖c μ‖ ≤ ((S.finite_quadExp_fiber u μ.1).toFinset.card : ℝ) := by simpa [c, ThetaSetup.thetaNullQSeries, hterm1] using norm_sum_le (S.finite_quadExp_fiber u μ.1).toFinset fun x ↦ ((S.zetaComplex ^ S.phaseInt u x : ℂˣ) : ℂ)
      exact h1.trans (by exact_mod_cast card_quadExp_fiber_le_two S u μ.1)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun μ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_le μ) (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))) (((summable_norm_eF_posSupport S (realLinComb I 0)).mul_left 2).mul_right _)
  have hι : Function.Injective (fun μ : PosSupport S.qLattice ↦ dualEquiv I ⟨μ.1, mem_dual_dualFractionalIdeal S.qLattice μ.2.1⟩) := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj ((dualEquiv I).injective h))
  have : Countable (PosSupport S.qLattice) := hι.countable
  rw [show (∫ t in unitCube I, S.thetaNullComplex u (realLinComb I t) * (eF ν.1 (realLinComb I t))⁻¹) = ∫ t in unitCube I, ∑' μ : PosSupport S.qLattice, f μ t from congrArg (fun g ↦ ∫ t in unitCube I, g t) hsum_t, ← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  have hterm (μ : PosSupport S.qLattice) : (∫ t in unitCube I, f μ t) = if μ = ν then c ν else 0 := by
    let bμ : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} := ⟨μ.1, mem_dual_dualFractionalIdeal S.qLattice μ.2.1⟩
    let bν : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} := ⟨ν.1, mem_dual_dualFractionalIdeal S.qLattice ν.2.1⟩
    let Eμ : ℂ := Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w μ.1 * y w); let Eν : ℂ := Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 * y w)
    have hf_eq (t) : f μ t = (c μ * Eμ * Eν⁻¹) * ∏ j, fourier (dualEquiv I bμ j - dualEquiv I bν j) (t j : UnitAddCircle) := by
      have h1 := eF_realLinCombAt_eq I y hy t bμ; have h2 := eF_realLinCombAt_eq I y hy t bν
      have hinv (n : ℤ) (x : UnitAddCircle) : (fourier n x : ℂ)⁻¹ = fourier (-n) x := inv_eq_of_mul_eq_one_right (by rw [← fourier_add, add_neg_cancel, fourier_zero])
      have hprod : (∏ j, fourier (dualEquiv I bμ j) (t j : UnitAddCircle)) * (∏ j, (fourier (dualEquiv I bν j) (t j : UnitAddCircle))⁻¹) = ∏ j, fourier (dualEquiv I bμ j - dualEquiv I bν j) (t j : UnitAddCircle) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hinv, ← fourier_add, sub_eq_add_neg]
      change c μ * eF bμ.1 (realLinComb I t) * (eF bν.1 (realLinComb I t))⁻¹ = _; rw [← realLinCombAt_one, h1, h2, mul_inv, ← Finset.prod_inv_distrib]
      rw [show c μ * (Eμ * ∏ j, fourier (dualEquiv I bμ j) (t j : UnitAddCircle)) * (Eν⁻¹ * ∏ j, (fourier (dualEquiv I bν j) (t j : UnitAddCircle))⁻¹) =
        (c μ * Eμ * Eν⁻¹) * ((∏ j, fourier (dualEquiv I bμ j) (t j : UnitAddCircle)) * (∏ j, (fourier (dualEquiv I bν j) (t j : UnitAddCircle))⁻¹)) by ring, hprod]
    simp_rw [hf_eq, integral_const_mul]; change (c μ * Eμ * Eν⁻¹) * ∫ t in unitCube I, _ = _
    rw [unitCube, integral_piIcc_eq_torus (g := fun x ↦ ∏ j, fourier (dualEquiv I bμ j - dualEquiv I bν j) (x j)) (by fun_prop), integral_prod_fourier]
    have hiff : (fun j ↦ dualEquiv I bμ j - dualEquiv I bν j) = 0 ↔ μ = ν := by
      simp only [funext_iff, Pi.zero_apply, sub_eq_zero]; exact ⟨fun h ↦ hι (funext h), fun h j ↦ by subst h; rfl⟩
    simp only [hiff]; split_ifs with h
    · have hEeq : Eμ = Eν := by simp [Eμ, Eν, h]
      rw [hEeq, mul_one, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)), mul_one, h]
    · simp
  simp_rw [hterm]; rw [tsum_eq_single ν fun μ hμ ↦ by simp [hμ]]; simp [c]

end Lib.HilbertModularForms.Geometry.Compactification
