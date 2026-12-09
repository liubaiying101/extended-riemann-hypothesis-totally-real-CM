module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Formal `q`-Series of RM Theta-Nulls for Arbitrary Odd Level `N`

Bridges `Engine.RMThetaIndex` / `RMThetaSeries` / `RMThetaBoundary` / `RMLevelCoordBasics` directly
to `Compactification.FormalQSeries` over EVERY commutative ring `R` (including `ℤ`, `ℤ_{(2)}`, and
characteristic `2`), for ANY nonzero level `N` (in particular `N = r * r * n` with no `r ∈ {3, 5}`
restriction), and matches the complex Fourier expansions of `rmThetaNull` and
`rmLevelThetaCoord ... s 0` on `ℍ^F`.
-/

@[expose] public section
noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [IsTotallyReal F] in
private lemma finite_sq_shift_fiber {c : F} (hc : c ≠ 0) (a ν : F) :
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

omit [NumberField F] [IsTotallyReal F] in
private lemma mem_posSupport_sq_shift {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {c : F} {a : F}
    (hmem : ∀ x : 𝓞 F, c * ((x : F) + a) ^ 2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F))
    (hc_pos : NumberField.IsTotallyPositive c) (x : 𝓞 F) :
    c * ((x : F) + a) ^ 2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
      (c * ((x : F) + a) ^ 2 = 0 ∨ NumberField.IsTotallyPositive (c * ((x : F) + a) ^ 2)) :=
  ⟨hmem x, by by_cases hxa : (x : F) + a = 0 <;>
    [exact Or.inl (by simp [hxa]); exact Or.inr (hc_pos.mul (NumberField.isTotallyPositive_sq hxa))]⟩

omit [IsTotallyReal F] in
private lemma isTotallyPositive_nat_div_two_mul {n : ℕ} (hn : n ≠ 0) {e : F}
    (he : NumberField.IsTotallyPositive e) : NumberField.IsTotallyPositive (((n : F) / 2) * e) := by
  have hn2 : NumberField.IsTotallyPositive ((n : F) / 2) := by
    rw [show (n : F) / 2 = (((n : ℚ) / 2 : ℚ) : F) by push_cast; rfl]
    exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  exact hn2.mul he

private lemma hasSum_fiber_qSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {qExp : 𝓞 F → F}
    (hq : ∀ x : 𝓞 F, qExp x ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
      (qExp x = 0 ∨ NumberField.IsTotallyPositive (qExp x)))
    (hf : ∀ ν : F, {x : 𝓞 F | qExp x = ν}.Finite) (c : 𝓞 F → ℂ)
    {τ : HilbertHalfSpace F} {S : ℂ} (hS : HasSum (fun x : 𝓞 F ↦ c x * eF (qExp x) τ) S) :
    HasSum (fun ν : PosSupport M ↦ (∑ x ∈ (hf ν.1).toFinset, c x) * eF ν.1 τ) S := by
  classical
  let proj : 𝓞 F → PosSupport M := fun x ↦ ⟨qExp x, hq x⟩
  refine ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hS).sigma fun ν ↦ ?_
  have : Finite {x // proj x = ν} := ((hf ν.1).subset (t := {x | proj x = ν}) fun x hx ↦ congrArg Subtype.val hx).to_subtype
  let : Fintype {x // proj x = ν} := Fintype.ofFinite _
  let e_fib : {x // proj x = ν} ≃ (hf ν.1).toFinset :=
    ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
     fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let term : 𝓞 F → ℂ := fun x ↦ c x * eF (qExp x) τ
  have hfib : ∑ y : {x // proj x = ν}, term y.1 = (∑ x ∈ (hf ν.1).toFinset, c x) * eF ν.1 τ := by
    rw [Fintype.sum_equiv e_fib (fun y ↦ term y.1) (fun x ↦ term x.1) fun _ ↦ rfl, Finset.sum_coe_sort]
    simp only [term, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
  rw [← hfib]; exact hasSum_fintype _

/-! ### Part 1: Ambient `q`-lattice and general-level RM theta-null `q`-series -/

/-- Ambient fractional ideal `(2 N e)⁻¹ · (span(N e) ⊔ P)²` containing all `q`-exponents
`((N : F) / 2) * e * (x + a)²` for `x ∈ 𝓞_F` and `a ∈ rmDualIdeal0 P e N`. -/
def rmThetaQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {N : ℕ} (hN : N ≠ 0) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * N : F) * e))⁻¹ *
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e) ⊔ (P : FractionalIdeal (𝓞 F)⁰ F)) ^ 2))
    (mul_ne_zero (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN)) (ne_zero_of_isTotallyPositive he))))
      (pow_ne_zero 2 fun hzero ↦ P.ne_zero (le_bot_iff.mp (le_sup_right.trans hzero.le))))

/-- The quadratic `q`-exponent `((N : F) / 2) * e * (x + rmThetaLift P e N a)²`. -/
def rmQuadExp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (a : RMThetaIndex P e N) (x : 𝓞 F) : F :=
  ((N : F) / 2) * e * ((x : F) + rmThetaLift P e N a) ^ 2

theorem quadExp_mem_rmThetaQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {N : ℕ} (hN : N ≠ 0) (x : 𝓞 F) {a : F} (ha : a ∈ rmDualIdeal0 P e N) :
    ((N : F) / 2) * e * ((x : F) + a) ^ 2 ∈ (rmThetaQLattice P he hN : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 := ne_zero_of_isTotallyPositive he; have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e) ⊔ (P : FractionalIdeal (𝓞 F)⁰ F)
  have hxJ : ((N : F) * e) * (x : F) ∈ J := (le_sup_left : _ ≤ J) <| by
    rw [show ((N : F) * e) * (x : F) = (x : 𝓞 F) • ((N : F) * e) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ x (FractionalIdeal.mem_spanSingleton_self _ _)
  have haJ : ((N : F) * e) * a ∈ J := (le_sup_right : _ ≤ J) <| by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ha
    obtain ⟨p, hp, hy⟩ := ha; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN0 he0), one_mul]
  have hsumJ : ((N : F) * e) * ((x : F) + a) ∈ J := by rw [mul_add]; exact Submodule.add_mem _ hxJ haJ
  have hinv : ((2 * N : F) * e)⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * N : F) * e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  rw [show ((N : F) / 2) * e * ((x : F) + a) ^ 2 = ((2 * N : F) * e)⁻¹ * (((N : F) * e) * ((x : F) + a)) ^ 2 by field_simp [hN0, he0]]
  exact FractionalIdeal.mul_mem_mul hinv (by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hsumJ hsumJ)

theorem rmQuadExp_mem_posSupport (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {N : ℕ} (hN : N ≠ 0) (a : RMThetaIndex P e N) (x : 𝓞 F) :
    rmQuadExp P e N a x ∈ (rmThetaQLattice P he hN : FractionalIdeal (𝓞 F)⁰ F) ∧
      (rmQuadExp P e N a x = 0 ∨ NumberField.IsTotallyPositive (rmQuadExp P e N a x)) :=
  mem_posSupport_sq_shift (fun y ↦ quadExp_mem_rmThetaQLattice P he hN y (rmThetaLift_mem P e N a))
    (isTotallyPositive_nat_div_two_mul hN he) x

theorem finite_rmQuadExp_fiber (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {N : ℕ} (hN : N ≠ 0) (a : RMThetaIndex P e N) (ν : F) : {x : 𝓞 F | rmQuadExp P e N a x = ν}.Finite :=
  finite_sq_shift_fiber (mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hN) two_ne_zero)
    (ne_zero_of_isTotallyPositive he)) (rmThetaLift P e N a) ν

/-- Formal `q`-series of `rmThetaNull P e N a` over any commutative ring `R`, for any `N ≠ 0`. -/
def rmThetaNullQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {N : ℕ} (hN : N ≠ 0) (a : RMThetaIndex P e N) (R : Type*) [CommRing R] :
    FormalQSeries F (rmThetaQLattice P he hN) R where
  coeff ν := ((finite_rmQuadExp_fiber P he hN a ν.1).toFinset.card : R)

theorem rmThetaNullQSeries_constCoeff_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {N : ℕ} (hN : N ≠ 0) (R : Type*) [CommRing R] :
    (rmThetaNullQSeries P he hN 0 R).coeff (PosSupport.zero (rmThetaQLattice P he hN)) = 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e N)
  have hx₀' : (x₀ : F) = rmThetaLift P e N 0 := hx₀
  have hcoeff : ((N : F) / 2) * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hN) two_ne_zero) (ne_zero_of_isTotallyPositive he)
  have hfin : (finite_rmQuadExp_fiber P he hN 0 (PosSupport.zero (rmThetaQLattice P he hN)).1).toFinset = {-x₀} := by
    ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, rmQuadExp, PosSupport.zero]
    rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff]
    exact ⟨fun h ↦ Subtype.ext (show (x : F) = ((-x₀ : 𝓞 F) : F) by rw [show ((-x₀ : 𝓞 F) : F) = -(x₀ : F) from rfl, hx₀']; exact eq_neg_of_add_eq_zero_left h),
      fun h ↦ by subst h; rw [show ((-x₀ : 𝓞 F) : F) = -(x₀ : F) from rfl, hx₀', neg_add_cancel]⟩
  simp [rmThetaNullQSeries, hfin]

theorem isUnit_rmThetaNullQSeries_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {N : ℕ} (hN : N ≠ 0) (R : Type*) [CommRing R] :
    IsUnit (rmThetaNullQSeries P he hN 0 R) :=
  (isUnit_iff_constCoeff_formalQSeries _).mpr (by rw [rmThetaNullQSeries_constCoeff_zero]; exact isUnit_one)

theorem rmThetaNullQSeries_constCoeff_of_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {N : ℕ} (hN : N ≠ 0) {a : RMThetaIndex P e N} (ha : a ≠ 0) (R : Type*) [CommRing R] :
    (rmThetaNullQSeries P he hN a R).coeff (PosSupport.zero (rmThetaQLattice P he hN)) = 0 := by
  classical
  have hcoeff : ((N : F) / 2) * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hN) two_ne_zero) (ne_zero_of_isTotallyPositive he)
  have hfin : (finite_rmQuadExp_fiber P he hN a (PosSupport.zero (rmThetaQLattice P he hN)).1).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmQuadExp, PosSupport.zero] at hx
    rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff] at hx
    exact rmThetaLift_notMem_lat_of_ne_zero P e N ha <| (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
      ⟨-x, by change algebraMap (𝓞 F) F (-x) = rmThetaLift P e N a; rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hx).symm⟩
  simp [rmThetaNullQSeries, hfin]

theorem rmThetaNullQSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {N : ℕ} (hN : N ≠ 0) (a : RMThetaIndex P e N) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    TateCuspData.mapFormalQSeries φ (rmThetaNullQSeries P he hN a R) = rmThetaNullQSeries P he hN a S := by
  ext ν; exact map_natCast φ _

theorem hasSum_rmThetaNull_eq_qSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) {N : ℕ} (hN : N ≠ 0) (a : RMThetaIndex P e N) (τ : HilbertHalfSpace F) :
    HasSum (fun ν : PosSupport (rmThetaQLattice P he hN) ↦ (rmThetaNullQSeries P he hN a ℂ).coeff ν * eF ν.1 τ)
      (rmThetaNull P e N a τ) := by
  have hterm (x : 𝓞 F) : rmThetaTerm e N τ (rmThetaLift P e N a) 0 x = eF (rmQuadExp P e N a x) τ := by
    simp only [rmThetaTerm, eF, rmQuadExp, Pi.zero_apply, mul_zero, add_zero, map_mul, map_div₀,
      map_natCast, map_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show (realEmb w (2 : F) : ℂ) = 2 by simp only [map_ofNat, Complex.ofReal_ofNat]]; ring
  have hsum : HasSum (fun x : 𝓞 F ↦ (1 : ℂ) * eF (rmQuadExp P e N a x) τ) (rmThetaNull P e N a τ) := by
    rw [rmThetaNull, rmThetaCoord_zero_eq_classical, rmClassicalTheta]; simp_rw [one_mul, ← hterm]
    exact (summable_rmThetaTerm he hN τ (rmThetaLift P e N a) 0).hasSum
  simpa [rmThetaNullQSeries] using hasSum_fiber_qSeries (rmQuadExp_mem_posSupport P he hN a)
    (finite_rmQuadExp_fiber P he hN a) (fun _ ↦ 1) hsum

/-! ### Part 2: Level-`r² n` theta coordinates `rmLevelThetaCoord P e n r τ s 0` -/

open Classical in
/-- Zero-preserving first coordinate lift `u₀(s) ∈ rmDualIdeal0 P e (r² n)`. -/
def rmLevelU0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : F :=
  if s.1 = 0 then 0 else rmThetaLift P e N s.1

open Classical in
/-- Zero-preserving second coordinate lift `u₁(s) ∈ rmDualIdeal1 e (r² n)`. -/
def rmLevelU1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) : F :=
  if s.2 = 0 then 0 else rmDualLift1 P e N s.2

/-- Quadratic `q`-exponent `((n : F) / 2) * e * (x + r * u₀(s))²` of `rmLevelThetaCoord ... s 0`. -/
def rmLevelQuadExp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) : F :=
  ((n : F) / 2) * e * ((x : F) + (r : F) * rmLevelU0 P e (r * r * n) s) ^ 2

omit [IsTotallyReal F] in
private lemma rmLevelU0_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) :
    rmLevelU0 P e N s ∈ rmDualIdeal0 P e N := by by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]

omit [IsTotallyReal F] in
private lemma rmLevelU1_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) (s : RMLevelIndex P e N) :
    rmLevelU1 P e N s ∈ rmDualIdeal1 e N := by
  by_cases h : s.2 = 0 <;> simp [rmLevelU1, h]; exact (Quotient.out s.2 : rmDualIdeal1 e N).2

omit [IsTotallyReal F] in
private lemma rat_num_of_trace_mem_dual {u v : F} (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F (u * v)).num : ℚ) = Algebra.trace ℚ F (u * v) := by
  have huv : u * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by simpa only [one_mul] using FractionalIdeal.mul_mem_mul hu hv
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp huv 1 (FractionalIdeal.one_mem_one _)
  have hk' : (k : ℚ) = Algebra.trace ℚ F (u * v) := by simpa [Algebra.traceForm_apply] using hk
  rw [← hk', Rat.num_intCast]

theorem rmLevelQuadExp_mem_posSupport (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) :
    rmLevelQuadExp P e n r s x ∈
        (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') : FractionalIdeal (𝓞 F)⁰ F) ∧
      (rmLevelQuadExp P e n r s x = 0 ∨ NumberField.IsTotallyPositive (rmLevelQuadExp P e n r s x)) := by
  have hN0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'; have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  refine mem_posSupport_sq_shift (fun y ↦ ?_) (isTotallyPositive_nat_div_two_mul hn.pos.ne' he.2.1) x
  have hu0 : ((r * r * n : ℕ) : F) * e * rmLevelU0 P e (r * r * n) s ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU0_mem P e (r * r * n) s
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0), one_mul]
  have hyP : ((r * n : ℕ) : F) * e * ((y : F) + (r : F) * rmLevelU0 P e (r * r * n) s) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((r * n : ℕ) : F) * e * ((y : F) + (r : F) * rmLevelU0 P e (r * r * n) s) =
        (((r * n : ℕ) : 𝓞 F) * y : 𝓞 F) • e + ((r * r * n : ℕ) : F) * e * rmLevelU0 P e (r * r * n) s by
      simp only [Algebra.smul_def, map_mul, map_natCast]; push_cast; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he.1) hu0
  have hyJ : ((r * n : ℕ) : F) * e * ((y : F) + (r : F) * rmLevelU0 P e (r * r * n) s) ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) ⊔ (P : FractionalIdeal (𝓞 F)⁰ F) :=
    (le_sup_right : (P : FractionalIdeal (𝓞 F)⁰ F) ≤ _) hyP
  have hinv : ((2 * (r * r * n : ℕ) : F) * e)⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r * r * n : ℕ) : F) * e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  rw [show ((n : F) / 2) * e * ((y : F) + (r : F) * rmLevelU0 P e (r * r * n) s) ^ 2 = ((2 * (r * r * n : ℕ) : F) * e)⁻¹ *
      (((r * n : ℕ) : F) * e * ((y : F) + (r : F) * rmLevelU0 P e (r * r * n) s)) ^ 2 by push_cast; field_simp [hn0, hr0, he0]]
  exact FractionalIdeal.mul_mem_mul hinv (by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hyJ hyJ)

theorem finite_rmLevelQuadExp_fiber (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {n r : ℕ} (hn : n ≠ 0) (s : RMLevelIndex P e (r * r * n)) (ν : F) : {x : 𝓞 F | rmLevelQuadExp P e n r s x = ν}.Finite :=
  finite_sq_shift_fiber (mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero) (ne_zero_of_isTotallyPositive he)) ((r : F) * rmLevelU0 P e (r * r * n) s) ν

/-- Root-of-unity exponent `(-(M / 2) * Tr(M u₀ N e u₁) + (M / r) * Tr(x N e u₁) : ℤ)` for `ζ_M`. -/
def rmLevelPhaseInt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) : ℤ :=
  -((Nat.card (RMLevelIndex P e (r * r * n)) / 2 : ℕ) : ℤ) * (Algebra.trace ℚ F (((Nat.card (RMLevelIndex P e (r * r * n)) : F) * rmLevelU0 P e (r * r * n) s) * ((((r * r * n : ℕ) : F) * e) * rmLevelU1 P e (r * r * n) s))).num +
    ((Nat.card (RMLevelIndex P e (r * r * n)) / r : ℕ) : ℤ) * (Algebra.trace ℚ F ((x : F) * ((((r * r * n : ℕ) : F) * e) * rmLevelU1 P e (r * r * n) s))).num

/-- Formal `q`-series of `rmLevelThetaCoord P e n r τ s 0` over any `R` with a unit `ζ : Rˣ`. -/
def rmLevelThetaNullQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R where
  coeff ν := ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset, ((ζ ^ rmLevelPhaseInt P e n r s x : Rˣ) : R)

/-- Primitive complex `M`-th root of unity `exp(2πi / |RMLevelIndex|)` as a unit of `ℂ`. -/
def zetaLevelComplex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ))) (Complex.exp_ne_zero _)

theorem rmLevelThetaNullQSeries_constCoeff_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R] (ζ : Rˣ) :
    (rmLevelThetaNullQSeries P he hn hr 0 ζ).coeff (PosSupport.zero
      (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))) = 1 := by
  classical
  have hcoeff : ((n : F) / 2) * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') two_ne_zero) (ne_zero_of_isTotallyPositive he.2.1)
  have hu0 : rmLevelU0 P e (r * r * n) 0 = 0 := by simp [rmLevelU0]
  have hu1 : rmLevelU1 P e (r * r * n) 0 = 0 := by simp [rmLevelU1]
  have hfin : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 (PosSupport.zero
      (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))).1).toFinset = {(0 : 𝓞 F)} := by
    ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, rmLevelQuadExp, hu0, mul_zero, add_zero, PosSupport.zero]
    rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff]; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by simp [h]⟩
  have hph : rmLevelPhaseInt P e n r 0 0 = 0 := by simp [rmLevelPhaseInt, hu0, hu1]
  change ∑ x ∈ _, _ = 1; rw [hfin, Finset.sum_singleton, hph, zpow_zero, Units.val_one]

theorem isUnit_rmLevelThetaNullQSeries_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R] (ζ : Rˣ) : IsUnit (rmLevelThetaNullQSeries P he hn hr 0 ζ) :=
  (isUnit_iff_constCoeff_formalQSeries _).mpr (by rw [rmLevelThetaNullQSeries_constCoeff_zero]; exact isUnit_one)

theorem rmLevelThetaNullQSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmLevelThetaNullQSeries P he hn hr s ζ) = rmLevelThetaNullQSeries P he hn hr s (Units.map φ.toMonoidHom ζ) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

theorem hasSum_rmLevelThetaCoord_zero_eq_qSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) :
    HasSum (fun ν : PosSupport (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) ↦
        (rmLevelThetaNullQSeries P he hn hr s (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ) (rmLevelThetaCoord P e n r τ s 0) := by
  classical
  let N := r * r * n; let M := Nat.card (RMLevelIndex P e N)
  let u₀ := rmLevelU0 P e N s; let u₁ := rmLevelU1 P e N s; let u : RMComplexSpace F := rmLevelLift P e N τ s
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hNe0 : (N : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN0) (ne_zero_of_isTotallyPositive he.2.1)
  have hM_card : M = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN0
  have hM_odd : Odd M := by rw [hM_card]; exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hM_div2 : (M : ℂ) = 2 * ((M / 2 : ℕ) : ℂ) + 1 := by exact_mod_cast (show M = 2 * (M / 2) + 1 by have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; omega)
  have hM_divr : ((M / r : ℕ) : ℂ) * (r : ℂ) = (M : ℂ) := by
    have hrM : r ∣ M := by rw [hM_card]; exact dvd_trans (dvd_trans ⟨r * n, by ring⟩ (dvd_pow_self N (by have := Module.finrank_pos (R := ℚ) (M := F); omega))) (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero))
    exact_mod_cast Nat.div_mul_cancel hrM
  let C_s : ℂ := (rmRescaledMult P e n r τ u)⁻¹ * Complex.exp (-((rmAutomorphyForm e N τ u u) / 2)) * rmGaussFactor e n τ ((r : ℂ) • u)
  have hcoord : rmLevelThetaCoord P e n r τ s 0 = C_s * rmClassicalTheta e n τ 0 ((r : ℂ) • u) := by
    obtain ⟨x₀, hx₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
    have hcl : rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • u) = rmClassicalTheta e n τ 0 ((r : ℂ) • u) := by simpa [hx₀] using rmClassicalTheta_add_int e n τ 0 x₀ ((r : ℂ) • u)
    simp only [rmLevelThetaCoord, Pi.smul_apply, smul_eq_mul, thetaShift_apply_apply, map_zero, zero_add, rmLagTheta0, rmThetaCoord]
    change (rmRescaledMult P e n r τ u)⁻¹ * (Complex.exp (-((rmAutomorphyForm e N τ) u u / 2)) * (rmGaussFactor e n τ ((r : ℂ) • u) * rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • u))) = _
    rw [hcl]; dsimp only [C_s]; ring
  have hsum_x : HasSum (fun x : 𝓞 F ↦ C_s * rmThetaTerm e n τ 0 ((r : ℂ) • u) x) (rmLevelThetaCoord P e n r τ s 0) :=
    hcoord ▸ (summable_rmThetaTerm he.2.1 hn.pos.ne' τ 0 ((r : ℂ) • u)).hasSum.mul_left C_s
  have hu1_dual : ((N : F) * e) * u₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU1_mem P e N s
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hyz⟩ := h; change ((N : F) * e) * rmLevelU1 P e N s ∈ _; rwa [hyz, ← mul_assoc, mul_inv_cancel₀ hNe0, one_mul]
  have hu0_int : (M : F) * u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    have hv₀ : rmPeriodMap τ₀ ![u₀, u₁] ∈ rmDualLattice P e N τ₀ := (mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ₀ ![u₀, u₁]).mpr ⟨rmLevelU0_mem P e N s, rmLevelU1_mem P e N s⟩
    obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ₀ hv₀
    have hMy : M • ![u₀, u₁] = y := rmPeriodMap_injective τ₀ (by rw [map_nsmul, hy_eq])
    have h1 := (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1; rwa [← hMy, Pi.smul_apply, nsmul_eq_mul] at h1
  let S_u : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * u₀ * u₁) : ℂ)
  have hterm (x : 𝓞 F) : C_s * rmThetaTerm e n τ 0 ((r : ℂ) • u) x = ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ) * eF (rmLevelQuadExp P e n r s x) τ := by
    let S_x : ℂ := ∑ w : InfinitePlace F, (realEmb w (e * (x : F) * u₁) : ℂ)
    have hrm : (rmRescaledMult P e n r τ u)⁻¹ = Complex.exp (-Real.pi * Complex.I * (M : ℂ) * (N : ℂ) * S_u) := by
      simp only [rmRescaledMult, rmMultiplier, ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1
      have hxy : ∑ w : InfinitePlace F, (((N : ℝ) * realEmb w e * rmCoordX τ w u * rmCoordY τ w u : ℝ) : ℂ) = (N : ℂ) * S_u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hx := (rmCoord_rmPeriodMap τ ![u₀, u₁] w).1; have hy := (rmCoord_rmPeriodMap τ ![u₀, u₁] w).2
        change rmCoordX τ w u = _ at hx; change rmCoordY τ w u = _ at hy; rw [hx, hy]; simp [map_mul]; ring
      rw [hxy]; ring
    have hgauss : Complex.exp (-((rmAutomorphyForm e N τ u u) / 2)) * rmGaussFactor e n τ ((r : ℂ) • u) =
        Complex.exp (Real.pi * Complex.I * (N : ℂ) * (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ) + S_u)) := by
      rw [rmGaussFactor, ← Complex.exp_add]; congr 1
      simp only [rmAutomorphyForm_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, S_u, mul_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have him : (τ w).im ≠ 0 := (τ w).im_pos.ne'
      have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
      have hu_w : u w = (realEmb w u₀ : ℂ) * ((τ w).re + Complex.I * (τ w).im) + (realEmb w u₁ : ℂ) := by change (rmPeriodMap τ ![u₀, u₁]) w = _; simp [rmPeriodMap, htau]
      have hconj : starRingEnd ℂ (u w) = (realEmb w u₀ : ℂ) * ((τ w).re - Complex.I * (τ w).im) + (realEmb w u₁ : ℂ) := by rw [hu_w]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj, hu_w, htau]; simp only [N, map_mul]; push_cast; field_simp [him]; ring
    have htr_pair : (((Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * e) * u₁))).num : ℤ) : ℂ) = (M : ℂ) * (N : ℂ) * S_u := by
      have hq : ((Algebra.trace ℚ F (((M : F) * u₀) * (((N : F) * e) * u₁))).num : ℚ) = (M : ℚ) * (N : ℚ) * Algebra.trace ℚ F (e * u₀ * u₁) := by
        rw [rat_num_of_trace_mem_dual hu0_int hu1_dual, show ((M : F) * u₀) * (((N : F) * e) * u₁) = ((M : ℚ) * (N : ℚ)) • (e * u₀ * u₁) by rw [Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
      have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq; push_cast at hc; rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
    have htr_term : (((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * u₁))).num : ℤ) : ℂ) = (N : ℂ) * S_x := by
      have hq : ((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * u₁))).num : ℚ) = (N : ℚ) * Algebra.trace ℚ F (e * (x : F) * u₁) := by
        rw [rat_num_of_trace_mem_dual ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩) hu1_dual, show (x : F) * (((N : F) * e) * u₁) = (N : ℚ) • (e * (x : F) * u₁) by rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
      have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq; push_cast at hc; rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
    have hζ : ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ) = Complex.exp (-2 * Real.pi * Complex.I * ((M / 2 : ℕ) : ℂ) * (N : ℂ) * S_u + 2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) * S_x) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaLevelComplex, Units.val_mk0, ← Complex.exp_intCast_mul]; congr 1
      dsimp only [rmLevelPhaseInt]; rw [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      dsimp only [M, N, u₀, u₁] at htr_pair htr_term hM0 hM_divr; rw [htr_pair, htr_term]
      have h_mr : ((Nat.card (RMLevelIndex P e (r * r * n)) / r : ℕ) : ℂ) * ((↑(r * r * n) : ℂ) * S_x) =
          (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) * ((r : ℂ) * (n : ℂ) * S_x) := by
        rw [show (↑(r * r * n) : ℂ) = (r : ℂ) * (r : ℂ) * (n : ℂ) by push_cast; ring]; linear_combination ((r : ℂ) * (n : ℂ) * S_x) * hM_divr
      rw [h_mr]; field_simp [hM0]; ring
    have hC : C_s * rmThetaTerm e n τ 0 ((r : ℂ) • u) x = Complex.exp (-Real.pi * Complex.I * (M : ℂ) * (N : ℂ) * S_u +
          Real.pi * Complex.I * (N : ℂ) * (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ) + S_u) +
          Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w (x : F) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w (x : F) : ℂ) * ((r : ℂ) * u w))) := by
      rw [show C_s * rmThetaTerm e n τ 0 ((r : ℂ) • u) x = (rmRescaledMult P e n r τ u)⁻¹ * (Complex.exp (-((rmAutomorphyForm e N τ u u) / 2)) * rmGaussFactor e n τ ((r : ℂ) • u)) * rmThetaTerm e n τ 0 ((r : ℂ) • u) x by dsimp only [C_s]; ring,
        hrm, hgauss, rmThetaTerm, ← Complex.exp_add, ← Complex.exp_add]; simp [add_assoc, add_zero]
    rw [hC, hζ, eF, ← Complex.exp_add]; congr 1
    have hu_sum : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w (x : F) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w (x : F) : ℂ) * ((r : ℂ) * u w)) =
        ∑ w : InfinitePlace F, ((n : ℂ) * (realEmb w e : ℂ) * ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w u₀ : ℂ)) * (τ w : ℂ)) + 2 * (r : ℂ) * (n : ℂ) * S_x := by
      simp only [S_x, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have huw : u w = (realEmb w u₀ : ℂ) * (τ w : ℂ) + (realEmb w u₁ : ℂ) := rfl
      rw [huw]; simp only [map_mul]; push_cast; ring
    have hquad_sum : ∑ w : InfinitePlace F, (realEmb w (rmLevelQuadExp P e n r s x) : ℂ) * (τ w : ℂ) =
        ∑ w : InfinitePlace F, (((n : ℂ) / 2) * (realEmb w e : ℂ) * ((realEmb w (x : F) : ℂ) + (r : ℂ) * (realEmb w u₀ : ℂ)) ^ 2 * (τ w : ℂ)) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_; change (realEmb w (((n : F) / 2) * e * ((x : F) + (r : F) * u₀) ^ 2) : ℂ) * (τ w : ℂ) = _
      simp only [map_mul, map_div₀, map_natCast, map_pow, map_add, map_ofNat]; push_cast; ring
    have hτ_eq : Real.pi * Complex.I * (N : ℂ) * (∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * (τ w : ℂ)) +
        Real.pi * Complex.I * (∑ w : InfinitePlace F, (n : ℂ) * (realEmb w e : ℂ) * ((realEmb w (x : F) : ℂ) ^ 2 + 2 * (r : ℂ) * (realEmb w (x : F) : ℂ) * (realEmb w u₀ : ℂ)) * (τ w : ℂ)) =
        2 * Real.pi * Complex.I * (∑ w : InfinitePlace F, ((n : ℂ) / 2) * (realEmb w e : ℂ) * ((realEmb w (x : F) : ℂ) + (r : ℂ) * (realEmb w u₀ : ℂ)) ^ 2 * (τ w : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hN_eq : (N : ℂ) = (r : ℂ) * (r : ℂ) * (n : ℂ) := by push_cast [N]; ring
      rw [hN_eq]; ring
    rw [hu_sum, hquad_sum]; linear_combination hτ_eq - (Real.pi * Complex.I * (N : ℂ) * S_u) * hM_div2
  exact hasSum_fiber_qSeries (rmLevelQuadExp_mem_posSupport P he hn hr s) (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s)
    (fun x ↦ ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)) (hsum_x.congr_fun fun x ↦ (hterm x).symm)

end Lib.HilbertModularForms.Geometry.Engine
