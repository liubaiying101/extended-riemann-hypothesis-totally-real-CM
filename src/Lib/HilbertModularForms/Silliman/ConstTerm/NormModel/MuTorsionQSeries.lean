module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeriesConv
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Single-Component `μ_𝔫`-Torsion `q`-Series Definitions and Phase Invariance

Defines `muTorsScaleFactor`, `muTorsQuadExp`, `muTorsPhaseInt`, `muTorsThetaQSeries`, and
`zetaBigComplex`, plus support containment in `rmLevelLiftQLattice` and representative independence
`zpow_phaseInt_eq_of_sub_mem`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `s`-independent nonzero scaling factor `(rmGaussFactor ...)⁻¹` making
`rmLevelThetaCoord (P.t c) e 1 r τ s (rmPeriodMap τ ![0, u₁])` holomorphic on `ℍ^F`. -/
def muTorsScaleFactor (e : F) (r : ℕ) (u₁ : F) (τ : HilbertHalfSpace F) : ℂ :=
  (rmGaussFactor e (r * r * 1) τ (rmPeriodMap τ ![0, u₁]))⁻¹

theorem muTorsScaleFactor_ne_zero (e : F) (r : ℕ) (u₁ : F) (τ : HilbertHalfSpace F) :
    muTorsScaleFactor e r u₁ τ ≠ 0 :=
  inv_ne_zero (Complex.exp_ne_zero _)

theorem muTorsScaleFactor_mul_analyticAt_tau (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) (r : ℕ) (u₁ : F)
    (s : RMLevelIndex P e (r * r * 1)) {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
        muTorsScaleFactor e r u₁ hτ *
          rmLevelThetaCoord P e 1 r hτ s (rmPeriodMap hτ ![0, u₁])) τ₀ :=
  rmLevelThetaCoord_scaled_analyticAt_tau P he one_ne_zero s ![0, u₁] hτ₀

/-- Quadratic `q`-exponent `(1/2) * e * (x + r * v₀)²` (`u₀ = 0`). -/
def muTorsQuadExp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (r : ℕ)
    (s : RMLevelIndex P e (r * r * 1)) (x : 𝓞 F) : F :=
  ((1 : F) / 2) * e * ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s) ^ 2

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

theorem finite_muTorsQuadExp_fiber (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : NumberField.IsTotallyPositive e) (r : ℕ) (s : RMLevelIndex P e (r * r * 1))
    (ν : F) : {x : 𝓞 F | muTorsQuadExp P e r s x = ν}.Finite :=
  finite_sq_shift_fiber'
    (mul_ne_zero (div_ne_zero one_ne_zero two_ne_zero) (ne_zero_of_isTotallyPositive he))
    ((r : F) * rmLevelU0 P e (r * r * 1) s) ν

theorem muTorsQuadExp_mem_posSupport (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {r : ℕ} (hr : Odd r) (i : ℕ)
    (s : RMLevelIndex P e (r * r * 1)) (x : 𝓞 F) :
    muTorsQuadExp P e r s x ∈ (rmLevelLiftQLattice P he odd_one hr i : FractionalIdeal (𝓞 F)⁰ F) ∧
      (muTorsQuadExp P e r s x = 0 ∨ NumberField.IsTotallyPositive (muTorsQuadExp P e r s x)) := by
  have hN0 : r * r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') one_ne_zero
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  have hri0 : ((r ^ i : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero i hr.pos.ne')
  have hv0 := mul_rmLevelU0_mem_P P he0 hN0 s
  have hsumP : ((r ^ i * r * 1 : ℕ) : F) * e *
      ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show ((r ^ i * r * 1 : ℕ) : F) * e *
        ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s) =
      (((r ^ i * r * 1 : ℕ) : 𝓞 F) * x : 𝓞 F) • e +
        ((r ^ i : ℕ) : 𝓞 F) • (((r * r * 1 : ℕ) : F) * e * rmLevelU0 P e (r * r * 1) s) by
      simp only [Algebra.smul_def, map_mul, map_natCast]; push_cast; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he.1) (Submodule.smul_mem _ _ hv0)
  have hsumJ : ((r ^ i * r * 1 : ℕ) : F) * e *
      ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s) ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r ^ (2 * i) * (r * r * 1) : ℕ) : F) * e) ⊔
        (P : FractionalIdeal (𝓞 F)⁰ F) := (le_sup_right : (P : FractionalIdeal (𝓞 F)⁰ F) ≤ _) hsumP
  have hinv : ((2 * (r ^ (2 * i) * (r * r * 1) : ℕ) : F) * e)⁻¹ ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰
        ((2 * (r ^ (2 * i) * (r * r * 1) : ℕ) : F) * e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem : muTorsQuadExp P e r s x ∈
      (rmLevelLiftQLattice P he odd_one hr i : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((1 : F) / 2) * e * ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s) ^ 2 ∈ _
    have hpow2 : ((r ^ (2 * i) : ℕ) : F) = ((r ^ i : ℕ) : F) ^ 2 := by
      rw [Nat.pow_mul', Nat.cast_pow, Nat.cast_pow]
    rw [show ((1 : F) / 2) * e * ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s) ^ 2 =
      ((2 * (r ^ (2 * i) * (r * r * 1) : ℕ) : F) * e)⁻¹ *
        (((r ^ i * r * 1 : ℕ) : F) * e *
          ((x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s)) ^ 2 by
      push_cast [hpow2]; field_simp [hr0, hri0, he0]]
    exact FractionalIdeal.mul_mem_mul hinv (by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hsumJ hsumJ)
  refine ⟨hmem, ?_⟩
  have hc : NumberField.IsTotallyPositive (((1 : F) / 2) * e) := by
    rw [show (1 : F) / 2 = (((1 : ℚ) / 2 : ℚ) : F) by push_cast; rfl]
    exact (NumberField.isTotallyPositive_ratCast (by norm_num)).mul he.2.1
  by_cases hz : (x : F) + (r : F) * rmLevelU0 P e (r * r * 1) s = 0
  · exact Or.inl (by simp [muTorsQuadExp, hz])
  · exact Or.inr (hc.mul (NumberField.isTotallyPositive_sq hz))

/-- Integer exponent of `ζ_{M_big}` for `muTorsThetaQSeries` at representative `u₁ : F`. -/
def muTorsPhaseInt (P : PolarizationData F) (c : NarrowClassGroup F) (𝔫 : (Ideal (𝓞 F))⁰)
    (e : F) (r M_big : ℕ) (u₁ : F) (s : RMLevelIndex (P.t c) e (r * r * 1)) (x : 𝓞 F) : ℤ :=
  let N := r * r * 1
  let M_T := Nat.card (RMLevelIndex (P.t c) e N)
  let v₀ := rmLevelU0 (P.t c) e N s
  let v₁ := rmLevelU1 (P.t c) e N s
  (-((M_big / M_T * (M_T / 2) : ℕ) : ℤ)) *
      (Algebra.trace ℚ F (((M_T : F) * v₀) * (((N : F) * e) * v₁))).num +
    ((M_big / torsNorm 𝔫 : ℕ) : ℤ) *
      (Algebra.trace ℚ F (((N : F) * e * v₀) * ((torsNorm 𝔫 : F) * u₁))).num +
    ((M_big / torsNorm 𝔫 * r : ℕ) : ℤ) *
      (Algebra.trace ℚ F (((x : F) * e) * ((torsNorm 𝔫 : F) * u₁))).num +
    ((M_big / r : ℕ) : ℤ) *
      (Algebra.trace ℚ F ((x : F) * (((N : F) * e) * v₁))).num

/-- Formal `q`-series of `muTorsScaleFactor ... * rmLevelThetaCoord ... s (rmPeriodMap τ ![0, muTorsRep t])`
in `FormalQSeries F (rmLevelLiftQLattice (P.t c) he odd_one hr i) R`. -/
def muTorsThetaQSeries (P : PolarizationData F) (c : NarrowClassGroup F) (𝔫 : (Ideal (𝓞 F))⁰)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ} (hr : Odd r) (i M_big : ℕ)
    (t : MuTorsIdx P 𝔫 c) (s : RMLevelIndex (P.t c) e (r * r * 1))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmLevelLiftQLattice (P.t c) he odd_one hr i) R where
  coeff ν := ∑ x ∈ (finite_muTorsQuadExp_fiber (P.t c) he.2.1 r s ν.1).toFinset,
    ((ζ ^ muTorsPhaseInt P c 𝔫 e r M_big (muTorsRep t) s x : Rˣ) : R)

/-- Primitive complex `M_big`-th root of unity `exp(2π i / M_big)`. -/
def zetaBigComplex (M_big : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (M_big : ℂ))) (Complex.exp_ne_zero _)

theorem muTorsThetaQSeries_map (P : PolarizationData F) (c : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ}
    (hr : Odd r) (i M_big : ℕ) (t : MuTorsIdx P 𝔫 c) (s : RMLevelIndex (P.t c) e (r * r * 1))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (muTorsThetaQSeries P c 𝔫 he hr i M_big t s ζ) =
      muTorsThetaQSeries P c 𝔫 he hr i M_big t s (Units.map φ.toMonoidHom ζ) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

omit [IsTotallyReal F] in
theorem trace_mem_int_num (P : PolarizationData F) (c : NarrowClassGroup F)
    {a b : F} (ha : a ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ muTorsDualIdeal P c) :
    ((Algebra.trace ℚ F (a * b)).num : ℚ) = Algebra.trace ℚ F (a * b) := by
  let I₁ : FractionalIdeal (𝓞 F)⁰ F := (P.t c : FractionalIdeal (𝓞 F)⁰ F)
  let I₂ : FractionalIdeal (𝓞 F)⁰ F := (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have h12 : I₁ * I₂ = FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [I₁, I₂]; rw [← mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, one_mul]
  have hab : a * b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    h12 ▸ FractionalIdeal.mul_mem_mul ha hb
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hab 1
    (FractionalIdeal.one_mem_one _)
  have hk' : (k : ℚ) = Algebra.trace ℚ F (a * b) := by simpa [Algebra.traceForm_apply] using hk
  rw [← hk', Rat.num_intCast]

omit [IsTotallyReal F] in
private lemma trace_num_sub_torsNorm (P : PolarizationData F) (c : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) {a u₁ u₂ : F} (ha : a ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F))
    (hu₁ : (torsNorm 𝔫 : F) * u₁ ∈ muTorsDualIdeal P c)
    (hsub : u₁ - u₂ ∈ muTorsDualIdeal P c) :
    (Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * u₁))).num -
      (Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * u₂))).num =
      (torsNorm 𝔫 : ℤ) * (Algebra.trace ℚ F (a * (u₁ - u₂))).num := by
  have hu₂ : (torsNorm 𝔫 : F) * u₂ ∈ muTorsDualIdeal P c := by
    have hmul := (muTorsDualIdeal P c).smul_mem (torsNorm 𝔫 : ℤ) hsub
    rw [zsmul_eq_mul, Int.cast_natCast, mul_sub] at hmul
    simpa [sub_sub_self] using (muTorsDualIdeal P c).sub_mem hu₁ hmul
  have hq : ((Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * u₁))).num : ℚ) -
      ((Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * u₂))).num : ℚ) =
      ((torsNorm 𝔫 : ℤ) * (Algebra.trace ℚ F (a * (u₁ - u₂))).num : ℤ) := by
    rw [trace_mem_int_num P c ha hu₁, trace_mem_int_num P c ha hu₂, Int.cast_mul,
      Int.cast_natCast, trace_mem_int_num P c ha hsub, ← map_sub,
      show a * ((torsNorm 𝔫 : F) * u₁) - a * ((torsNorm 𝔫 : F) * u₂) =
        (torsNorm 𝔫 : ℚ) • (a * (u₁ - u₂)) by
          rw [Algebra.smul_def, map_natCast]; ring,
      LinearMap.map_smul, smul_eq_mul]
  exact_mod_cast hq

theorem zpow_phaseInt_eq_of_sub_mem (P : PolarizationData F) (c : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t c) p0 e) (r M_big : ℕ)
    (hr : r ≠ 0) (hdvd : torsNorm 𝔫 ∣ M_big) {u₁ u₂ : F}
    (hu₁ : (torsNorm 𝔫 : F) * u₁ ∈ muTorsDualIdeal P c)
    (hsub : u₁ - u₂ ∈ muTorsDualIdeal P c)
    (s : RMLevelIndex (P.t c) e (r * r * 1)) (x : 𝓞 F) {R : Type*} [CommRing R] (ζ : Rˣ)
    (hζ : ζ ^ M_big = 1) :
    ζ ^ muTorsPhaseInt P c 𝔫 e r M_big u₁ s x = ζ ^ muTorsPhaseInt P c 𝔫 e r M_big u₂ s x := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hN0 : r * r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero hr hr) one_ne_zero
  have hv0 : ((r * r * 1 : ℕ) : F) * e * rmLevelU0 (P.t c) e (r * r * 1) s ∈
      (P.t c : FractionalIdeal (𝓞 F)⁰ F) := mul_rmLevelU0_mem_P (P.t c) he0 hN0 s
  have hxe : (x : F) * e ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (x : F) * e = x • e by rw [Algebra.smul_def]]
    exact Submodule.smul_mem _ x he.1
  have hd1 := trace_num_sub_torsNorm P c 𝔫 hv0 hu₁ hsub
  have hd2 := trace_num_sub_torsNorm P c 𝔫 hxe hu₁ hsub
  have hdiv : ((M_big / torsNorm 𝔫 : ℕ) : ℤ) * (torsNorm 𝔫 : ℤ) = (M_big : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  set diff : ℤ :=
    (Algebra.trace ℚ F (((r * r * 1 : ℕ) : F) * e * rmLevelU0 (P.t c) e (r * r * 1) s * (u₁ - u₂))).num +
      (r : ℤ) * (Algebra.trace ℚ F ((x : F) * e * (u₁ - u₂))).num
  have hphase_eq : muTorsPhaseInt P c 𝔫 e r M_big u₁ s x =
      muTorsPhaseInt P c 𝔫 e r M_big u₂ s x + (M_big : ℤ) * diff := by
    dsimp only [muTorsPhaseInt, diff]
    rw [show ((M_big / torsNorm 𝔫 * r : ℕ) : ℤ) *
        (Algebra.trace ℚ F ((x : F) * e * ((torsNorm 𝔫 : F) * u₁))).num =
        ((M_big / torsNorm 𝔫 : ℕ) : ℤ) * (r : ℤ) *
          ((Algebra.trace ℚ F ((x : F) * e * ((torsNorm 𝔫 : F) * u₂))).num +
            (torsNorm 𝔫 : ℤ) * (Algebra.trace ℚ F ((x : F) * e * (u₁ - u₂))).num) from by
        rw [Nat.cast_mul, eq_add_of_sub_eq' hd2],
      show ((M_big / torsNorm 𝔫 : ℕ) : ℤ) *
        (Algebra.trace ℚ F (((r * r * 1 : ℕ) : F) * e * rmLevelU0 (P.t c) e (r * r * 1) s *
          ((torsNorm 𝔫 : F) * u₁))).num =
        ((M_big / torsNorm 𝔫 : ℕ) : ℤ) *
          ((Algebra.trace ℚ F (((r * r * 1 : ℕ) : F) * e * rmLevelU0 (P.t c) e (r * r * 1) s *
            ((torsNorm 𝔫 : F) * u₂))).num +
            (torsNorm 𝔫 : ℤ) *
              (Algebra.trace ℚ F (((r * r * 1 : ℕ) : F) * e * rmLevelU0 (P.t c) e (r * r * 1) s *
                (u₁ - u₂))).num) from congrArg _ (eq_add_of_sub_eq' hd1)]
    rw [Nat.cast_mul (M_big / torsNorm 𝔫) r]
    linear_combination (Algebra.trace ℚ F (((r * r * 1 : ℕ) : F) * e *
        rmLevelU0 (P.t c) e (r * r * 1) s * (u₁ - u₂))).num * hdiv +
      (r : ℤ) * (Algebra.trace ℚ F ((x : F) * e * (u₁ - u₂))).num * hdiv
  rw [hphase_eq, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

end MuTorsQSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
