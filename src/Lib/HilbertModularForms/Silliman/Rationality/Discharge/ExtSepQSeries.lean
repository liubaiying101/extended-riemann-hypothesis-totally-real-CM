module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDedekindQNormal
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtEvenQSeries
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Formal `q`-Series of Extended Orbit-Separation Theta Constants (`ExtSepQSeries`)

Defines `rmSepQuadExp`, `rmSepPhaseInt`, `rmSepThetaBaseQSeries`, and proves
`rmSepThetaBaseQSeries_mem_formalRingQ0` (under `rmExtCuspUnitSubgroup ep`) and exact
convergence to `rmLevelAbFun (P.t cl) ep.e 1 ep.r ep.i c` on `ℍ^F` (`hasSum_rmSepThetaAb_eq_qSeries`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section SepQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Quadratic `q`-exponent `(1 / 2) * e * (x + a_c)^2` of `rmLevelAbFun` (`n = 1`). -/
def rmSepQuadExp (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) (x : 𝓞 F) : F :=
  (1 / 2 : F) * ep.e * ((x : F) + rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c) ^ 2

theorem rmSepQuadExp_mem_posSupport (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) (x : 𝓞 F) :
    rmSepQuadExp ep c x ∈ (rmSepQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ∧
      (rmSepQuadExp ep c x = 0 ∨ NumberField.IsTotallyPositive (rmSepQuadExp ep c x)) := by
  let N_sep := 2 * ep.r'
  have hN : N_sep ≠ 0 := mul_ne_zero two_ne_zero ep.hr'.pos.ne'
  have hNF : (N_sep : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  let a := rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c
  have hmem_char := (rmLevelAbChar_mem (P.t cl) ep.he one_ne_zero ep.hr.pos.ne' ep.i c).1
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N_sep : F) * ep.e) ⊔ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have hxJ : ((N_sep : F) * ep.e) * (x : F) ∈ J := (le_sup_left : _ ≤ J) <| by
    rw [show ((N_sep : F) * ep.e) * (x : F) = x • ((N_sep : F) * ep.e) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ x (FractionalIdeal.mem_spanSingleton_self _ _)
  have haJ : ((N_sep : F) * ep.e) * a ∈ J := (le_sup_right : _ ≤ J) <| by
    have h := hmem_char
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hy⟩ := h
    dsimp only [a, N_sep]
    have hmul : ((2 * ep.r' : ℕ) : F) * ep.e = 2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e := by
      dsimp only [ExtParams.r']; push_cast; ring
    have hne : (2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e : F) ≠ 0 := by
      rw [← hmul]; exact mul_ne_zero hNF he0
    rwa [hmul, hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hsumJ : ((N_sep : F) * ep.e) * ((x : F) + a) ∈ J := by
    rw [mul_add]; exact Submodule.add_mem _ hxJ haJ
  have hinv : (((2 * N_sep ^ 2 : ℕ) : F) * ep.e)⁻¹ ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ (((2 * N_sep ^ 2 : ℕ) : F) * ep.e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem : rmSepQuadExp ep c x ∈ (rmSepQLattice ep : FractionalIdeal (𝓞 F)⁰ F) := by
    have hsq : (((N_sep : F) * ep.e) * ((x : F) + a)) ^ 2 ∈ J ^ 2 := by
      have hm := FractionalIdeal.mul_mem_mul hsumJ hsumJ; rwa [← sq, ← sq] at hm
    have heq : rmSepQuadExp ep c x =
        (((2 * N_sep ^ 2 : ℕ) : F) * ep.e)⁻¹ * ((((N_sep : F) * ep.e) * ((x : F) + a)) ^ 2) := by
      simp only [rmSepQuadExp, a]; push_cast; field_simp [hNF, he0]
    rw [heq]; exact FractionalIdeal.mul_mem_mul hinv hsq
  refine ⟨hmem, ?_⟩
  by_cases hxa : (x : F) + a = 0
  · exact Or.inl (by simp [rmSepQuadExp, show (x : F) + rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c = 0 from hxa])
  · have hhalf : NumberField.IsTotallyPositive ((1 / 2 : F) * ep.e) := by
      have hq : NumberField.IsTotallyPositive ((1 / 2 : ℚ) : F) :=
        NumberField.isTotallyPositive_ratCast (by norm_num)
      rw [show (1 / 2 : F) = ((1 / 2 : ℚ) : F) by push_cast; ring]
      exact hq.mul ep.he.2.1
    exact Or.inr (hhalf.mul (NumberField.isTotallyPositive_sq hxa))

theorem finite_rmSepQuadExp_fiber (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) (ν : F) :
    {x : 𝓞 F | rmSepQuadExp ep c x = ν}.Finite := by
  by_cases hne : ({x : 𝓞 F | rmSepQuadExp ep c x = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hc : (1 / 2 : F) * ep.e ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_zero_of_isTotallyPositive ep.he.2.1)
    let a := rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c
    have hsub : {x : 𝓞 F | rmSepQuadExp ep c x = ν} ⊆
        (Subtype.val ⁻¹' ({(x₀ : F), -(x₀ : F) - 2 * a} : Set F)) := fun x hx ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (hx.trans hx₀.symm)) with h | h
      · exact Or.inl (show (x : F) = (x₀ : F) by linear_combination h)
      · exact Or.inr (Set.mem_singleton_iff.mpr (show (x : F) = -(x₀ : F) - 2 * a by
          linear_combination h))
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma rmLevelAbChar_scaled_mem (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) :
    ((2 * ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c ∈
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧
      ((2 * ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hNF : ((2 * ep.r' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero ep.hr'.pos.ne')
  have hmul : (2 * (ep.r' : F)) * ep.e = 2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e := by
    dsimp only [ExtParams.r']; push_cast; ring
  have hne : (2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e : F) ≠ 0 := by
    rw [← hmul]; exact_mod_cast mul_ne_zero hNF he0
  obtain ⟨h0, h1⟩ := rmLevelAbChar_mem (P.t cl) ep.he one_ne_zero ep.hr.pos.ne' ep.i c
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h0 h1
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hy⟩ := h0
    rwa [hmul, hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · obtain ⟨q, hq, hy⟩ := h1
    rwa [hmul, hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma trace_sep_phase_mem_dual (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) (x : 𝓞 F) :
    (extSepPhaseOrder ep : F) * ep.e *
        ((x : F) + rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  obtain ⟨ha_P, hb_dual⟩ := rmLevelAbChar_scaled_mem ep c
  have hx_term : (extSepPhaseOrder ep : F) * ep.e * (x : F) *
      rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (extSepPhaseOrder ep : F) * ep.e * (x : F) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c =
        ((2 * (ep.r' : 𝓞 F) * (polDegree (P.t cl) ep.e : 𝓞 F) * x : 𝓞 F)) •
          (((2 * ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c) by
      simp only [extSepPhaseOrder, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
      push_cast; ring]
    exact Submodule.smul_mem _ _ hb_dual
  have ha_term : (extSepPhaseOrder ep : F) * ep.e *
      rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c *
      rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((2 * ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c) ∈
        (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
        (FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹))
          ha_P)
    have hmul := FractionalIdeal.mul_mem_mul h1 hb_dual
    rw [one_mul] at hmul
    rwa [show (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((2 * ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c) *
        (((2 * ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c) =
        (extSepPhaseOrder ep : F) * ep.e *
          rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c *
          rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c by
      dsimp only [extSepPhaseOrder]; push_cast; field_simp [he0]; ring] at hmul
  rw [mul_add, add_mul]
  exact Submodule.add_mem _ hx_term ha_term

/-- Root-of-unity phase exponent for `ζ_{M_sep}` in `rmLevelAbFun` (`n = 1`). -/
def rmSepPhaseInt (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) (x : 𝓞 F) : ℤ :=
  (Algebra.trace ℚ F ((extSepPhaseOrder ep : F) * ep.e *
    ((x : F) + rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c) *
    rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c)).num

/-- Formal `q`-series of `rmLevelAbFun (P.t cl) ep.e 1 ep.r ep.i c` over any `R` with `ζ_sep : Rˣ`. -/
def rmSepThetaBaseQSeries (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) {R : Type*} [CommRing R]
    (ζ_sep : Rˣ) : FormalQSeries F (rmSepQLattice ep) R where
  coeff ν := ∑ x ∈ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset,
    ((ζ_sep ^ rmSepPhaseInt ep c x : Rˣ) : R)

/-- Primitive complex `M_sep`-th root of unity `exp(2πi / extSepPhaseOrder ep)`. -/
def zetaSepComplex (ep : ExtParams P 𝔫 cl) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (extSepPhaseOrder ep : ℂ)))
    (Complex.exp_ne_zero _)

theorem rmSepThetaBaseQSeries_map (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ_sep : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmSepThetaBaseQSeries ep c ζ_sep) =
      rmSepThetaBaseQSeries ep c (Units.map φ.toMonoidHom ζ_sep) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

omit [NumberField.IsTotallyReal F] in
private lemma sep_trace_int_eq_num {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F x).num : ℚ) = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  have hk' : (k : ℚ) = Algebra.trace ℚ F x := by simpa [Algebra.traceForm_apply] using hk
  rw [← hk', Rat.num_intCast]

private lemma rmLevelThetaLift_int_mem_one {N : ℕ} (hN : N ≠ 0) (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e N) :
    (Nat.card (RMLevelIndex (P.t cl) ep.e N) : F) *
      (if s.1 = 0 then (0 : F) else rmThetaLift (P.t cl) ep.e N s.1) ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  have := finite_rmLevelIndex (P.t cl) ep.he hN
  by_cases hs0 : s.1 = 0
  · simp only [hs0, ↓reduceIte, mul_zero]; exact FractionalIdeal.zero_mem _
  · simp only [hs0, ↓reduceIte]
    let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
    let u0 := rmThetaLift (P.t cl) ep.e N s.1
    let u1 := if s.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N s.2
    have hu0 : u0 ∈ rmDualIdeal0 (P.t cl) ep.e N := rmThetaLift_mem (P.t cl) ep.e N s.1
    have hu1 : u1 ∈ rmDualIdeal1 ep.e N := by
      by_cases h2 : s.2 = 0 <;> simp [u1, h2]
      exact (Quotient.out s.2 : rmDualIdeal1 ep.e N).2
    obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice (P.t cl) ep.he hN τ₀
      ((mem_rmDualLattice_periodMap_iff (P.t cl) (ne_zero_of_isTotallyPositive ep.he.2.1) hN τ₀
        ![u0, u1]).mpr ⟨hu0, hu1⟩)
    have hy0 := congrFun (rmPeriodMap_injective τ₀ (a₁ := y)
      (a₂ := Nat.card (RMLevelIndex (P.t cl) ep.e N) • ![u0, u1]) (by rw [hy_eq, map_nsmul])) 0
    simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.cons_val_zero] at hy0
    exact hy0 ▸ (mem_polarizationLattice.mp hy).1

theorem rmSepThetaBaseQSeries_mem_formalRingQ0 (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep)
    {R : Type*} [CommRing R] {ζ_sep : Rˣ} (hζ : ζ_sep ^ extSepPhaseOrder ep = 1) :
    rmSepThetaBaseQSeries ep c ζ_sep ∈
      FormalRingQ0 (rmSepQLattice ep) (rmExtCuspUnitSubgroup ep)
        (rmExtCuspUnitSubgroup_le_totPos ep) R := by
  rintro ⟨_, ⟨v, hv, rfl⟩⟩; ext ν
  let M_base := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1))
  let M_cut := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1)))
  let M_sep := extSepPhaseOrder ep
  let a := rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c
  let b := rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c
  have hrb : ep.r * ep.r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero ep.hr.pos.ne' ep.hr.pos.ne') one_ne_zero
  have hrc : ep.r ^ ep.i * (ep.r * ep.r * 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ ep.hr.pos.ne') hrb
  have ha_int : ((M_base * M_cut : ℕ) : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    let x_lift : F := if c.2.1 = 0 then 0 else rmThetaLift (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1)) c.2.1
    let y_lift : F := if c.1.1 = 0 then 0 else rmThetaLift (P.t cl) ep.e (ep.r * ep.r * 1) c.1.1
    have h1 : (M_base : F) * y_lift ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := rmLevelThetaLift_int_mem_one hrb ep c.1
    have h2 : (M_cut : F) * x_lift ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := rmLevelThetaLift_int_mem_one hrc ep c.2
    have hm : ((M_base * M_cut : ℕ) : F) * a =
        (ep.r : 𝓞 F) • ((M_base : 𝓞 F) • ((M_cut : F) * x_lift) +
          (M_cut : 𝓞 F) • ((M_base : F) * y_lift)) := by
      simp only [a, rmLevelAbChar0, x_lift, y_lift, Algebra.smul_def, map_natCast]
      push_cast [M_base, M_cut]; ring
    rw [hm]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h2)
      (Submodule.smul_mem _ _ h1))
  obtain ⟨c₀, hc₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha_int
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
  let K_rem : ℕ := 4 * ep.r' * Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
    Nat.card (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) * extEvenPhaseOrder ep
  have hvF : ((v : 𝓞 F) : F) - 1 = (K_rem : F) * (M_sep : F) * ((M_base * M_cut : ℕ) : F) * (w : F) := by
    have := congrArg (algebraMap (𝓞 F) F) hw
    simp only [map_sub, map_one, map_mul, map_natCast] at this
    rw [this]; dsimp only [K_rem, M_sep, M_base, M_cut]; push_cast; ring
  let d₀ : 𝓞 F := (K_rem : 𝓞 F) * (M_sep : 𝓞 F) * w * c₀
  have hd₀ : ((v : F) - 1) * a = (d₀ : F) := by
    rw [hvF]; simp only [d₀, map_mul, map_natCast]; linear_combination (K_rem : F) * (M_sep : F) * (w : F) * hc₀.symm
  let φ : 𝓞 F → 𝓞 F := fun x ↦ (v : 𝓞 F) * x + d₀
  let ψ : 𝓞 F → 𝓞 F := fun x ↦ ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (x - d₀)
  let u := powMonoidHom 2 v
  have hφψ (x) : φ (ψ x) = x := by
    dsimp [φ, ψ]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]
  have hψφ (x) : ψ (φ x) = x := by
    dsimp [φ, ψ]; rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hq (x : 𝓞 F) : rmSepQuadExp ep c (φ x) = ((u : 𝓞 F) : F) * rmSepQuadExp ep c x := by
    have hsh : ((φ x : 𝓞 F) : F) + a = (v : F) * ((x : F) + a) := by
      simp only [φ, map_add, map_mul]; linear_combination -hd₀
    dsimp only [rmSepQuadExp, a, u]
    rw [hsh]; simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]; ring
  have hinv_u (y : F) : ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : F) * y) = y := by
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  have hu_inv (y : F) : ((u⁻¹ : (𝓞 F)ˣ) : F) * (((u : 𝓞 F) : F) * y) = y := by
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  refine Finset.sum_bij (fun x _ ↦ φ x)
    (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (by
      change rmSepQuadExp ep c (φ x) = ν.1
      rw [hq x, (Set.Finite.mem_toFinset _).mp hx]; exact hinv_u ν.1))
    (fun x₁ _ x₂ _ h ↦ hψφ x₁ ▸ hψφ x₂ ▸ congrArg ψ h)
    (fun y hy ↦ ⟨ψ y, (Set.Finite.mem_toFinset _).mpr (by
      have h1 := hq (ψ y); rw [hφψ] at h1
      change rmSepQuadExp ep c (ψ y) = _
      rw [← hu_inv (rmSepQuadExp ep c (ψ y)), ← h1, (Set.Finite.mem_toFinset _).mp hy]
      rfl), hφψ y⟩)
    fun x _ ↦ ?_
  have hb_dual := (rmLevelAbChar_scaled_mem ep c).2
  have hdiff_F : ((φ x : 𝓞 F) : F) - (x : F) = (M_sep : F) *
      (((K_rem : 𝓞 F) * w * (((M_base * M_cut : ℕ) : 𝓞 F) * x + c₀) : 𝓞 F)) := by
    simp only [φ, d₀, map_add, map_mul, map_natCast]
    have hvF' : ((v : 𝓞 F) : F) - 1 = (K_rem : F) * (M_sep : F) * ((M_base * M_cut : ℕ) : F) * (w : F) := hvF
    have hmc : ((M_base * M_cut : ℕ) : F) = (M_base : F) * (M_cut : F) := Nat.cast_mul _ _
    rw [hmc] at hvF'
    rw [hmc]
    linear_combination (x : F) * hvF'
  let z₀ : 𝓞 F := (K_rem : 𝓞 F) * w * (((M_base * M_cut : ℕ) : 𝓞 F) * x + c₀)
  have hzd : (M_sep : F) * ep.e * (z₀ : F) * b ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (M_sep : F) * ep.e * (z₀ : F) * b =
        ((2 * (ep.r' : 𝓞 F) * (polDegree (P.t cl) ep.e : 𝓞 F) * z₀ : 𝓞 F)) •
          (((2 * ep.r' : F) * ep.e) * b) by
      simp only [M_sep, extSepPhaseOrder, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
      push_cast; ring]
    exact Submodule.smul_mem _ _ hb_dual
  have hsub : rmSepPhaseInt ep c (φ x) - rmSepPhaseInt ep c x =
      (M_sep : ℤ) * (Algebra.trace ℚ F ((M_sep : F) * ep.e * (z₀ : F) * b)).num := by
    rw [← @Int.cast_inj ℚ]; dsimp only [rmSepPhaseInt]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [sep_trace_int_eq_num (trace_sep_phase_mem_dual ep c (φ x)),
      sep_trace_int_eq_num (trace_sep_phase_mem_dual ep c x),
      sep_trace_int_eq_num hzd, ← map_sub]
    have hexp : (M_sep : F) * ep.e * ((φ x : F) + a) * b - (M_sep : F) * ep.e * ((x : F) + a) * b =
        (M_sep : ℚ) • ((M_sep : F) * ep.e * (z₀ : F) * b) := by
      rw [Rat.smul_def, Rat.cast_natCast]
      have hsub1 : (M_sep : F) * ep.e * ((φ x : F) + a) * b - (M_sep : F) * ep.e * ((x : F) + a) * b =
          (M_sep : F) * ep.e * (((φ x : 𝓞 F) : F) - (x : F)) * b := by ring
      rw [hsub1, hdiff_F]; dsimp only [z₀]; ring
    rw [hexp, map_smul, smul_eq_mul]
  have hint : rmSepPhaseInt ep c (φ x) = rmSepPhaseInt ep c x +
      (M_sep : ℤ) * (Algebra.trace ℚ F ((M_sep : F) * ep.e * (z₀ : F) * b)).num := by
    linear_combination hsub
  exact congrArg Units.val (by
    rw [hint, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one])

theorem hasSum_rmSepThetaAb_eq_qSeries (ep : ExtParams P 𝔫 cl) (c : ExtLevelPair ep) :
    IsConvergentQSeries (rmSepThetaBaseQSeries ep c (zetaSepComplex ep))
      (rmLevelAbFun (P.t cl) ep.e 1 ep.r ep.i c) := fun τ' ↦ by
  classical
  let a := rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c
  let b := rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c
  let z1 : RMComplexSpace F := fun w ↦ (realEmb w b : ℂ)
  have hsum0 : HasSum (fun x : 𝓞 F ↦ rmThetaTerm ep.e 1 τ' a z1 x) (rmThetaAb ep.e 1 a b τ') :=
    (summable_rmThetaTerm ep.he.2.1 one_ne_zero τ' a z1).hasSum
  have hterm (x : 𝓞 F) : rmThetaTerm ep.e 1 τ' a z1 x =
      ((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) * eF (rmSepQuadExp ep c x) τ' := by
    have hph : Complex.exp (2 * Real.pi * Complex.I *
        ∑ w : InfinitePlace F, (realEmb w (ep.e * ((x : F) + a) * b) : ℂ)) =
        ((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaSepComplex, Units.val_mk0, ← Complex.exp_intCast_mul]
      congr 1
      have hM0 : (extSepPhaseOrder ep : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (extSepPhaseOrder_ne_zero ep)
      have hq : ((rmSepPhaseInt ep c x : ℤ) : ℚ) =
          (extSepPhaseOrder ep : ℚ) * Algebra.trace ℚ F (ep.e * ((x : F) + a) * b) := by
        dsimp only [rmSepPhaseInt]
        rw [sep_trace_int_eq_num (trace_sep_phase_mem_dual ep c x)]
        rw [show (extSepPhaseOrder ep : F) * ep.e * ((x : F) + a) * b =
            (extSepPhaseOrder ep : ℚ) • (ep.e * ((x : F) + a) * b) by
          rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
      have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq
      push_cast at hc
      rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum] at hc
      rw [hc]; field_simp [hM0]
    rw [← hph, rmThetaTerm, eF, ← Complex.exp_add]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [rmSepQuadExp, a, z1, map_mul, map_add, map_pow, map_div₀, map_one, map_ofNat]
    push_cast; ring
  have hnorm : Summable (fun x : 𝓞 F ↦
      ‖((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) * eF (rmSepQuadExp ep c x) τ'‖) :=
    ((summable_rmThetaTerm ep.he.2.1 (n := 1) one_ne_zero τ' a z1).norm).congr fun x ↦ by rw [hterm x]
  let proj : 𝓞 F → PosSupport (rmSepQLattice ep) :=
    fun x ↦ ⟨rmSepQuadExp ep c x, rmSepQuadExp_mem_posSupport ep c x⟩
  have hfib_sum (ν : PosSupport (rmSepQLattice ep)) {β : Type} [AddCommMonoid β]
      [TopologicalSpace β] (g : 𝓞 F → β) :
      HasSum (fun y : {x // proj x = ν} ↦ g y.1)
        (∑ x ∈ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset, g x) := by
    have : Finite {x // proj x = ν} :=
      ((finite_rmSepQuadExp_fiber ep c ν.1).subset (t := {x | proj x = ν})
        fun x hx ↦ congrArg Subtype.val hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _
    let e_f : {x // proj x = ν} ≃ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← (Fintype.sum_equiv e_f (fun y ↦ g y.1) (fun x ↦ g x.1) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort _ g)]
    exact hasSum_fintype _
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm.hasSum).sigma fun ν ↦
        hfib_sum ν (fun x ↦ ‖((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) *
          eF (rmSepQuadExp ep c x) τ'‖)).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr
      (hsum0.congr_fun fun x ↦ (hterm x).symm)).sigma fun ν ↦ ?_⟩
  · have hsum : ∑ x ∈ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset,
        ‖((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) * eF (rmSepQuadExp ep c x) τ'‖ =
        ∑ x ∈ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset,
          ‖((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) * eF ν.1 τ'‖ :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
    have hnorm_sum : ‖(rmSepThetaBaseQSeries ep c (zetaSepComplex ep)).coeff ν * eF ν.1 τ'‖ ≤
        ∑ x ∈ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset,
          ‖((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) * eF ν.1 τ'‖ := by
      dsimp only [rmSepThetaBaseQSeries]; rw [Finset.sum_mul]; exact norm_sum_le _ _
    exact hsum ▸ hnorm_sum
  · have hsum : ∑ x ∈ (finite_rmSepQuadExp_fiber ep c ν.1).toFinset,
        ((zetaSepComplex ep ^ rmSepPhaseInt ep c x : ℂˣ) : ℂ) * eF (rmSepQuadExp ep c x) τ' =
        (rmSepThetaBaseQSeries ep c (zetaSepComplex ep)).coeff ν * eF ν.1 τ' := by
      dsimp only [rmSepThetaBaseQSeries]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
    rw [← hsum]; exact hfib_sum ν _

end SepQSeries

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
