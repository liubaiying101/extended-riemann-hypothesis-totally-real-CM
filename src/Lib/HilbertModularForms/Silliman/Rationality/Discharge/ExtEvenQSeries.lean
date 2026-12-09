module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDedekindQNormal
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Formal `q`-Series of Extended Level-`N₂` Theta-Nulls

Defines `rmEvenQuadExp`, `rmEvenPhaseInt`, `rmEvenThetaBaseQSeries`, and proves
`rmEvenThetaBaseQSeries_mem_formalRingQ0` (under `rmExtCuspUnitSubgroup ep`) and exact
convergence to `rmThetaAb ep.e 4 u0 u1` on `ℍ^F` (`hasSum_rmThetaAb_eq_qSeries`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section EvenQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Quadratic `q`-exponent `2 * e * (x + u₀(s))^2` of `rmThetaAb e 4 u₀ u₁`. -/
def rmEvenQuadExp (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (x : 𝓞 F) : F :=
  2 * ep.e * ((x : F) + rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) ^ 2

private lemma rmLevelU0_mem_even (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      rmDualIdeal0 (P.t cl) ep.e (extEvenLevel F 𝔫) := by
  by_cases h : s.1 = 0 <;> simp [rmLevelU0, h, rmThetaLift_mem]

private lemma rmLevelU1_mem_even (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      rmDualIdeal1 ep.e (extEvenLevel F 𝔫) := by
  by_cases h : s.2 = 0 <;> simp [rmLevelU1, h]
  exact (Quotient.out s.2 : rmDualIdeal1 ep.e (extEvenLevel F 𝔫)).2

theorem rmEvenQuadExp_mem_posSupport (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (x : 𝓞 F) :
    rmEvenQuadExp ep s x ∈ (rmEvenQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ∧
      (rmEvenQuadExp ep s x = 0 ∨ NumberField.IsTotallyPositive (rmEvenQuadExp ep s x)) := by
  let N2 := extEvenLevel F 𝔫
  have hN2 : N2 ≠ 0 := extEvenLevel_ne_zero F 𝔫
  have hN2F : (N2 : F) ≠ 0 := Nat.cast_ne_zero.mpr hN2
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  let u0 := rmLevelU0 (P.t cl) ep.e N2 s
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N2 : F) * ep.e) ⊔ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have hxJ : ((N2 : F) * ep.e) * (x : F) ∈ J := (le_sup_left : _ ≤ J) <| by
    rw [show ((N2 : F) * ep.e) * (x : F) = x • ((N2 : F) * ep.e) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ x (FractionalIdeal.mem_spanSingleton_self _ _)
  have huJ : ((N2 : F) * ep.e) * u0 ∈ J := (le_sup_right : _ ≤ J) <| by
    have h := rmLevelU0_mem_even ep s
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hy⟩ := h
    dsimp only [u0, N2]
    rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
  have hsumJ : ((N2 : F) * ep.e) * ((x : F) + u0) ∈ J := by
    rw [mul_add]; exact Submodule.add_mem _ hxJ huJ
  have hinv : (((N2 ^ 2 : ℕ) : F) * ep.e)⁻¹ ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ (((N2 ^ 2 : ℕ) : F) * ep.e))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem : rmEvenQuadExp ep s x ∈ (rmEvenQLattice ep : FractionalIdeal (𝓞 F)⁰ F) := by
    have hsq : (((N2 : F) * ep.e) * ((x : F) + u0)) ^ 2 ∈ J ^ 2 := by
      have hm := FractionalIdeal.mul_mem_mul hsumJ hsumJ
      rwa [← sq, ← sq] at hm
    have h2sq : (2 : 𝓞 F) • (((N2 : F) * ep.e) * ((x : F) + u0)) ^ 2 ∈ J ^ 2 :=
      Submodule.smul_mem _ (2 : 𝓞 F) hsq
    have heq : rmEvenQuadExp ep s x =
        (((N2 ^ 2 : ℕ) : F) * ep.e)⁻¹ *
          ((2 : 𝓞 F) • (((N2 : F) * ep.e) * ((x : F) + u0)) ^ 2) := by
      simp only [rmEvenQuadExp, u0, Algebra.smul_def, map_ofNat]
      push_cast; field_simp [hN2F, he0]; ring
    rw [heq]; exact FractionalIdeal.mul_mem_mul hinv h2sq
  refine ⟨hmem, ?_⟩
  by_cases hxa : (x : F) + u0 = 0
  · exact Or.inl (by simp [rmEvenQuadExp, show (x : F) + rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s = 0 from hxa])
  · exact Or.inr (((by simpa using NumberField.isTotallyPositive_ratCast (K := F) (by norm_num : (0 : ℚ) < 2) :
        NumberField.IsTotallyPositive (2 : F)).mul
      ep.he.2.1).mul (NumberField.isTotallyPositive_sq hxa))

theorem finite_rmEvenQuadExp_fiber (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (ν : F) :
    {x : 𝓞 F | rmEvenQuadExp ep s x = ν}.Finite := by
  by_cases hne : ({x : 𝓞 F | rmEvenQuadExp ep s x = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hc : 2 * ep.e ≠ 0 := mul_ne_zero two_ne_zero (ne_zero_of_isTotallyPositive ep.he.2.1)
    let u0 := rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s
    have hsub : {x : 𝓞 F | rmEvenQuadExp ep s x = ν} ⊆
        (Subtype.val ⁻¹' ({(x₀ : F), -(x₀ : F) - 2 * u0} : Set F)) := fun x hx ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (hx.trans hx₀.symm)) with h | h
      · exact Or.inl (show (x : F) = (x₀ : F) by linear_combination h)
      · exact Or.inr (Set.mem_singleton_iff.mpr (show (x : F) = -(x₀ : F) - 2 * u0 by
          linear_combination h))
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma trace_even_phase_mem_dual (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (x : 𝓞 F) :
    4 * (extEvenPhaseOrder ep : F) * ep.e *
        ((x : F) + rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) *
        rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  let N2 := extEvenLevel F 𝔫
  have hN2F : (N2 : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hu1_dual : ((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 s ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU1_mem_even ep s
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
  have hu0_P : ((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 s ∈
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU0_mem_even ep s
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
  have hx_term : 4 * (extEvenPhaseOrder ep : F) * ep.e * (x : F) *
      rmLevelU1 (P.t cl) ep.e N2 s ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show 4 * (extEvenPhaseOrder ep : F) * ep.e * (x : F) * rmLevelU1 (P.t cl) ep.e N2 s =
        ((4 * (N2 : 𝓞 F) * (polDegree (P.t cl) ep.e : 𝓞 F) * x : 𝓞 F)) •
          (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 s) by
      simp only [extEvenPhaseOrder, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
      push_cast; ring]
    exact Submodule.smul_mem _ _ hu1_dual
  have hu0_term : 4 * (extEvenPhaseOrder ep : F) * ep.e *
      rmLevelU0 (P.t cl) ep.e N2 s * rmLevelU1 (P.t cl) ep.e N2 s ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 s) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
        (FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹))
          hu0_P)
    have hmul := FractionalIdeal.mul_mem_mul h1 hu1_dual
    rw [one_mul] at hmul
    have hsm : (4 : 𝓞 F) • ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 s) *
        (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 s)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      Submodule.smul_mem _ (4 : 𝓞 F) hmul
    rwa [Algebra.smul_def, show (algebraMap (𝓞 F) F (4 : 𝓞 F)) = 4 from map_ofNat _ 4,
      show 4 * ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 s) *
        (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 s)) =
        4 * (extEvenPhaseOrder ep : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s *
        rmLevelU1 (P.t cl) ep.e N2 s by
      dsimp only [extEvenPhaseOrder, N2]; push_cast; field_simp [hN2F, he0]] at hsm
  rw [mul_add, add_mul]
  exact Submodule.add_mem _ hx_term hu0_term

/-- Root-of-unity phase exponent for `ζ_{M_ev}` in `rmThetaAb ep.e 4 u₀ u₁`. -/
def rmEvenPhaseInt (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (x : 𝓞 F) : ℤ :=
  (Algebra.trace ℚ F (4 * (extEvenPhaseOrder ep : F) * ep.e *
    ((x : F) + rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) *
    rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s)).num

/-- Formal `q`-series of `rmThetaAb ep.e 4 u₀ u₁` over any `R` with `ζ_ev : Rˣ`. -/
def rmEvenThetaBaseQSeries (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) {R : Type*} [CommRing R] (ζ_ev : Rˣ) :
    FormalQSeries F (rmEvenQLattice ep) R where
  coeff ν := ∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset,
    ((ζ_ev ^ rmEvenPhaseInt ep s x : Rˣ) : R)

/-- Primitive complex `M_ev`-th root of unity `exp(2πi / extEvenPhaseOrder ep)`. -/
def zetaEvenComplex (ep : ExtParams P 𝔫 cl) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (extEvenPhaseOrder ep : ℂ)))
    (Complex.exp_ne_zero _)

theorem rmEvenThetaBaseQSeries_map (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ_ev : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmEvenThetaBaseQSeries ep s ζ_ev) =
      rmEvenThetaBaseQSeries ep s (Units.map φ.toMonoidHom ζ_ev) := by
  ext ν; change φ (∑ x ∈ _, _) = ∑ x ∈ _, _; rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : ∀ u : Rˣ, φ (u : R) = ((Units.map φ.toMonoidHom u : Sˣ) : S) := fun _ ↦ rfl
  rw [h, map_zpow]

omit [NumberField.IsTotallyReal F] in
private lemma even_trace_int_eq_num {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F x).num : ℚ) = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  have hk' : (k : ℚ) = Algebra.trace ℚ F x := by simpa [Algebra.traceForm_apply] using hk
  rw [← hk', Rat.num_intCast]

theorem rmEvenThetaBaseQSeries_mem_formalRingQ0 (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) {R : Type*} [CommRing R] {ζ_ev : Rˣ}
    (hζ : ζ_ev ^ extEvenPhaseOrder ep = 1) :
    rmEvenThetaBaseQSeries ep s ζ_ev ∈
      FormalRingQ0 (rmEvenQLattice ep) (rmExtCuspUnitSubgroup ep)
        (rmExtCuspUnitSubgroup_le_totPos ep) R := by
  rintro ⟨_, ⟨v, hv, rfl⟩⟩; ext ν
  let N2 := extEvenLevel F 𝔫; let M_K := Nat.card (RMLevelIndex (P.t cl) ep.e N2)
  let M_aug := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)); let M_ev := extEvenPhaseOrder ep
  let u0 := rmLevelU0 (P.t cl) ep.e N2 s; let u1 := rmLevelU1 (P.t cl) ep.e N2 s
  have hu0_int : (M_K : F) * u0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    by_cases hs0 : s.1 = 0
    · simp [u0, rmLevelU0, hs0, FractionalIdeal.zero_mem]
    · let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
      obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice (P.t cl) ep.he (extEvenLevel_ne_zero F 𝔫) τ₀
        ((mem_rmDualLattice_periodMap_iff (P.t cl) (ne_zero_of_isTotallyPositive ep.he.2.1) (extEvenLevel_ne_zero F 𝔫) τ₀ ![u0, u1]).mpr ⟨rmLevelU0_mem_even ep s, rmLevelU1_mem_even ep s⟩)
      have hy0 := congrFun (rmPeriodMap_injective τ₀ (a₁ := y) (a₂ := M_K • ![u0, u1]) (by rw [hy_eq, map_nsmul])) 0
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.cons_val_zero] at hy0; exact hy0 ▸ (mem_polarizationLattice.mp hy).1
  obtain ⟨c₀, hc₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu0_int
  obtain ⟨w_raw, hw_raw⟩ := Ideal.mem_span_singleton.mp hv
  let w : 𝓞 F := ((Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1)) *
    Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1))) *
    extSepPhaseOrder ep : ℕ) : 𝓞 F) * w_raw
  have hw : (v : 𝓞 F) - 1 =
      ((4 * ep.r' * Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
        Nat.card (RMLevelIndex (P.t cl) ep.e N2) * extEvenPhaseOrder ep : ℕ) : 𝓞 F) * w := by
    rw [hw_raw]; dsimp only [w, N2]; push_cast; ring
  let K_rem : ℕ := 4 * ep.r' * M_aug * M_ev
  have hvF : ((v : 𝓞 F) : F) - 1 = (K_rem : F) * (M_K : F) * (w : F) := by
    have := congrArg (algebraMap (𝓞 F) F) hw
    simp only [map_sub, map_one, map_mul, map_natCast] at this
    rw [this]; dsimp only [K_rem, M_K, M_aug, M_ev, N2]; push_cast; ring
  let d₀ : 𝓞 F := (K_rem : 𝓞 F) * w * c₀
  have hd₀ : ((v : F) - 1) * u0 = (d₀ : F) := by
    rw [hvF]; simp only [d₀, map_mul, map_natCast]; linear_combination (K_rem : F) * (w : F) * hc₀.symm
  let φ : 𝓞 F → 𝓞 F := fun x ↦ (v : 𝓞 F) * x + d₀
  let ψ : 𝓞 F → 𝓞 F := fun x ↦ ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (x - d₀)
  let u := powMonoidHom 2 v
  have hφψ (x) : φ (ψ x) = x := by
    dsimp [φ, ψ]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]
  have hψφ (x) : ψ (φ x) = x := by
    dsimp [φ, ψ]; rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hq (x : 𝓞 F) : rmEvenQuadExp ep s (φ x) = ((u : 𝓞 F) : F) * rmEvenQuadExp ep s x := by
    have hsh : ((φ x : 𝓞 F) : F) + u0 = (v : F) * ((x : F) + u0) := by
      simp only [φ, map_add, map_mul]; linear_combination -hd₀
    dsimp only [rmEvenQuadExp, u0, u]
    rw [hsh]; simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]; ring
  have hinv_u (y : F) : ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : F) * y) = y := by
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  have hu_inv (y : F) : ((u⁻¹ : (𝓞 F)ˣ) : F) * (((u : 𝓞 F) : F) * y) = y := by
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  refine Finset.sum_bij (fun x _ ↦ φ x)
    (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (by
      change rmEvenQuadExp ep s (φ x) = ν.1
      rw [hq x, (Set.Finite.mem_toFinset _).mp hx]
      exact hinv_u ν.1))
    (fun x₁ _ x₂ _ h ↦ hψφ x₁ ▸ hψφ x₂ ▸ congrArg ψ h)
    (fun y hy ↦ ⟨ψ y, (Set.Finite.mem_toFinset _).mpr (by
      have h1 := hq (ψ y); rw [hφψ] at h1
      change rmEvenQuadExp ep s (ψ y) = _
      rw [← hu_inv (rmEvenQuadExp ep s (ψ y)), ← h1, (Set.Finite.mem_toFinset _).mp hy]
      rfl), hφψ y⟩)
    fun x _ ↦ ?_
  have hN2F : (N2 : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hu1_dual : ((N2 : F) * ep.e) * u1 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU1_mem_even ep s
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hy⟩ := h
    dsimp only [u1, N2]; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
  have hdiff_F : ((φ x : 𝓞 F) : F) - (x : F) = (M_ev : F) *
      (((4 * ep.r' * M_aug : ℕ) : 𝓞 F) * w * ((M_K : 𝓞 F) * x + c₀) : 𝓞 F) := by
    have hvF' : ((v : 𝓞 F) : F) - 1 =
        (4 : F) * (ep.r' : F) * (M_aug : F) * (M_ev : F) * (M_K : F) * (w : F) := by
      rw [hvF]; dsimp only [K_rem]; push_cast; ring
    simp only [φ, d₀, map_add, map_mul, map_natCast]
    dsimp only [K_rem]
    push_cast
    linear_combination (x : F) * hvF'
  let z₀ : 𝓞 F := ((4 * ep.r' * M_aug : ℕ) : 𝓞 F) * w * ((M_K : 𝓞 F) * x + c₀)
  have hzd : 4 * (M_ev : F) * ep.e * (z₀ : F) * u1 ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show 4 * (M_ev : F) * ep.e * (z₀ : F) * u1 =
        (4 * (N2 : 𝓞 F) * (polDegree (P.t cl) ep.e : 𝓞 F) * z₀ : 𝓞 F) •
          (((N2 : F) * ep.e) * u1) by
      simp only [M_ev, extEvenPhaseOrder, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
      push_cast [N2]; ring]
    exact Submodule.smul_mem _ _ hu1_dual
  have hsub : rmEvenPhaseInt ep s (φ x) - rmEvenPhaseInt ep s x =
      (M_ev : ℤ) * (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (z₀ : F) * u1)).num := by
    rw [← @Int.cast_inj ℚ]; dsimp only [rmEvenPhaseInt]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [even_trace_int_eq_num (trace_even_phase_mem_dual ep s (φ x)),
      even_trace_int_eq_num (trace_even_phase_mem_dual ep s x),
      even_trace_int_eq_num hzd, ← map_sub]
    have hexp : 4 * (M_ev : F) * ep.e * ((φ x : F) + u0) * u1 -
        4 * (M_ev : F) * ep.e * ((x : F) + u0) * u1 =
        (M_ev : ℚ) • (4 * (M_ev : F) * ep.e * (z₀ : F) * u1) := by
      rw [Rat.smul_def, Rat.cast_natCast]
      have hsub1 : (4 * (M_ev : F) * ep.e * ((φ x : F) + u0) * u1 -
          4 * (M_ev : F) * ep.e * ((x : F) + u0) * u1) =
          4 * (M_ev : F) * ep.e * (((φ x : 𝓞 F) : F) - (x : F)) * u1 := by ring
      rw [hsub1, hdiff_F]; dsimp only [z₀]; ring
    rw [hexp, map_smul, smul_eq_mul]
  have hint : rmEvenPhaseInt ep s (φ x) = rmEvenPhaseInt ep s x +
      (M_ev : ℤ) * (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (z₀ : F) * u1)).num := by
    linear_combination hsub
  exact congrArg Units.val (by
    rw [hint, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one])

theorem hasSum_rmThetaAb_eq_qSeries (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    IsConvergentQSeries (rmEvenThetaBaseQSeries ep s (zetaEvenComplex ep))
      (fun τ' ↦ rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ') := fun τ' ↦ by
  classical
  let u0 := rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s
  let u1 := rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s
  let z1 : RMComplexSpace F := fun w ↦ (realEmb w u1 : ℂ)
  have hsum0 : HasSum (fun x : 𝓞 F ↦ rmThetaTerm ep.e 4 τ' u0 z1 x) (rmThetaAb ep.e 4 u0 u1 τ') :=
    (summable_rmThetaTerm ep.he.2.1 (by norm_num) τ' u0 z1).hasSum
  have hterm (x : 𝓞 F) : rmThetaTerm ep.e 4 τ' u0 z1 x =
      ((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) * eF (rmEvenQuadExp ep s x) τ' := by
    have hph : Complex.exp (2 * Real.pi * Complex.I *
        ∑ w : InfinitePlace F, (realEmb w (4 * ep.e * ((x : F) + u0) * u1) : ℂ)) =
        ((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) := by
      simp only [Units.val_zpow_eq_zpow_val, zetaEvenComplex, Units.val_mk0, ← Complex.exp_intCast_mul]
      congr 1
      have hM0 : (extEvenPhaseOrder ep : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (extEvenPhaseOrder_ne_zero ep)
      have hq : ((rmEvenPhaseInt ep s x : ℤ) : ℚ) =
          (extEvenPhaseOrder ep : ℚ) * Algebra.trace ℚ F (4 * ep.e * ((x : F) + u0) * u1) := by
        dsimp only [rmEvenPhaseInt]
        rw [even_trace_int_eq_num (trace_even_phase_mem_dual ep s x)]
        rw [show 4 * (extEvenPhaseOrder ep : F) * ep.e * ((x : F) + u0) * u1 =
            (extEvenPhaseOrder ep : ℚ) • (4 * ep.e * ((x : F) + u0) * u1) by
          rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
      have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq
      push_cast at hc
      rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum] at hc
      rw [hc]; field_simp [hM0]
    rw [← hph, rmThetaTerm, eF, ← Complex.exp_add]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [rmEvenQuadExp, u0, z1, map_mul, map_add, map_pow, map_ofNat]; push_cast; ring
  have hnorm : Summable (fun x : 𝓞 F ↦
      ‖((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) * eF (rmEvenQuadExp ep s x) τ'‖) :=
    ((summable_rmThetaTerm ep.he.2.1 (n := 4) (by norm_num) τ' u0 z1).norm).congr fun x ↦ by rw [hterm x]
  let proj : 𝓞 F → PosSupport (rmEvenQLattice ep) :=
    fun x ↦ ⟨rmEvenQuadExp ep s x, rmEvenQuadExp_mem_posSupport ep s x⟩
  have hfib_sum (ν : PosSupport (rmEvenQLattice ep)) {β : Type} [AddCommMonoid β]
      [TopologicalSpace β] (g : 𝓞 F → β) :
      HasSum (fun y : {x // proj x = ν} ↦ g y.1)
        (∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset, g x) := by
    have : Finite {x // proj x = ν} :=
      ((finite_rmEvenQuadExp_fiber ep s ν.1).subset (t := {x | proj x = ν})
        fun x hx ↦ congrArg Subtype.val hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _
    let e_f : {x // proj x = ν} ≃ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset :=
      ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
       fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← (Fintype.sum_equiv e_f (fun y ↦ g y.1) (fun x ↦ g x.1) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort _ g)]
    exact hasSum_fintype _
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm.hasSum).sigma fun ν ↦
        hfib_sum ν (fun x ↦ ‖((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) *
          eF (rmEvenQuadExp ep s x) τ'‖)).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr
      (hsum0.congr_fun fun x ↦ (hterm x).symm)).sigma fun ν ↦ ?_⟩
  · have hsum : ∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset,
        ‖((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) * eF (rmEvenQuadExp ep s x) τ'‖ =
        ∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset,
          ‖((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) * eF ν.1 τ'‖ :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
    have hnorm_sum : ‖(rmEvenThetaBaseQSeries ep s (zetaEvenComplex ep)).coeff ν * eF ν.1 τ'‖ ≤
        ∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset,
          ‖((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) * eF ν.1 τ'‖ := by
      dsimp only [rmEvenThetaBaseQSeries]; rw [Finset.sum_mul]; exact norm_sum_le _ _
    exact hsum ▸ hnorm_sum
  · have hsum : ∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset,
        ((zetaEvenComplex ep ^ rmEvenPhaseInt ep s x : ℂˣ) : ℂ) * eF (rmEvenQuadExp ep s x) τ' =
        (rmEvenThetaBaseQSeries ep s (zetaEvenComplex ep)).coeff ν * eF ν.1 τ' := by
      dsimp only [rmEvenThetaBaseQSeries]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
    rw [← hsum]; exact hfib_sum ν _

end EvenQSeries

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
