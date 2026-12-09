module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalLat
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
public import Mathlib.RingTheory.AdicCompletion.RingHom
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivision
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `MvPowerSeries` Lift into Adically Complete Rings & Integrality Corollary (`M2a`)

For ANY commutative ring `A` complete with respect to an ideal `J` (`[IsAdicComplete J A]`),
any base map `cA : O →+* A`, and any `x : Fin K → A` with `∀ j, x j ∈ J`, constructs the
ring homomorphism
`adicCompleteMvPowerSeriesHom J cA x : MvPowerSeries (Fin K) O →+* A`
sending `C r ↦ cA r` and `X j ↦ x j`.

Combined with `isIntegral_of_normDivisionSystem`, this immediately gives
`isIntegral_of_normDivisionSystem_of_isAdicComplete`: to prove `ψ.IsIntegral` for a map
`ψ : A →+* FormalRingQ0Lat ... O` from a `J`-adically complete ring `A`, it suffices to lift
each `S.y j` to an element `x j ∈ J`!
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section AdicCompleteEval

variable {O A : Type*} [CommRing O] [CommRing A]

private lemma monomPow_mem_pow_ideal (J : Ideal A) {K : ℕ} {x : Fin K → A}
    (hx : ∀ j, x j ∈ J) (α : Fin K →₀ ℕ) :
    monomPow x α ∈ J ^ (expDeg α) := by
  induction α using Finsupp.induction with
  | zero => rw [monomPow_zero, expDeg_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | single_add j n α _ _ ih =>
    rw [monomPow_add, monomPow_single, expDeg_add, expDeg_single, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx j) n) ih

private lemma mk_monomPow_eq_zero_of_le (J : Ideal A) {K : ℕ} {x : Fin K → A}
    (hx : ∀ j, x j ∈ J) {n : ℕ} {α : Fin K →₀ ℕ} (hα : n ≤ expDeg α) :
    Ideal.Quotient.mk (J ^ n) (monomPow x α) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_le_pow_right hα (monomPow_mem_pow_ideal J hx α)

def evalModPow (J : Ideal A) (cA : O →+* A) {K : ℕ} (x : Fin K → A)
    (hx : ∀ j, x j ∈ J) (n : ℕ) : MvPowerSeries (Fin K) O →+* A ⧸ J ^ n where
  toFun P := ∑ α ∈ boundedExps K n,
    Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff α P)) *
      Ideal.Quotient.mk (J ^ n) (monomPow x α)
  map_zero' := by simp
  map_one' := by
    rw [Finset.sum_eq_single (0 : Fin K →₀ ℕ)]
    · rw [MvPowerSeries.coeff_zero_one, map_one, map_one, monomPow_zero, map_one, mul_one]
    · intro α _ hα0
      rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hα0, map_zero, map_zero,
        zero_mul]
    · intro hnot; exact absurd (mem_boundedExps.mpr (by rw [expDeg_zero]; exact Nat.zero_le _)) hnot
  map_add' P Q := by
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
  map_mul' P Q := by
    simp_rw [Finset.sum_mul_sum]
    have hrhs : ∑ α ∈ boundedExps K n, ∑ β ∈ boundedExps K n,
        Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff α P)) *
          Ideal.Quotient.mk (J ^ n) (monomPow x α) *
        (Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff β Q)) *
          Ideal.Quotient.mk (J ^ n) (monomPow x β)) =
        ∑ α ∈ boundedExps K n, ∑ β ∈ boundedExps K n,
          Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff α P * MvPowerSeries.coeff β Q)) *
            Ideal.Quotient.mk (J ^ n) (monomPow x (α + β)) := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [monomPow_add, map_mul, map_mul, map_mul]; ring
    rw [hrhs, ← Finset.sum_product']
    have hkill : ∑ ab ∈ boundedExps K n ×ˢ boundedExps K n,
        Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q)) *
          Ideal.Quotient.mk (J ^ n) (monomPow x (ab.1 + ab.2)) =
        ∑ ab ∈ (boundedExps K n ×ˢ boundedExps K n).filter (fun ab ↦ ab.1 + ab.2 ∈ boundedExps K n),
          Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q)) *
            Ideal.Quotient.mk (J ^ n) (monomPow x (ab.1 + ab.2)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab _ hnot ↦ ?_
      have hgt : n < expDeg (ab.1 + ab.2) := by
        simp only [Finset.mem_filter, mem_boundedExps, not_and, not_le] at hnot
        exact hnot ‹_›
      rw [mk_monomPow_eq_zero_of_le J hx hgt.le, mul_zero]
    rw [hkill]
    simp_rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    have hlhs : ∑ γ ∈ boundedExps K n, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal γ,
        Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q)) *
          Ideal.Quotient.mk (J ^ n) (monomPow x γ) =
        ∑ γ ∈ boundedExps K n, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal γ,
        Ideal.Quotient.mk (J ^ n) (cA (MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q)) *
          Ideal.Quotient.mk (J ^ n) (monomPow x (ab.1 + ab.2)) :=
      Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun ab hab ↦ by
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
    rw [hlhs, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun ab _ ↦ ⟨ab.1 + ab.2, ab⟩)
      (fun ab hab ↦ by
        rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨(Finset.mem_filter.mp hab).2, rfl⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg Sigma.snd h)
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · have hn := mem_boundedExps.mp hp.1; rw [← hp.2, expDeg_add] at hn
          exact mem_boundedExps.mpr (by omega)
        · have hn := mem_boundedExps.mp hp.1; rw [← hp.2, expDeg_add] at hn
          exact mem_boundedExps.mpr (by omega)
        · rw [hp.2]; exact hp.1
        · exact Sigma.ext hp.2 (heq_of_eq rfl))
      (fun _ _ ↦ rfl)

/-- Canonical `MvPowerSeries` evaluation hom `O[[X_1, ..., X_K]] →+* A` into any `J`-adically
complete ring `A`, sending `C r ↦ cA r` and `X j ↦ x j` (`x j ∈ J`). -/
def adicCompleteMvPowerSeriesHom (J : Ideal A) [IsAdicComplete J A]
    (cA : O →+* A) {K : ℕ} (x : Fin K → A) (hx : ∀ j, x j ∈ J) :
    MvPowerSeries (Fin K) O →+* A :=
  IsAdicComplete.liftRingHom J (evalModPow J cA x hx) fun {m n} hmn ↦ by
    ext P
    simp only [RingHom.comp_apply, evalModPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_sum, map_mul, Ideal.Quotient.factor_mk]
    symm
    refine Finset.sum_subset
      (fun α hα ↦ mem_boundedExps.mpr ((mem_boundedExps.mp hα).trans hmn))
      fun α _ hα ↦ ?_
    rw [mem_boundedExps, not_le] at hα
    rw [mk_monomPow_eq_zero_of_le J hx hα.le, mul_zero]

lemma adicCompleteMvPowerSeriesHom_C (J : Ideal A) [IsAdicComplete J A]
    (cA : O →+* A) {K : ℕ} (x : Fin K → A) (hx : ∀ j, x j ∈ J) (r : O) :
    adicCompleteMvPowerSeriesHom J cA x hx (MvPowerSeries.C r) = cA r := by
  refine IsHausdorff.eq_iff_smodEq (I := J).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    adicCompleteMvPowerSeriesHom, IsAdicComplete.mk_liftRingHom]
  dsimp only [evalModPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.sum_eq_single (0 : Fin K →₀ ℕ)]
  · rw [MvPowerSeries.coeff_zero_C, monomPow_zero, map_one, mul_one]
  · intro α _ hα0
    rw [MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hα0, map_zero, map_zero,
      zero_mul]
  · intro hnot; exact absurd (mem_boundedExps.mpr (by rw [expDeg_zero]; exact Nat.zero_le _)) hnot

lemma adicCompleteMvPowerSeriesHom_X (J : Ideal A) [IsAdicComplete J A]
    (cA : O →+* A) {K : ℕ} (x : Fin K → A) (hx : ∀ j, x j ∈ J) (j : Fin K) :
    adicCompleteMvPowerSeriesHom J cA x hx (MvPowerSeries.X j) = x j := by
  refine IsHausdorff.eq_iff_smodEq (I := J).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    adicCompleteMvPowerSeriesHom, IsAdicComplete.mk_liftRingHom]
  dsimp only [evalModPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (A ⧸ J ^ 0) := by
      rw [pow_zero]; exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    exact Subsingleton.elim _ _
  · have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [Finset.sum_eq_single (Finsupp.single j 1)]
    · rw [MvPowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_one, map_one,
        one_mul, monomPow_single, pow_one]
    · intro α _ hα
      rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hα, map_zero, map_zero,
        zero_mul]
    · intro hnot; exact absurd (mem_boundedExps.mpr (by rw [expDeg_single]; exact hpos)) hnot

/-- **Integrality from Adic Completeness + Norm-Division (`M2a`):**
If `A` is `J`-adically complete, `ψ : A →+* FormalRingQ0Lat ... O` lifts `constHom` via `cA`,
and every `S.y j` lifts to some `x j ∈ J`, then `ψ.IsIntegral`. -/
theorem isIntegral_of_normDivisionSystem_of_isAdicComplete
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {K : ℕ} (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K)
    (J : Ideal A) [IsAdicComplete J A]
    (ψ : A →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) (cA : O →+* A)
    (hcA : ∀ r, ψ (cA r) = FormalRingQ0Lat.constHom O r)
    (x : Fin K → A) (hx : ∀ j, x j ∈ J) (hψx : ∀ j, ψ (x j) = S.y j) :
    ψ.IsIntegral :=
  isIntegral_of_normDivisionSystem S ψ (adicCompleteMvPowerSeriesHom J cA x hx)
    (fun r ↦ by rw [adicCompleteMvPowerSeriesHom_C, hcA])
    (fun j ↦ by rw [adicCompleteMvPowerSeriesHom_X, hψx])

end AdicCompleteEval

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
