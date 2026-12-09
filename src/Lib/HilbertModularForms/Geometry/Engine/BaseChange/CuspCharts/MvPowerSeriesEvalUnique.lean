module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalLat
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Automatic Uniqueness of `MvPowerSeries` Evaluation into `FormalRingQ0Lat` (`M2a`)

Proves `mvPowerSeriesEvalLat_unique`: ANY ring homomorphism
`Φ : MvPowerSeries (Fin K) O →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O` sending
`C r ↦ constHom r` and `X j ↦ y j` (where each `y j` has zero constant term) MUST equal
`mvPowerSeriesEvalLat y hy`, with zero topological assumptions on `Φ`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section MvPowerSeriesUnique

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical truncation of a multi-index `β` with `n ≤ expDeg β` to a sub-multi-index of
exact degree `n`. -/
private def truncDeg {K : ℕ} : ℕ → (Fin K →₀ ℕ) → (Fin K →₀ ℕ)
  | 0, _ => 0
  | n + 1, β =>
    let α := truncDeg n β
    if h : ∃ j : Fin K, α j < β j then
      α + Finsupp.single h.choose 1
    else α

private lemma truncDeg_spec {K : ℕ} (n : ℕ) (β : Fin K →₀ ℕ) (hβ : n ≤ expDeg β) :
    expDeg (truncDeg n β) = n ∧ truncDeg n β ≤ β := by
  induction n with
  | zero => exact ⟨expDeg_zero, fun _ ↦ Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨hdeg, hle⟩ := ih (Nat.le_of_succ_le hβ)
    have hex : ∃ j : Fin K, truncDeg n β j < β j := by
      by_contra hnone; push Not at hnone
      have heq : truncDeg n β = β := le_antisymm hle hnone
      rw [heq] at hdeg; omega
    have htr : truncDeg (n + 1) β = truncDeg n β + Finsupp.single hex.choose 1 := by
      rw [truncDeg]; dsimp only; split_ifs; rfl
    rw [htr]
    refine ⟨by rw [expDeg_add, hdeg, expDeg_single], fun j ↦ ?_⟩
    by_cases hj : j = hex.choose
    · subst hj; rw [Finsupp.add_apply, Finsupp.single_eq_same]; exact hex.choose_spec
    · rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hj, add_zero]; exact hle j

private lemma monomPow_X_eq_monomial {O : Type*} [CommRing O] {K : ℕ} (α : Fin K →₀ ℕ) :
    monomPow (MvPowerSeries.X (σ := Fin K) (R := O)) α = MvPowerSeries.monomial α 1 := by
  induction α using Finsupp.induction with
  | zero => simp [monomPow_zero]
  | single_add j k α _ _ ih =>
    rw [monomPow_add, monomPow_single, ih, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, one_mul]

/-- **Automatic Uniqueness Theorem (`M2a`):**
ANY ring homomorphism `Φ : MvPowerSeries (Fin K) O →+* FormalRingQ0Lat ... O` sending
`C r ↦ constHom r` and `X j ↦ y j` (where each `y j` has zero constant term) MUST equal
`mvPowerSeriesEvalLat y hy`. -/
theorem mvPowerSeriesEvalLat_unique {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hy : ∀ j, (y j).1.1.coeff (PosSupport.zero M_hi) = 0)
    (Φ : MvPowerSeries (Fin K) O →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hC : ∀ r, Φ (MvPowerSeries.C r) = FormalRingQ0Lat.constHom O r)
    (hX : ∀ j, Φ (MvPowerSeries.X j) = y j) :
    Φ = mvPowerSeriesEvalLat y hy := by
  ext P lam
  let N := posNormInt M_hi lam
  let n := N + 1
  let P_lt : MvPowerSeries (Fin K) O :=
    ∑ α ∈ boundedExps K N, MvPowerSeries.C (MvPowerSeries.coeff α P) *
      monomPow (MvPowerSeries.X (σ := Fin K) (R := O)) α
  let P_ge : MvPowerSeries (Fin K) O := P - P_lt
  have hP_lt_coeff (β : Fin K →₀ ℕ) :
      MvPowerSeries.coeff β P_lt = if expDeg β ≤ N then MvPowerSeries.coeff β P else 0 := by
    rw [map_sum]
    have hterm (α : Fin K →₀ ℕ) :
        MvPowerSeries.coeff β (MvPowerSeries.C (MvPowerSeries.coeff α P) *
          monomPow (MvPowerSeries.X (σ := Fin K) (R := O)) α) =
        if β = α then MvPowerSeries.coeff α P else 0 := by
      rw [monomPow_X_eq_monomial, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hβ : expDeg β ≤ N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h, Finset.sum_eq_single β]
      · simp
      · intro α _ hα; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hα]
      · intro hnot; exact absurd (mem_boundedExps.mpr hβ) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ]
      refine Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      subst h; exact absurd (mem_boundedExps.mp hα) hβ
  have hP_ge_vanish (β : Fin K →₀ ℕ) (hβ : expDeg β ≤ N) : MvPowerSeries.coeff β P_ge = 0 := by
    simp [P_ge, hP_lt_coeff, hβ]
  let Q (α : Fin K →₀ ℕ) : MvPowerSeries (Fin K) O :=
    fun γ ↦ if truncDeg n (α + γ) = α then MvPowerSeries.coeff (α + γ) P_ge else 0
  have hP_ge_eq : P_ge = ∑ α ∈ exactDegExps K n,
      monomPow (MvPowerSeries.X (σ := Fin K) (R := O)) α * Q α := by
    ext β
    rw [map_sum]
    have hmon_mul (α : Fin K →₀ ℕ) :
        MvPowerSeries.coeff β (monomPow (MvPowerSeries.X (σ := Fin K) (R := O)) α * Q α) =
          if α ≤ β then MvPowerSeries.coeff (β - α) (Q α) else 0 := by
      rw [monomPow_X_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
    simp_rw [hmon_mul]
    by_cases hβ : expDeg β ≤ N
    · rw [hP_ge_vanish β hβ]
      symm
      refine Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun hle ↦ ?_
      have hdeg_le : expDeg α ≤ expDeg β := expDeg_mono hle
      rw [mem_exactDegExps.mp hα] at hdeg_le; omega
    · have hge : n ≤ expDeg β := by omega
      obtain ⟨hdeg_t, hle_t⟩ := truncDeg_spec n β hge
      rw [Finset.sum_eq_single (truncDeg n β)]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_t h]
        change MvPowerSeries.coeff β P_ge =
          if truncDeg n (truncDeg n β + (β - truncDeg n β)) = truncDeg n β then
            MvPowerSeries.coeff (truncDeg n β + (β - truncDeg n β)) P_ge else 0
        rw [add_tsub_cancel_of_le hle_t, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro α _ hne
        split_ifs with hle
        · change (if truncDeg n (α + (β - α)) = α then _ else 0) = 0
          rw [add_tsub_cancel_of_le hle]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
        · rfl
      · intro hnot; exact absurd (mem_exactDegExps.mpr hdeg_t) hnot
  have hΦ_monom (α : Fin K →₀ ℕ) :
      Φ (monomPow (MvPowerSeries.X (σ := Fin K) (R := O)) α) = monomPow y α := by
    simp only [monomPow, map_prod, map_pow, hX]
  have hΦ_lt : Φ P_lt = mvPowerSeriesEvalLat y hy P_lt := by
    simp only [P_lt, map_sum, map_mul, hC, mvPowerSeriesEvalLat_C, hΦ_monom,
      show ∀ α, mvPowerSeriesEvalLat y hy (monomPow MvPowerSeries.X α) = monomPow y α from
        fun α ↦ by simp only [monomPow, map_prod, map_pow, mvPowerSeriesEvalLat_X]]
  have hΦ_ge_zero : (Φ P_ge).1.1.coeff lam = 0 := by
    rw [hP_ge_eq, map_sum, coeff_finset_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [map_mul, hΦ_monom]
    have hdegα : expDeg α = n := mem_exactDegExps.mp hα
    exact coeff_mul_vanish_of_lt (a := n) (b := 0)
      (fun ν hν ↦ coeff_monomPow_vanish hy α ν (by omega))
      (fun _ h ↦ by omega) lam (by omega)
  have hP_split : P = P_lt + P_ge := by simp [P_ge]
  have hL : (Φ P).1.1.coeff lam = (mvPowerSeriesEvalLat y hy P_lt).1.1.coeff lam := by
    rw [hP_split, map_add]
    change (Φ P_lt).1.1.coeff lam + (Φ P_ge).1.1.coeff lam = _
    rw [hΦ_lt, hΦ_ge_zero, add_zero]
  have hR : (mvPowerSeriesEvalLat y hy P_lt).1.1.coeff lam =
      (mvPowerSeriesEvalLat y hy P).1.1.coeff lam := by
    rw [coeff_mvPowerSeriesEvalLat y hy, coeff_mvPowerSeriesEvalLat y hy]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hP_lt_coeff α, ite_eq_left_iff.mpr fun h ↦ absurd (mem_boundedExps.mp hα) h]
  exact hL.trans hR

end MvPowerSeriesUnique

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
