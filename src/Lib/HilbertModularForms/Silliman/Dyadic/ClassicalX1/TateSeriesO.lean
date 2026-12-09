module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
import Mathlib.Tactic.Lemma

/-!
# Integral Tate Series over `O⟦q⟧` at `∞` and `γ_b • ∞`

Constructs for `(O, ϖ, ιK, b, M', ζN)`:
- formal Tate curve `tateCurvePowO` (`q = X ^ e`) over `O⟦X⟧`,
- integral `2^b * M'`-torsion coordinates `(tateXPowO, tateYPowO)` in `O⟦X⟧`,
  and `mkOneSidedSum` helper.
-/

@[expose] public section

noncomputable section

open IsLocalRing PowerSeries TauCeti WeierstrassCurve

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FormalTateSeries

def mkOneSidedSum {O : Type} [CommRing O] (g : ℕ → PowerSeries O) : PowerSeries O :=
  PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1), coeff k (g n)

lemma coeff_mkOneSidedSum_sub {O : Type} [CommRing O] (g : ℕ → PowerSeries O)
    (hg : ∀ n k : ℕ, k < n + 1 → coeff k (g n) = 0) (N k : ℕ) (hk : k < N) :
    coeff k (mkOneSidedSum g - ∑ n ∈ Finset.range N, g n) = 0 := by
  rw [map_sub, mkOneSidedSum, coeff_mk, map_sum, ← Finset.sum_sdiff (Finset.range_mono (by omega : k + 1 ≤ N))]
  have hzero : ∑ x ∈ Finset.range N \ Finset.range (k + 1), coeff k (g x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot : ¬ x < k + 1 := fun hlt ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_range.mpr hlt)
    exact hg x k (by omega)
  rw [hzero, zero_add, sub_self]

lemma invOneSub_powerSeries {O : Type} [CommRing O] (a : PowerSeries O)
    (ha : constantCoeff a = 0) : IsUnit (1 - a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, ha, sub_zero]
  exact isUnit_one

lemma tate_sub_le {e δ n : ℕ} (heδ : δ < e) : δ + (n + 1) ≤ e * (n + 1) := by
  nlinarith

def tateSeriesTermX {O : Type} [CommRing O] (e δ : ℕ) (heδ : δ < e)
    (ζ : Oˣ) (n : ℕ) : PowerSeries O :=
  let a₁ : PowerSeries O := X ^ (e * (n + 1) + δ) * C (ζ : O)
  let a₂ : PowerSeries O := X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)
  let ha₁ : IsUnit (1 - a₁) := invOneSub_powerSeries a₁ (by
    have hpos : 0 < e * (n + 1) + δ := by have := tate_sub_le (n := n) heδ; omega
    simp [a₁, map_pow, constantCoeff_X, zero_pow hpos.ne'])
  let ha₂ : IsUnit (1 - a₂) := invOneSub_powerSeries a₂ (by
    have hpos : 0 < e * (n + 1) - δ := by have := tate_sub_le (n := n) heδ; omega
    simp [a₂, map_pow, constantCoeff_X, zero_pow hpos.ne'])
  a₁ * (ha₁.unit⁻¹ : (PowerSeries O)ˣ) ^ 2 + a₂ * (ha₂.unit⁻¹ : (PowerSeries O)ˣ) ^ 2

lemma coeff_tateSeriesTermX_eq_zero {O : Type} [CommRing O] (e δ : ℕ) (heδ : δ < e)
    (ζ : Oˣ) (n k : ℕ) (hk : k < n + 1) :
    coeff k (tateSeriesTermX e δ heδ ζ n) = 0 := by
  have hsub : δ + (n + 1) ≤ e * (n + 1) := tate_sub_le heδ
  have h1 : n + 1 ≤ e * (n + 1) + δ := by omega
  have h2 : n + 1 ≤ e * (n + 1) - δ := by omega
  have hdvd : X ^ (n + 1) ∣ tateSeriesTermX e δ heδ ζ n := by
    refine dvd_add ?_ ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h1) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h2) _) _
  obtain ⟨r, hr⟩ := hdvd
  rw [hr, coeff_X_pow_mul']
  split_ifs <;> [omega; rfl]

def tateSeriesTermY {O : Type} [CommRing O] (e δ : ℕ) (heδ : δ < e)
    (ζ : Oˣ) (n : ℕ) : PowerSeries O :=
  let a₁ : PowerSeries O := X ^ (e * (n + 1) + δ) * C (ζ : O)
  let a₂ : PowerSeries O := X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)
  let ha₁ : IsUnit (1 - a₁) := invOneSub_powerSeries a₁ (by
    have hpos : 0 < e * (n + 1) + δ := by have := tate_sub_le (n := n) heδ; omega
    simp [a₁, map_pow, constantCoeff_X, zero_pow hpos.ne'])
  let ha₂ : IsUnit (1 - a₂) := invOneSub_powerSeries a₂ (by
    have hpos : 0 < e * (n + 1) - δ := by have := tate_sub_le (n := n) heδ; omega
    simp [a₂, map_pow, constantCoeff_X, zero_pow hpos.ne'])
  a₁ ^ 2 * (ha₁.unit⁻¹ : (PowerSeries O)ˣ) ^ 3 - a₂ * (ha₂.unit⁻¹ : (PowerSeries O)ˣ) ^ 3

lemma coeff_tateSeriesTermY_eq_zero {O : Type} [CommRing O] (e δ : ℕ) (heδ : δ < e)
    (ζ : Oˣ) (n k : ℕ) (hk : k < n + 1) :
    coeff k (tateSeriesTermY e δ heδ ζ n) = 0 := by
  have hsub : δ + (n + 1) ≤ e * (n + 1) := tate_sub_le heδ
  have h1 : n + 1 ≤ (e * (n + 1) + δ) * 2 := by omega
  have h2 : n + 1 ≤ e * (n + 1) - δ := by omega
  have hdvd : X ^ (n + 1) ∣ tateSeriesTermY e δ heδ ζ n := by
    refine dvd_sub ?_ ?_
    · rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h1) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h2) _) _
  obtain ⟨r, hr⟩ := hdvd
  rw [hr, coeff_X_pow_mul']
  split_ifs <;> [omega; rfl]

/-- Substitution `q ↦ X^e` as a ring homomorphism `ℤ⟦X⟧ →+* O⟦X⟧`. -/
def powSubstRingHom (O : Type) [CommRing O] {e : ℕ} (he : e ≠ 0) :
    PowerSeries ℤ →+* PowerSeries O :=
  (PowerSeries.substAlgHom (R := ℤ) (S := O) (PowerSeries.HasSubst.X_pow he)).toRingHom

/-- Formal `Tate(q^e)` over `O⟦X⟧` (`e = 1` at `∞`, `e = M'` at `γ_b • ∞`). -/
def tateCurvePowO (O : Type) [CommRing O] {e : ℕ} (he : e ≠ 0) :
    WeierstrassCurve (PowerSeries O) :=
  tateCurve.map (powSubstRingHom O he)

/-- Formal `x(P)` coordinate in `O⟦X⟧` for `q = X^e`, `u = X^δ · ζ`. -/
def tateXPowO {O : Type} [CommRing O] (e δ : ℕ) (heδ : δ < e) (ζ : Oˣ)
    (h0 : IsUnit (1 - X ^ δ * C (ζ : O))) : PowerSeries O :=
  let u0 : PowerSeries O := X ^ δ * C (ζ : O)
  let s1 : PowerSeries O := powSubstRingHom O (by omega : e ≠ 0) (divisorSumSeries 1)
  u0 * (h0.unit⁻¹ : (PowerSeries O)ˣ) ^ 2 +
    mkOneSidedSum (tateSeriesTermX e δ heδ ζ) -
    2 * s1

/-- Formal `y(P)` coordinate in `O⟦X⟧` for `q = X^e`, `u = X^δ · ζ`. -/
def tateYPowO {O : Type} [CommRing O] (e δ : ℕ) (heδ : δ < e) (ζ : Oˣ)
    (h0 : IsUnit (1 - X ^ δ * C (ζ : O))) : PowerSeries O :=
  let u0 : PowerSeries O := X ^ δ * C (ζ : O)
  let s1 : PowerSeries O := powSubstRingHom O (by omega : e ≠ 0) (divisorSumSeries 1)
  u0 ^ 2 * (h0.unit⁻¹ : (PowerSeries O)ˣ) ^ 3 +
    mkOneSidedSum (tateSeriesTermY e δ heδ ζ) +
    s1

end FormalTateSeries

end Lib.HilbertModularForms.Geometry.Classical.X1
