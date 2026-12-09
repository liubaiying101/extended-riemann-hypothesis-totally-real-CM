module

public import Lib.HilbertGalois.Rational.KernelLatticeDefs
public import Lib.HilbertGalois.Rational.RealQuadDifferent
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma

/-!
# Invariance of the ramified `d`-genus character `kernelGenusChar`

* `kernelGenusChar_neg`: `χ_d(-X) = χ_d(X)` (since `d ≡ 1 mod 8`, `(-1 / d) = +1`).
* `kernelGenusChar_eq_of_congr`: if `d ∣ q_lat(X)`, `d ∤ N₁'`, `α, δ ∉ 𝔭_d`, and `X'` satisfies the
  mod-`d` congruences of `γᵀ M(X) γ^σ`, then `χ_d(X') = χ_d(X)`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Rational

/-- `kernelGenusChar` is even: `χ_d(-X) = χ_d(X)` when `d ≡ 1 (mod 8)`. -/
theorem kernelGenusChar_neg {d N₁' : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (X : KernelVec d) :
    kernelGenusChar d N₁' (-X) = kernelGenusChar d N₁' X := by
  have hd2 : d ≠ 2 := by omega
  have hd4 : d % 4 = 1 := by omega
  have hχ : ZMod.χ₄ d = 1 := ZMod.χ₄_nat_one_mod_four hd4
  unfold kernelGenusChar
  by_cases ha : (d : ℤ) ∣ X.a
  · by_cases hy : realQuadSqrtInt d ∣ X.y
    · by_cases hc : (d : ℤ) ∣ X.c
      · simp [ha, hy, hc]
      · simp [ha, hy, hc, legendreSym.at_neg hd2, hχ]
    · simp [ha, hy]
  · simp [ha, mul_neg, legendreSym.at_neg hd2, hχ]

private lemma legendreSym_eq_of_cast_eq_mul_sq {d : ℕ} [Fact d.Prime] {x y : ℤ} {z : ZMod d}
    (hz : z ≠ 0) (h : (x : ZMod d) = (y : ZMod d) * z ^ 2) :
    legendreSym d x = legendreSym d y := by
  simp only [legendreSym, h, map_mul, quadraticChar_sq_one' hz, mul_one]

private lemma dvd_iff_dvd_of_cast_eq_mul_sq {d : ℕ} [Fact d.Prime] {x y : ℤ} {z : ZMod d}
    (hz : z ≠ 0) (h : (x : ZMod d) = (y : ZMod d) * z ^ 2) :
    (d : ℤ) ∣ x ↔ (d : ℤ) ∣ y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h,
    mul_eq_zero, or_iff_left (pow_ne_zero 2 hz)]

/-- Congruence invariance of `kernelGenusChar` under the mod-`d` action of `Γ₀(N d 𝓞_K)_1` on the
quadric `{X : d ∣ q_lat(X)}`. -/
theorem kernelGenusChar_eq_of_congr {d N f' N₁' : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    {X X' : KernelVec d} (hq : (d : ℤ) ∣ kernelQuadLat d N₁' X)
    (α δ w : 𝓞 (realQuadField d))
    (hα : realQuadModD (Fact.out : d.Prime) hd8 α ≠ 0)
    (hδ : realQuadModD (Fact.out : d.Prime) hd8 δ ≠ 0)
    (ha : (X'.a : ZMod d) = (X.a : ZMod d) * (realQuadModD (Fact.out : d.Prime) hd8 α) ^ 2)
    (hy : realQuadModD (Fact.out : d.Prime) hd8 X'.y =
      -(N : ZMod d) * (X.a : ZMod d) * realQuadModD (Fact.out : d.Prime) hd8 α *
        realQuadModD (Fact.out : d.Prime) hd8 w +
      realQuadModD (Fact.out : d.Prime) hd8 α * realQuadModD (Fact.out : d.Prime) hd8 δ *
        realQuadModD (Fact.out : d.Prime) hd8 X.y)
    (hc : (X'.c : ZMod d) =
      -(N * f' : ZMod d) * (X.a : ZMod d) * (realQuadModD (Fact.out : d.Prime) hd8 w) ^ 2 +
      2 * (f' : ZMod d) * realQuadModD (Fact.out : d.Prime) hd8 w *
        realQuadModD (Fact.out : d.Prime) hd8 δ * realQuadModD (Fact.out : d.Prime) hd8 X.y +
      (X.c : ZMod d) * (realQuadModD (Fact.out : d.Prime) hd8 δ) ^ 2) :
    kernelGenusChar d N₁' X' = kernelGenusChar d N₁' X := by
  have ha_dvd_iff : (d : ℤ) ∣ X'.a ↔ (d : ℤ) ∣ X.a :=
    dvd_iff_dvd_of_cast_eq_mul_sq hα ha
  by_cases ha_dvd : (d : ℤ) ∣ X.a
  · have ha'_dvd : (d : ℤ) ∣ X'.a := ha_dvd_iff.mpr ha_dvd
    have ha0 : (X.a : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X.a d).mpr ha_dvd
    have hq0 : ((kernelQuadLat d N₁' X : ℤ) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hq
    simp only [kernelQuadLat, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, ha0,
      mul_zero, zero_mul, zero_add, neg_eq_zero] at hq0
    have hnorm : (realQuadNorm d X.y : ZMod d) =
        (realQuadModD (Fact.out : d.Prime) hd8 X.y) ^ 2 :=
      (realQuadModD_conj_norm_trace (Fact.out : d.Prime) hd8 X.y).2.1
    have hy0 : realQuadModD (Fact.out : d.Prime) hd8 X.y = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← hnorm, hq0]
    have hy_dvd : realQuadSqrtInt d ∣ X.y :=
      (realQuadModD_eq_zero_iff (Fact.out : d.Prime) hd8 X.y).mp hy0
    have hy'0 : realQuadModD (Fact.out : d.Prime) hd8 X'.y = 0 := by
      rw [hy, ha0, hy0]; ring
    have hy'_dvd : realQuadSqrtInt d ∣ X'.y :=
      (realQuadModD_eq_zero_iff (Fact.out : d.Prime) hd8 X'.y).mp hy'0
    have hc' : (X'.c : ZMod d) = (X.c : ZMod d) * (realQuadModD (Fact.out : d.Prime) hd8 δ) ^ 2 := by
      rw [hc, ha0, hy0]; ring
    have hc_dvd_iff : (d : ℤ) ∣ X'.c ↔ (d : ℤ) ∣ X.c :=
      dvd_iff_dvd_of_cast_eq_mul_sq hδ hc'
    by_cases hc_dvd : (d : ℤ) ∣ X.c
    · have hc'_dvd : (d : ℤ) ∣ X'.c := hc_dvd_iff.mpr hc_dvd
      simp [kernelGenusChar, ha_dvd, ha'_dvd, hc_dvd, hc'_dvd]
    · have hc'_dvd : ¬ (d : ℤ) ∣ X'.c := mt hc_dvd_iff.mp hc_dvd
      simp only [kernelGenusChar, ha_dvd, ha'_dvd, not_true_eq_false, ↓reduceIte, hy_dvd,
        hy'_dvd, hc_dvd, hc'_dvd, not_false_eq_true, and_self]
      exact legendreSym_eq_of_cast_eq_mul_sq hδ hc'
  · have ha'_dvd : ¬ (d : ℤ) ∣ X'.a := mt ha_dvd_iff.mp ha_dvd
    simp only [kernelGenusChar, ha_dvd, ha'_dvd, not_false_eq_true, ↓reduceIte]
    refine legendreSym_eq_of_cast_eq_mul_sq hα ?_
    push_cast
    rw [ha]
    ring

end Lib.HilbertGalois.Rational
