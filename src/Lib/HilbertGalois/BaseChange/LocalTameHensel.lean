module

public import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tame Hensel `p`-th roots of principal units

At a finite place `u` of `F` not dividing the natural number `p`:
1. `val_natCast_eq_one`: `p` is a unit of `𝓞_u`;
2. `exists_pow_eq_of_val_sub_one_le`: every `z ∈ 1 + u 𝓞_u` is `y ^ p` for some `y ∈ 1 + u 𝓞_u`
   (ultrametric Newton contraction `y ↦ y - (y ^ p - z) / p` on the closed ball `1 + u 𝓞_u`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section TameHensel

variable {F : Type} [Field F] [NumberField F]

/-- If the natural number `p` does not lie in the prime ideal of `u`, then `p` has valuation `1`
in the completion `F_u`. -/
theorem val_natCast_eq_one {u : New.FinPlace F} {p : ℕ} (hu_tame : (p : 𝓞 F) ∉ u.asIdeal) :
    Valued.v ((p : ℕ) : New.LocField u) = 1 := by
  simpa using New.v_algebraMap_eq_one (K := F) (w := u) hu_tame

/-- **Tame Hensel `p`-th roots**: if `u ∤ p`, every `z ∈ F_u` with `v (z - 1) ≤ exp (-1)` is a
`p`-th power `y ^ p` with `v (y - 1) ≤ exp (-1)`. -/
theorem exists_pow_eq_of_val_sub_one_le {u : New.FinPlace F} {p : ℕ}
    (hu_tame : (p : 𝓞 F) ∉ u.asIdeal) {z : New.LocField u}
    (hz : Valued.v (z - 1) ≤ WithZero.exp (-1)) :
    ∃ y : New.LocField u, Valued.v (y - 1) ≤ WithZero.exp (-1) ∧ y ^ p = z := by
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hu_tame
    simp [h0]
  have hp_val : Valued.v ((p : ℕ) : New.LocField u) = 1 := val_natCast_eq_one hu_tame
  have hp_cast_ne : ((p : ℕ) : New.LocField u) ≠ 0 := by
    intro h0
    simp [h0] at hp_val
  have hp_inv_val : Valued.v ((p : ℕ) : New.LocField u)⁻¹ = 1 := by
    rw [map_inv₀, hp_val, inv_one]
  have hexp_le : WithZero.exp (-1 : ℤ) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by omega)
  have hmul_mem : ∀ {a b : New.LocField u},
      Valued.v (a - 1) ≤ WithZero.exp (-1) → Valued.v (b - 1) ≤ WithZero.exp (-1) →
      Valued.v (a * b - 1) ≤ WithZero.exp (-1) := by
    intro a b ha hb
    have ha_le : Valued.v a ≤ 1 := by
      have h : a = (a - 1) + 1 := by ring
      rw [h]
      exact (Valuation.map_add _ _ _).trans (max_le (ha.trans hexp_le) (by simp))
    have hsplit : a * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [hsplit]
    exact (Valuation.map_add _ _ _).trans
      (max_le (by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' ha_le).trans hb) ha)
  have hpow_mem : ∀ {a : New.LocField u} (k : ℕ),
      Valued.v (a - 1) ≤ WithZero.exp (-1) → Valued.v (a ^ k - 1) ≤ WithZero.exp (-1) := by
    intro a k ha
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact hmul_mem ih ha
  have hq_ne : (u.q : NNReal) ≠ 0 := by exact_mod_cast u.q_ne_zero
  have hq_gt : (1 : NNReal) < u.q := by exact_mod_cast u.one_lt_q
  let K : NNReal := (u.q : NNReal)⁻¹
  have hK_lt : K < 1 := inv_lt_one_of_one_lt₀ hq_gt
  have hnorm_le : ∀ {x : New.LocField u},
      ‖x‖ ≤ (K : ℝ) ↔ Valued.v x ≤ WithZero.exp (-1) := by
    intro x
    rw [NumberField.FinitePlace.norm_def,
      show (K : ℝ) = ((WithZeroMulInt.toNNReal hq_ne (WithZero.exp (-1 : ℤ)) : NNReal) : ℝ) by
        rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp)]; simp [K],
      NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]
  set s : Set (New.LocField u) := {y | Valued.v (y - 1) ≤ WithZero.exp (-1)}
  have hs_eq : s = Metric.closedBall (1 : New.LocField u) (K : ℝ) := by
    ext y
    simp only [s, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, hnorm_le]
  have hs_complete : IsComplete s := (hs_eq ▸ Metric.isClosed_closedBall).isComplete
  let f : New.LocField u → New.LocField u := fun y ↦ y - (y ^ p - z) / (p : New.LocField u)
  have hsf : Set.MapsTo f s s := fun y hy ↦ by
    change Valued.v (f y - 1) ≤ WithZero.exp (-1)
    have hsub : f y - 1 = (y - 1) - (p : New.LocField u)⁻¹ * ((y ^ p - 1) - (z - 1)) := by
      dsimp only [f]; rw [div_eq_inv_mul]; ring
    rw [hsub]
    refine (Valuation.map_sub _ _ _).trans (max_le hy ?_)
    rw [Valuation.map_mul, hp_inv_val, one_mul]
    exact (Valuation.map_sub _ _ _).trans (max_le (hpow_mem p hy) hz)
  have hf_lip : ContractingWith K (hsf.restrict f s s) := by
    refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    change ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖
    let c : New.LocField u :=
      (p : New.LocField u)⁻¹ * ∑ i ∈ Finset.range p, (1 - y₁ ^ i * y₂ ^ (p - 1 - i))
    have hc_eq : f y₁ - f y₂ = c * (y₁ - y₂) := by
      have hgeom : (∑ i ∈ Finset.range p, y₁ ^ i * y₂ ^ (p - 1 - i)) * (y₁ - y₂) =
          y₁ ^ p - y₂ ^ p :=
        geom_sum₂_mul y₁ y₂ p
      have hsum_one : ∑ _i ∈ Finset.range p, (1 : New.LocField u) = (p : New.LocField u) := by
        simp
      have hsum_sub :
          ∑ i ∈ Finset.range p, (1 - y₁ ^ i * y₂ ^ (p - 1 - i)) =
            (p : New.LocField u) - ∑ i ∈ Finset.range p, y₁ ^ i * y₂ ^ (p - 1 - i) := by
        rw [Finset.sum_sub_distrib, hsum_one]
      dsimp only [f, c]
      rw [hsum_sub]
      simp only [div_eq_inv_mul]
      calc
        y₁ - (p : New.LocField u)⁻¹ * (y₁ ^ p - z) -
            (y₂ - (p : New.LocField u)⁻¹ * (y₂ ^ p - z))
            = (y₁ - y₂) - (p : New.LocField u)⁻¹ * (y₁ ^ p - y₂ ^ p) := by ring
        _ = (y₁ - y₂) - (p : New.LocField u)⁻¹ *
              ((∑ i ∈ Finset.range p, y₁ ^ i * y₂ ^ (p - 1 - i)) * (y₁ - y₂)) := by
            rw [hgeom]
        _ = (p : New.LocField u)⁻¹ *
              ((p : New.LocField u) - ∑ i ∈ Finset.range p, y₁ ^ i * y₂ ^ (p - 1 - i)) *
              (y₁ - y₂) := by
            field_simp [hp_cast_ne]
    have hc_val : Valued.v c ≤ WithZero.exp (-1) := by
      dsimp only [c]
      rw [Valuation.map_mul, hp_inv_val, one_mul]
      refine Valuation.map_sum_le Valued.v fun i _ ↦ ?_
      rw [← Valuation.map_neg, neg_sub]
      exact hmul_mem (hpow_mem i hy₁) (hpow_mem (p - 1 - i) hy₂)
    rw [hc_eq, norm_mul]
    exact mul_le_mul_of_nonneg_right (hnorm_le.mpr hc_val) (norm_nonneg _)
  obtain ⟨y, hy_mem, hy_fix, _, _⟩ :=
    hf_lip.exists_fixedPoint' hs_complete hsf (x := (1 : New.LocField u)) (by simp [s])
      (edist_ne_top _ _)
  refine ⟨y, hy_mem, ?_⟩
  have hy_fix' : y - (y ^ p - z) / (p : New.LocField u) = y := hy_fix
  have hdiv0 : (y ^ p - z) / (p : New.LocField u) = 0 := by linear_combination -hy_fix'
  have hsub0 : y ^ p - z = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hp_cast_ne
  exact sub_eq_zero.mp hsub0

end TameHensel

end Lib.HilbertGalois.BaseChange
