module

public import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A twisted (semilinear) eigenvector by ultrametric contraction

`exists_twisted_eigenvector`: for a valuation-preserving ring endomorphism `τ` of `L_w` and a
matrix `[[a, b], [c, e]]` with `a, b` integral, `v(c) < 1`, `v(e) = 1`, `v(a e - b c) < 1`, the
fractional-linear map `y ↦ (a τ(y) + b) / (c τ(y) + e)` is a contraction of `𝓞_w`; its fixed point
`y` gives the `τ`-semilinear eigenvector `(y, 1)ᵀ` (works at wild `p = ℓ = 2`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildTwistedFixedPoint

variable {L : Type} [Field L] [NumberField L]

/-- **Twisted eigenvector**: there is `y ∈ 𝓞_w` with `a τ(y) + b = (c τ(y) + e) y`, i.e.
`[[a, b], [c, e]] · τ((y, 1)ᵀ) = (c τ(y) + e) · (y, 1)ᵀ`. -/
theorem exists_twisted_eigenvector {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {a b c e : New.LocField w}
    (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) (hc : Valued.v c < 1) (he : Valued.v e = 1)
    (hdet : Valued.v (a * e - b * c) < 1) :
    ∃ y : New.LocField w, Valued.v y ≤ 1 ∧ a * τ y + b = (c * τ y + e) * y := by
  have hq_ne : (w.q : NNReal) ≠ 0 := by exact_mod_cast w.q_ne_zero
  have hq_gt : (1 : NNReal) < w.q := by exact_mod_cast w.one_lt_q
  set s : Set (New.LocField w) := {y | Valued.v y ≤ 1}
  have hs_eq : s = Metric.closedBall (0 : New.LocField w) 1 := by
    ext y
    simp only [s, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      NumberField.FinitePlace.norm_def]
    rw [show (1 : ℝ) = ((WithZeroMulInt.toNNReal hq_ne (1 : WithZero (Multiplicative ℤ)) :
        NNReal) : ℝ) by simp,
      NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]
  have hs_complete : IsComplete s := (hs_eq ▸ Metric.isClosed_closedBall).isComplete
  have hden_val : ∀ y ∈ s, Valued.v (c * τ y + e) = 1 := fun y hy ↦ by
    have hlt : Valued.v (c * τ y) < Valued.v e := by
      rw [Valuation.map_mul, hτ, he]
      exact (mul_le_of_le_one_right' hy).trans_lt hc
    rw [Valuation.map_add_eq_of_lt_right _ hlt, he]
  have hden_ne : ∀ y ∈ s, c * τ y + e ≠ 0 := fun y hy h ↦ by
    have := hden_val y hy; simp [h] at this
  have hden_norm : ∀ y ∈ s, ‖c * τ y + e‖ = 1 := fun y hy ↦ by
    rw [NumberField.FinitePlace.norm_def, hden_val y hy, map_one, NNReal.coe_one]
  let f : New.LocField w → New.LocField w := fun y ↦ (a * τ y + b) / (c * τ y + e)
  have hsf : Set.MapsTo f s s := fun y hy ↦ by
    change Valued.v ((a * τ y + b) / (c * τ y + e)) ≤ 1
    rw [map_div₀, hden_val y hy, div_one]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hb)
    rw [Valuation.map_mul, hτ]
    exact (mul_le_of_le_one_right' hy).trans ha
  let K : NNReal := (w.q : NNReal)⁻¹
  have hK_lt : K < 1 := inv_lt_one_of_one_lt₀ hq_gt
  have hdet_norm : ‖a * e - b * c‖ ≤ (K : ℝ) := by
    rw [NumberField.FinitePlace.norm_def]
    rcases eq_or_ne (Valued.v (a * e - b * c)) 0 with h0 | hne
    · simp [h0]
    · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne
      have hk_lt : k < Multiplicative.ofAdd (0 : ℤ) := by
        rw [← WithZero.coe_lt_coe, hk]; exact hdet
      have hk_le : (k : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) :=
        WithZero.coe_le_coe.mpr (Int.le_sub_one_of_lt hk_lt)
      have hnn : WithZeroMulInt.toNNReal hq_ne (Valued.v (a * e - b * c)) ≤ K := by
        rw [← hk]
        refine (WithZeroMulInt.toNNReal_strictMono hq_gt).monotone hk_le |>.trans_eq ?_
        rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp)]
        simp [K]
      exact NNReal.coe_le_coe.mpr hnn
  have hf_lip : ContractingWith K (hsf.restrict f s s) := by
    refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    change ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖
    have hdiff : f y₁ - f y₂ =
        (a * e - b * c) * τ (y₁ - y₂) / ((c * τ y₁ + e) * (c * τ y₂ + e)) := by
      dsimp only [f]
      rw [map_sub, div_sub_div _ _ (hden_ne y₁ hy₁) (hden_ne y₂ hy₂)]
      congr 1
      ring
    have hτ_norm : ‖τ (y₁ - y₂)‖ = ‖y₁ - y₂‖ := by
      rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def, hτ]
    rw [hdiff, norm_div, norm_mul, norm_mul, hden_norm y₁ hy₁, hden_norm y₂ hy₂,
      mul_one, div_one, hτ_norm]
    exact mul_le_mul_of_nonneg_right hdet_norm (norm_nonneg _)
  obtain ⟨y, hy_mem, hy_fix, _, _⟩ :=
    hf_lip.exists_fixedPoint' hs_complete hsf (x := (0 : New.LocField w)) (by simp [s])
      (edist_ne_top _ _)
  refine ⟨y, hy_mem, ?_⟩
  have hy_fix' : (a * τ y + b) / (c * τ y + e) = y := hy_fix
  exact ((div_eq_iff (hden_ne y hy_mem)).mp hy_fix').trans (mul_comm _ _)

end WildTwistedFixedPoint

end Lib.HilbertGalois.BaseChange
