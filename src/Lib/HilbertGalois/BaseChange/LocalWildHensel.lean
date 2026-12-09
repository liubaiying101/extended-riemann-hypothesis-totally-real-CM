module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Hensel splitting for congruence double cosets `K'_v diag(x^M, 1) K'_v`

Proves `hensel_split_of_congruence_pow`: for `M ≥ r' > 0`, every `g ∈ K'_v diag(x^M, 1) K'_v` is
regular split over `F_v` with eigenvalues `μ₁ ∈ x^M (𝓞_vˣ ∩ H)` and `μ₂ ∈ U₂`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildHensel

variable {F : Type} [Field F] [NumberField F]

private lemma exists_conj_diag_fin_two {K : Type*} [Field K] (g : GL (Fin 2) K)
    (μ₁ μ₂ : Kˣ) (hne : μ₁ ≠ μ₂) (htr : (μ₁ : K) + μ₂ = g.val.trace)
    (hdet : (μ₁ : K) * μ₂ = g.val.det) :
    ∃ h : GL (Fin 2) K, h⁻¹ * g * h = TauCeti.diagGL ![μ₁, μ₂] := by
  have htr' : (μ₁ : K) + μ₂ = g.val 0 0 + g.val 1 1 := by
    simpa [Matrix.trace_fin_two] using htr
  have hdet' : (μ₁ : K) * μ₂ = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hne' : (μ₁ : K) ≠ (μ₂ : K) := fun h ↦ hne (Units.ext h)
  have of_mul_eq (H₀ : Matrix (Fin 2) (Fin 2) K) (hH₀ : H₀.det ≠ 0)
      (hmul : g.val * H₀ = H₀ * (TauCeti.diagGL ![μ₁, μ₂]).val) :
      ∃ h : GL (Fin 2) K, h⁻¹ * g * h = TauCeti.diagGL ![μ₁, μ₂] := by
    let h : GL (Fin 2) K := Matrix.nonsingInvUnit H₀ (isUnit_iff_ne_zero.mpr hH₀)
    refine ⟨h, ?_⟩
    have heq : g * h = h * TauCeti.diagGL ![μ₁, μ₂] := Units.ext hmul
    rw [mul_assoc, heq, ← mul_assoc, inv_mul_cancel, one_mul]
  by_cases h01 : g.val 0 1 ≠ 0
  · refine of_mul_eq !![g.val 0 1, g.val 0 1; (μ₁ : K) - g.val 0 0, (μ₂ : K) - g.val 0 0] ?_ ?_
    · have hdetH : (!![g.val 0 1, g.val 0 1; (μ₁ : K) - g.val 0 0, (μ₂ : K) - g.val 0 0]).det =
          g.val 0 1 * ((μ₂ : K) - μ₁) := by simp [Matrix.det_fin_two]; ring
      rw [hdetH]
      exact mul_ne_zero h01 (sub_ne_zero.mpr hne'.symm)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · linear_combination -((μ₁ : K) * htr') + hdet'
      · linear_combination -((μ₂ : K) * htr') + hdet'
  · push Not at h01
    by_cases h10 : g.val 1 0 ≠ 0
    · refine of_mul_eq !![(μ₁ : K) - g.val 1 1, (μ₂ : K) - g.val 1 1; g.val 1 0, g.val 1 0] ?_ ?_
      · have hdetH : (!![(μ₁ : K) - g.val 1 1, (μ₂ : K) - g.val 1 1; g.val 1 0, g.val 1 0]).det =
            ((μ₁ : K) - μ₂) * g.val 1 0 := by simp [Matrix.det_fin_two]; ring
        rw [hdetH]
        exact mul_ne_zero (sub_ne_zero.mpr hne') h10
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -((μ₁ : K) * htr') + hdet'
        · linear_combination -((μ₂ : K) * htr') + hdet'
        · ring
        · ring
    · push Not at h10
      have hroot : ((μ₁ : K) - g.val 0 0) * ((μ₁ : K) - g.val 1 1) = 0 := by
        linear_combination (μ₁ : K) * htr' - hdet' + h01 * g.val 1 0
      rcases mul_eq_zero.mp hroot with h0 | h1
      · have hμ₁ : (μ₁ : K) = g.val 0 0 := sub_eq_zero.mp h0
        have hμ₂ : (μ₂ : K) = g.val 1 1 := by linear_combination htr' - hμ₁
        refine ⟨1, ?_⟩
        rw [inv_one, one_mul, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [h01, h10, hμ₁, hμ₂]
      · have hμ₁ : (μ₁ : K) = g.val 1 1 := sub_eq_zero.mp h1
        have hμ₂ : (μ₂ : K) = g.val 0 0 := by linear_combination htr' - hμ₁
        refine of_mul_eq !![0, (1 : K); 1, 0] (by simp [Matrix.det_fin_two]) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hμ₁, hμ₂]

/-- **Hensel splitting for `K'_v diag(x^M, 1) K'_v`**: for `M ≥ r' > 0`, every
`g ∈ K'_v diag(x^M, 1) K'_v` is regular split over `F_v` with `μ₁ ∈ x^M (𝓞_vˣ ∩ H)` and `μ₂ ∈ U₂`. -/
theorem hensel_split_of_congruence_pow {v : New.FinPlace F} {r' M : ℕ}
    (hr' : 0 < r') (hM : r' ≤ M) {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H) {g : GL (Fin 2) (New.LocField v)}
    (hg : g ∈ (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))) *
      {TauCeti.diagGL ![x ^ M, 1]} *
      (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v)))) :
    ∃ (h : GL (Fin 2) (New.LocField v)) (μ₁ μ₂ : (New.LocField v)ˣ),
      μ₁ ≠ μ₂ ∧ μ₂ ∈ U₂ ∧ μ₁ * x⁻¹ ^ M ∈ H ∧ Valued.v (μ₁ * x⁻¹ ^ M).val = 1 ∧
      h⁻¹ * g * h = TauCeti.diagGL ![μ₁, μ₂] := by
  set K'_v := locWildLevel v r' H U₂ hU₂_unit hU₂_cong
  rw [Set.mem_mul] at hg
  obtain ⟨g₁, hg₁, k₂, hk₂, rfl⟩ := hg
  rw [Set.mem_mul] at hg₁
  obtain ⟨k₁, hk₁, d, hd, rfl⟩ := hg₁
  rw [Set.mem_singleton_iff] at hd; subst hd
  rcases hk₁ with ⟨⟨M₁, hM₁, hk₁10⟩, hk₁det, u₁, hu₁, hu₁_eq⟩
  rcases hk₂ with ⟨⟨M₂, hM₂, hk₂10⟩, hk₂det, u₂, hu₂, hu₂_eq⟩
  have hle1 : ∀ (M₀ : GL (Fin 2) (New.LocInt v)) (i j : Fin 2),
      Valued.v ((Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt v) (New.LocField v)) M₀).val i j) ≤ 1 :=
    fun M₀ i j ↦ New.mem_LocInt.mp (M₀.val i j).prop
  have hdet1 : ∀ (M₀ : GL (Fin 2) (New.LocInt v)),
      Valued.v ((Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt v) (New.LocField v)) M₀).det : New.LocField v) = 1 := by
    intro M₀
    have h := (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
      (a := (M₀.det : New.LocInt v))).mp (Units.isUnit _)
    simpa [Matrix.det_fin_two] using h
  have hxm_val : Valued.v (x ^ M).val = WithZero.exp (-(M : ℤ)) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  have hexp_le : WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (-(r' : ℤ)) :=
    WithZero.exp_le_exp.mpr (by omega)
  have hexp_lt1 : WithZero.exp (-(r' : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hA : ∀ i j, Valued.v (k₁.val i j) ≤ 1 := fun i j ↦ by
    rw [← hM₁]; exact hle1 M₁ i j
  have hB : ∀ i j, Valued.v (k₂.val i j) ≤ 1 := fun i j ↦ by
    rw [← hM₂]; exact hle1 M₂ i j
  set g := k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂
  have hg_entry : ∀ i j, g.val i j =
      k₁.val i 0 * (x ^ M).val * k₂.val 0 j + k₁.val i 1 * k₂.val 1 j := by
    intro i j
    simp [g, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hg00 : Valued.v (g.val 0 0) ≤ WithZero.exp (-(r' : ℤ)) := by
    rw [hg_entry 0 0]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_mul, hxm_val]
      exact (mul_le_of_le_one_right' (hB 0 0)).trans
        ((mul_le_of_le_one_left' (hA 0 0)).trans hexp_le)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hA 0 1)).trans hk₂10
  have hg11_sub : g.val 1 1 - (u₁ * u₂).val = k₁.val 1 0 * (x ^ M).val * k₂.val 0 1 := by
    rw [hg_entry 1 1, Units.val_mul, hu₁_eq, hu₂_eq]; ring
  have hg11_sub_val : Valued.v (g.val 1 1 - (u₁ * u₂).val) ≤ WithZero.exp (-(r' : ℤ)) := by
    rw [hg11_sub, Valuation.map_mul, Valuation.map_mul, hxm_val]
    exact (mul_le_of_le_one_right' (hB 0 1)).trans
      ((mul_le_of_le_one_left' ((hk₁10).trans hexp_lt1.le)).trans hexp_le)
  have hu₁₂_val : Valued.v (u₁ * u₂).val = 1 := hU₂_unit (u₁ * u₂) (mul_mem hu₁ hu₂)
  have hg11_val : Valued.v (g.val 1 1) = 1 := by
    rw [show g.val 1 1 = (g.val 1 1 - (u₁ * u₂).val) + (u₁ * u₂).val by ring]
    rw [Valuation.map_add_eq_of_lt_right _ (hg11_sub_val.trans_lt (hexp_lt1.trans_eq hu₁₂_val.symm))]
    exact hu₁₂_val
  have hdiag_det : (TauCeti.diagGL ![x ^ M, 1]).det = x ^ M :=
    Units.ext (by simp)
  have hdet_g : g.det = k₁.det * x ^ M * k₂.det := by
    simp [g, map_mul, hdiag_det]
  have hdet_val : Valued.v g.val.det = WithZero.exp (-(M : ℤ)) := by
    have h1 : Valued.v k₁.det.val = 1 := by rw [← hM₁]; exact hdet1 M₁
    have h2 : Valued.v k₂.det.val = 1 := by rw [← hM₂]; exact hdet1 M₂
    change Valued.v (g.det : New.LocField v) = _
    rw [hdet_g, Units.val_mul, Units.val_mul, Valuation.map_mul, Valuation.map_mul,
      h1, h2, hxm_val, one_mul, mul_one]
  set s : Set (New.LocField v) := {y | Valued.v (y - g.val 1 1) ≤ WithZero.exp (-(r' : ℤ))}
  have hs_eq : s = Metric.closedBall (g.val 1 1) ((v.q : ℝ) ^ (-(r' : ℤ))) := by
    ext y
    simp only [s, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm,
      NumberField.FinitePlace.norm_def]
    have hq_ne : (v.q : NNReal) ≠ 0 := by exact_mod_cast v.q_ne_zero
    have hq_gt : (1 : NNReal) < v.q := by exact_mod_cast v.one_lt_q
    have h_exp : ((v.q : ℝ) ^ (-(r' : ℤ))) =
        ((WithZeroMulInt.toNNReal hq_ne (WithZero.exp (-(r' : ℤ))) : NNReal) : ℝ) := by
      rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp)]
      push_cast; simp
    rw [h_exp, NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]
  have hs_closed : IsClosed s := hs_eq ▸ Metric.isClosed_closedBall
  have hs_complete : IsComplete s := hs_closed.isComplete
  have hy_val : ∀ y ∈ s, Valued.v y = 1 := fun y hy ↦ by
    rw [show y = (y - g.val 1 1) + g.val 1 1 by ring]
    rw [Valuation.map_add_eq_of_lt_right _ (hy.trans_lt (hexp_lt1.trans_eq hg11_val.symm))]
    exact hg11_val
  have hy_norm : ∀ y ∈ s, ‖y‖ = 1 := fun y hy ↦ by
    rw [NumberField.FinitePlace.norm_def, hy_val y hy, map_one, NNReal.coe_one]
  let f : New.LocField v → New.LocField v := fun y ↦ g.val.trace - g.val.det / y
  have hsf : Set.MapsTo f s s := fun y hy ↦ by
    change Valued.v (g.val.trace - g.val.det / y - g.val 1 1) ≤ WithZero.exp (-(r' : ℤ))
    have hsub : g.val.trace - g.val.det / y - g.val 1 1 = g.val 0 0 - g.val.det / y := by
      rw [Matrix.trace_fin_two]; ring
    rw [hsub]
    refine le_trans (Valuation.map_sub _ _ _) (max_le hg00 ?_)
    rw [map_div₀, hy_val y hy, div_one, hdet_val]
    exact hexp_le
  let K : NNReal := (v.q : NNReal)⁻¹
  have hK_lt : K < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast v.one_lt_q)
  have hf_lip : ContractingWith K (hsf.restrict f s s) := by
    refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    have hy₁0 : y₁ ≠ 0 := fun h ↦ by have := hy_val y₁ hy₁; simp [h] at this
    have hy₂0 : y₂ ≠ 0 := fun h ↦ by have := hy_val y₂ hy₂; simp [h] at this
    have hdiff : f y₁ - f y₂ = g.val.det * (y₁ - y₂) / (y₁ * y₂) := by
      dsimp only [f]; field_simp [hy₁0, hy₂0]; ring
    change ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖
    rw [hdiff, norm_div, norm_mul, norm_mul, hy_norm y₁ hy₁, hy_norm y₂ hy₂, mul_one, div_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [NumberField.FinitePlace.norm_def, hdet_val,
      WithZeroMulInt.toNNReal_neg_apply (by exact_mod_cast v.q_ne_zero) (by simp)]
    change ((v.q : NNReal) ^ (-(M : ℤ)) : ℝ) ≤ ((v.q : NNReal)⁻¹ : ℝ)
    push_cast
    rw [← zpow_neg_one (v.q : ℝ)]
    exact zpow_le_zpow_right₀ (by exact_mod_cast v.one_lt_q.le) (by omega)
  have ha_mem : g.val 1 1 ∈ s := by simp [s]
  obtain ⟨y₂, hy₂_mem, hy₂_fix, _, _⟩ :=
    hf_lip.exists_fixedPoint' hs_complete hsf ha_mem (edist_ne_top _ _)
  have hy₂_val : Valued.v y₂ = 1 := hy_val y₂ hy₂_mem
  have hy₂_ne : y₂ ≠ 0 := fun h ↦ by simp [h] at hy₂_val
  let μ₂ : (New.LocField v)ˣ := Units.mk0 y₂ hy₂_ne
  let y₁ : New.LocField v := g.val.trace - y₂
  have hy₁₂_mul : y₁ * y₂ = g.val.det := by
    have hfix : g.val.trace - g.val.det / y₂ = y₂ := hy₂_fix
    field_simp [hy₂_ne] at hfix ⊢
    linear_combination hfix
  have hy₁_ne : y₁ ≠ 0 := fun h ↦ by
    have : g.val.det = 0 := by rw [← hy₁₂_mul, h, zero_mul]
    exact g.det.ne_zero this
  let μ₁ : (New.LocField v)ˣ := Units.mk0 y₁ hy₁_ne
  have hy₁_val : Valued.v y₁ = WithZero.exp (-(M : ℤ)) := by
    have h := congrArg Valued.v hy₁₂_mul
    rw [Valuation.map_mul, hy₂_val, mul_one, hdet_val] at h
    exact h
  have hμ_ne : μ₁ ≠ μ₂ := fun h ↦ by
    have hv := congrArg (fun u : (New.LocField v)ˣ ↦ Valued.v u.val) h
    simp only [μ₁, μ₂, Units.val_mk0, hy₁_val, hy₂_val] at hv
    rw [← WithZero.exp_zero] at hv
    have : -(M : ℤ) = 0 := WithZero.exp_injective hv
    omega
  have hμ₂_U₂ : μ₂ ∈ U₂ := by
    let u₀ : (New.LocField v)ˣ := u₁ * u₂
    have hz_val : Valued.v ((μ₂ * u₀⁻¹).val - 1) ≤ WithZero.exp (-(r' : ℤ)) := by
      have hsplit : (μ₂ * u₀⁻¹).val - 1 = ((y₂ - g.val 1 1) + (g.val 1 1 - u₀.val)) * u₀⁻¹.val := by
        calc (μ₂ * u₀⁻¹).val - 1
            = y₂ * u₀⁻¹.val - u₀.val * u₀⁻¹.val := by simp [μ₂, Units.val_mul]
          _ = ((y₂ - g.val 1 1) + (g.val 1 1 - u₀.val)) * u₀⁻¹.val := by ring
      rw [hsplit, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu₁₂_val, inv_one, mul_one]
      exact (Valuation.map_add _ _ _).trans (max_le hy₂_mem hg11_sub_val)
    obtain ⟨w, hw, hw_eq⟩ := hU₂_cong (μ₂ * u₀⁻¹).val hz_val
    have hμ₂_eq : μ₂ = u₀ * w := Units.ext (by
      rw [Units.val_mul, hw_eq, ← Units.val_mul, mul_comm μ₂ u₀⁻¹, mul_inv_cancel_left])
    rw [hμ₂_eq]
    exact mul_mem (mul_mem hu₁ hu₂) hw
  have hμ₁_H : μ₁ * x⁻¹ ^ M ∈ H := by
    have hprod : μ₁ * x⁻¹ ^ M * μ₂ = k₁.det * k₂.det := by
      apply Units.ext
      have hdet_eq : (μ₁ * μ₂ : (New.LocField v)ˣ).val = g.det.val := by
        simpa [μ₁, μ₂] using hy₁₂_mul
      calc (μ₁ * x⁻¹ ^ M * μ₂).val
          = (μ₁ * μ₂).val * (x⁻¹ ^ M).val := by simp [Units.val_mul]; ring
        _ = g.det.val * (x⁻¹ ^ M).val := by rw [hdet_eq]
        _ = (k₁.det * x ^ M * k₂.det * (x ^ M)⁻¹).val := by
            rw [hdet_g, inv_pow, ← Units.val_mul]
        _ = (k₁.det * k₂.det).val := by
            rw [mul_assoc (k₁.det * x ^ M) k₂.det, mul_comm k₂.det, ← mul_assoc,
              mul_assoc k₁.det, mul_inv_cancel, mul_one]
    have hmem : μ₁ * x⁻¹ ^ M = k₁.det * k₂.det * μ₂⁻¹ := by
      rw [← hprod, mul_assoc, mul_inv_cancel, mul_one]
    rw [hmem]
    exact mul_mem (mul_mem hk₁det hk₂det) (inv_mem (hU₂_H hμ₂_U₂))
  have hμ₁_val : Valued.v (μ₁ * x⁻¹ ^ M).val = 1 := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Valuation.map_mul, map_pow, map_inv₀, hx]
    change Valued.v y₁ * (WithZero.exp (-1))⁻¹ ^ M = 1
    rw [hy₁_val, ← WithZero.exp_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
    simp
  obtain ⟨h, hh⟩ := exists_conj_diag_fin_two g μ₁ μ₂ hμ_ne
    (by simp [μ₁, μ₂, y₁]) (by simpa [μ₁, μ₂] using hy₁₂_mul)
  exact ⟨h, μ₁, μ₂, hμ_ne, hμ₂_U₂, hμ₁_H, hμ₁_val, hh⟩

end WildHensel

end Lib.HilbertGalois.BaseChange
