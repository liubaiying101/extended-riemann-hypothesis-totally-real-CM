module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Quadratic elliptic orders in `M₂(F_u)` and unramified base change

Provides:
* `elliptic_v_trace_le_one`: an elliptic matrix with unit determinant has integral trace;
* `regular_centralizer_eq_span`: the centralizer of a regular `2 × 2` matrix `γ` in `M₂(F_v)` is
  `F_v · 1 + F_v · γ`;
* `elliptic_exists_maximal_order_gen`: maximal order generator `M` for `F_u[γ]` with
  `γ = a · 1 + π_u^d · M`;
* `elliptic_order_maximal_over_unram`: when `γ` stays elliptic over `L_w`, `𝓞_w · 1 + 𝓞_w · M`
  remains the full integral subring `{t ∈ L_w[γ] | v_w(det t) ≤ 1}`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramEllipticOrder

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma det_smul_one_add_smul {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) (c r : K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det = c ^ 2 + c * r * A.trace + r ^ 2 * A.det := by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring

private lemma trace_smul_one_add_smul {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) (c r : K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).trace = 2 * c + r * A.trace := by simp [Matrix.trace_fin_two]; ring

private lemma mul_adj_fin_two {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) K) - A) = A.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma mul_smul_one_add_smul {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) (c₁ r₁ c₂ r₂ : K) :
    (c₁ • (1 : Matrix (Fin 2) (Fin 2) K) + r₁ • A) * (c₂ • (1 : Matrix (Fin 2) (Fin 2) K) + r₂ • A) =
      (c₁ * c₂ - r₁ * r₂ * A.det) • (1 : Matrix (Fin 2) (Fin 2) K) + (c₁ * r₂ + c₂ * r₁ + r₁ * r₂ * A.trace) • A := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma v_two_le_one {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) : Valued.v (2 : New.LocField u) ≤ 1 := by
  rw [show (2 : New.LocField u) = 1 + 1 by norm_num]; exact (Valuation.map_add _ _ _).trans (max_le (by simp) (by simp))

private lemma exists_scale_of_v_gt_one {E : Type*} [Field E] [NumberField E] {u : New.FinPlace E}
    {r π : New.LocField u} (hr : 1 < Valued.v r) (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    ∃ (m : ℕ) (s₀ : New.LocField u), 0 < m ∧ Valued.v s₀ = 1 ∧ s₀ * r = π⁻¹ ^ m := by
  have hr_ne : r ≠ 0 := fun h ↦ by simp [h] at hr
  have hπ_ne : π ≠ 0 := fun h ↦ (hπ ▸ WithZero.exp_ne_zero : Valued.v π ≠ 0) (by simp [h])
  obtain ⟨kr, hkr⟩ := WithZero.ne_zero_iff_exists.mp ((zero_lt_one.trans hr).ne')
  have hkr_pos : (0 : ℤ) < Multiplicative.toAdd kr :=
    WithZero.exp_lt_exp.mp (show (1 : WithZero (Multiplicative ℤ)) < kr by rw [hkr]; exact hr)
  set m := (Multiplicative.toAdd kr).toNat
  have hu_val : Valued.v (r * π ^ m) = 1 := by
    rw [Valuation.map_mul, map_pow, hπ, ← hkr]
    change WithZero.exp (Multiplicative.toAdd kr) * (WithZero.exp (-1 : ℤ)) ^ m = 1
    rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero]; congr 1; simp [m]; omega
  refine ⟨m, (r * π ^ m)⁻¹, by omega, by rw [map_inv₀, hu_val, inv_one], ?_⟩
  field_simp [hr_ne, hπ_ne]; rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero m hπ_ne)]

private lemma v_fst_le_one_of_v_det_le_one {E : Type*} [Field E] [NumberField E] {u : New.FinPlace E}
    {A : Matrix (Fin 2) (Fin 2) (New.LocField u)} (hAtr : Valued.v A.trace ≤ 1) (hAdet : Valued.v A.det ≤ 1)
    {c r : New.LocField u} (hr : Valued.v r ≤ 1)
    (hdet : Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • A).det ≤ 1) : Valued.v c ≤ 1 := by
  by_contra hc_gt; push Not at hc_gt
  have hc2 : Valued.v c < Valued.v (c ^ 2) := by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hc_gt) hc_gt
  have hcr : Valued.v (c * r * A.trace) < Valued.v (c ^ 2) := by
    rw [Valuation.map_mul, Valuation.map_mul]; exact (mul_le_of_le_one_right' hAtr).trans_lt ((mul_le_of_le_one_right' hr).trans_lt hc2)
  have hr2 : Valued.v (r ^ 2 * A.det) < Valued.v (c ^ 2) := by
    rw [Valuation.map_mul, map_pow]; exact (mul_le_one' (pow_le_one' hr 2) hAdet).trans_lt (hc_gt.trans hc2)
  have h12 : Valued.v (c ^ 2 + c * r * A.trace) = Valued.v (c ^ 2) := Valuation.map_add_eq_of_lt_left _ hcr
  rw [det_smul_one_add_smul, (Valuation.map_add_eq_of_lt_left _ (hr2.trans_eq h12.symm)).trans h12] at hdet
  exact not_lt_of_ge hdet (hc_gt.trans hc2)

private lemma elliptic_mat_v_trace_le_one {E : Type*} [Field E] [NumberField E] {u : New.FinPlace E}
    (A : Matrix (Fin 2) (Fin 2) (New.LocField u)) (hdet : Valued.v A.det ≤ 1)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - A.trace * μ + A.det ≠ 0) : Valued.v A.trace ≤ 1 := by
  by_contra hT_gt; push Not at hT_gt
  set T := A.trace; set D := A.det
  have hq_ne : (u.q : NNReal) ≠ 0 := by exact_mod_cast u.q_ne_zero
  have hq_gt : (1 : NNReal) < u.q := by exact_mod_cast u.one_lt_q
  set s : Set (New.LocField u) := {y | Valued.v y ≤ 1}
  have hs_complete : IsComplete s := by
    have hs_eq : s = Metric.closedBall (0 : New.LocField u) 1 := by
      ext y; simp only [s, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, NumberField.FinitePlace.norm_def]
      rw [show (1 : ℝ) = ((WithZeroMulInt.toNNReal hq_ne 1 : NNReal) : ℝ) by simp,
        NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]
    exact (hs_eq ▸ Metric.isClosed_closedBall).isComplete
  have hT_sub_val : ∀ y ∈ s, Valued.v (T - y) = Valued.v T := fun y hy ↦ by
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hy.trans_lt hT_gt)]
  let f : New.LocField u → New.LocField u := fun y ↦ D / (T - y)
  have hsf : Set.MapsTo f s s := fun y hy ↦ by
    change Valued.v (D / (T - y)) ≤ 1; rw [map_div₀, hT_sub_val y hy]; exact div_le_one_of_le₀ (hdet.trans hT_gt.le) zero_le
  let K : NNReal := (u.q : NNReal)⁻¹
  have hT_inv_norm : ‖T⁻¹‖ ≤ (K : ℝ) := by
    rw [NumberField.FinitePlace.norm_def]
    rcases eq_or_ne (Valued.v T⁻¹) 0 with h0 | hne
    · simp [h0]
    · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne
      have hlt : (k : WithZero (Multiplicative ℤ)) < (1 : Multiplicative ℤ) := by rw [hk, map_inv₀]; exact inv_lt_one_of_one_lt₀ hT_gt
      have hk_le : (k : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := WithZero.coe_le_coe.mpr (Int.le_sub_one_of_lt (WithZero.coe_lt_coe.mp hlt))
      refine NNReal.coe_le_coe.mpr ((WithZeroMulInt.toNNReal_strictMono hq_gt).monotone (hk ▸ hk_le) |>.trans_eq ?_)
      rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp)]; simp [K]
  have hD_norm : ‖D‖ ≤ 1 := by
    rw [NumberField.FinitePlace.norm_def, show (1 : ℝ) = ((WithZeroMulInt.toNNReal hq_ne 1 : NNReal) : ℝ) by simp]
    exact NNReal.coe_le_coe.mpr ((WithZeroMulInt.toNNReal_strictMono hq_gt).monotone hdet)
  have hTy_ne : ∀ y ∈ s, T - y ≠ 0 := fun y hy h ↦ (zero_lt_one.trans hT_gt).ne' (by simpa [h] using (hT_sub_val y hy).symm)
  have hf_lip : ContractingWith K (hsf.restrict f s s) := by
    refine ⟨inv_lt_one_of_one_lt₀ hq_gt, lipschitzWith_iff_dist_le_mul.mpr fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    have hdiff : f y₁ - f y₂ = D * (y₁ - y₂) / ((T - y₁) * (T - y₂)) := by dsimp only [f]; field_simp [hTy_ne y₁ hy₁, hTy_ne y₂ hy₂]; ring
    have hTy_norm : ∀ y ∈ s, ‖T - y‖ = ‖T‖ := fun y hy ↦ by rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def, hT_sub_val y hy]
    change ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖
    rw [hdiff, norm_div, norm_mul, norm_mul, hTy_norm y₁ hy₁, hTy_norm y₂ hy₂,
      show ‖D‖ * ‖y₁ - y₂‖ / (‖T‖ * ‖T‖) = (‖D‖ * (‖T⁻¹‖ * ‖T⁻¹‖)) * ‖y₁ - y₂‖ by rw [norm_inv]; ring]
    have hcoeff : ‖D‖ * (‖T⁻¹‖ * ‖T⁻¹‖) ≤ (K : ℝ) := (mul_le_mul hD_norm
      (mul_le_mul hT_inv_norm (hT_inv_norm.trans (inv_lt_one_of_one_lt₀ hq_gt).le) (norm_nonneg _) (NNReal.coe_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (by simp)
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  obtain ⟨μ, hμ_mem, hμ_fix, _, _⟩ := hf_lip.exists_fixedPoint' hs_complete hsf (x := (0 : New.LocField u)) (by simp [s]) (edist_ne_top _ _)
  exact hellip μ (by linear_combination (div_eq_iff (hTy_ne μ hμ_mem)).mp hμ_fix)

private lemma elliptic_linear_comb {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hellip : ∀ μ : K, μ ^ 2 - A.trace * μ + A.det ≠ 0) (c r : K) (hr : r ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det ≠ 0 ∧
      ∀ μ : K, μ ^ 2 - (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).trace * μ + (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det ≠ 0 := by
  have hdet_ne : ∀ c' : K, (c' • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det ≠ 0 := fun c' ↦ by
    rw [det_smul_one_add_smul, show c' ^ 2 + c' * r * A.trace + r ^ 2 * A.det =
      r ^ 2 * ((-c' / r) ^ 2 - A.trace * (-c' / r) + A.det) by field_simp [hr]; ring]
    exact mul_ne_zero (pow_ne_zero 2 hr) (hellip (-c' / r))
  refine ⟨hdet_ne c, fun μ ↦ ?_⟩
  rw [show μ ^ 2 - (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).trace * μ + (c • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det =
      ((c - μ) • (1 : Matrix (Fin 2) (Fin 2) K) + r • A).det by rw [trace_smul_one_add_smul, det_smul_one_add_smul, det_smul_one_add_smul]; ring]
  exact hdet_ne (c - μ)

private lemma elliptic_of_eq_smul_add {K : Type*} [Field K] {γ M : Matrix (Fin 2) (Fin 2) K}
    (hellip : ∀ μ : K, μ ^ 2 - γ.trace * μ + γ.det ≠ 0) {a π : K} {d : ℕ} (hπ : π ≠ 0)
    (heq : γ = a • (1 : Matrix (Fin 2) (Fin 2) K) + (π ^ d) • M) : ∀ μ : K, μ ^ 2 - M.trace * μ + M.det ≠ 0 := by
  have hM : M = (-((π⁻¹ ^ d) * a)) • (1 : Matrix (Fin 2) (Fin 2) K) + (π⁻¹ ^ d) • γ := by
    rw [heq, smul_add, smul_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hπ, one_pow, one_smul]; exact Matrix.ext fun i j ↦ by simp
  exact hM ▸ (elliptic_linear_comb γ hellip (-((π⁻¹ ^ d) * a)) (π⁻¹ ^ d) (pow_ne_zero d (inv_ne_zero hπ))).2

private lemma elliptic_comb_v_trace_le_one {E : Type*} [Field E] [NumberField E] {u : New.FinPlace E}
    (A : Matrix (Fin 2) (Fin 2) (New.LocField u)) (hellip : ∀ μ : New.LocField u, μ ^ 2 - A.trace * μ + A.det ≠ 0)
    (c r : New.LocField u) (hdet : Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • A).det ≤ 1) :
    Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • A).trace ≤ 1 := by
  by_cases hr : r = 0
  · subst hr; simp only [zero_smul, add_zero] at hdet ⊢
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, map_pow] at hdet
    rw [show (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u))).trace = 2 * c by simpa using trace_smul_one_add_smul A c 0, Valuation.map_mul]
    exact mul_le_one' (v_two_le_one u) ((pow_le_one_iff two_ne_zero).mp hdet)
  · exact elliptic_mat_v_trace_le_one _ hdet (elliptic_linear_comb A hellip c r hr).2

private lemma elliptic_comb_add_v_det_le_one {E : Type*} [Field E] [NumberField E] {u : New.FinPlace E}
    (A : Matrix (Fin 2) (Fin 2) (New.LocField u)) (hellip : ∀ μ : New.LocField u, μ ^ 2 - A.trace * μ + A.det ≠ 0)
    (c₁ r₁ c₂ r₂ : New.LocField u)
    (h₁ : Valued.v (c₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r₁ • A).det ≤ 1)
    (h₂ : Valued.v (c₂ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r₂ • A).det ≤ 1) :
    Valued.v (((c₁ + c₂) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (r₁ + r₂) • A).det) ≤ 1 := by
  suffices h : ∀ x₁ y₁ x₂ y₂ : New.LocField u, let t₁ := x₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + y₁ • A
      let t₂ := x₂ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + y₂ • A
      Valued.v t₁.det ≤ Valued.v t₂.det → Valued.v t₂.det ≤ 1 →
      Valued.v ((x₁ + x₂) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (y₁ + y₂) • A).det ≤ 1 by
    rcases le_total (Valued.v (c₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r₁ • A).det)
      (Valued.v (c₂ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r₂ • A).det) with hle | hle
    · exact h c₁ r₁ c₂ r₂ hle h₂
    · rw [add_comm c₁ c₂, add_comm r₁ r₂]; exact h c₂ r₂ c₁ r₁ hle h₁
  intro x₁ y₁ x₂ y₂ t₁ t₂ hle ht₂
  by_cases hdet2 : t₂.det = 0
  · have ht0 : ∀ x y : New.LocField u, (x • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + y • A).det = 0 → x = 0 ∧ y = 0 := by
      intro x y hxy; by_cases hy : y = 0
      · subst hy; simp at hxy; exact ⟨hxy, rfl⟩
      · exact absurd hxy (elliptic_linear_comb A hellip x y hy).1
    obtain ⟨hx₁, hy₁⟩ := ht0 x₁ y₁ ((Valuation.zero_iff Valued.v).mp (le_antisymm (hle.trans (by simp [hdet2])) zero_le))
    obtain ⟨hx₂, hy₂⟩ := ht0 x₂ y₂ hdet2; simp [hx₁, hy₁, hx₂, hy₂]
  · set s := (t₂.det)⁻¹ • ((t₂.trace • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) - t₂) * t₁)
    have hts : t₂ * s = t₁ := by dsimp only [s]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adj_fin_two, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hdet2, one_smul]
    obtain ⟨cs, rs, hs_eq⟩ : ∃ cs rs : New.LocField u, s = cs • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + rs • A := by
      have ht₂' : t₂.trace • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) - t₂ = (t₂.trace - x₂) • 1 + (-y₂) • A := by simp only [t₂, sub_smul, neg_smul]; abel
      dsimp only [s, t₁]; rw [ht₂', mul_smul_one_add_smul, smul_add, smul_smul, smul_smul]; exact ⟨_, _, rfl⟩
    have hdet_s : Valued.v s.det ≤ 1 := by
      have hm := congrArg Matrix.det hts; rw [Matrix.det_mul] at hm
      exact (mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr ((Valuation.zero_iff Valued.v).not.mpr hdet2))).mp
        ((by rw [← Valuation.map_mul, hm] : Valued.v t₂.det * Valued.v s.det = Valued.v t₁.det).trans_le (hle.trans_eq (mul_one _).symm))
    have htr_s : Valued.v s.trace ≤ 1 := by rw [hs_eq] at hdet_s ⊢; exact elliptic_comb_v_trace_le_one A hellip cs rs hdet_s
    have hdet_s1 : (s + 1).det = 1 + s.trace + s.det := by
      rw [show s + 1 = (1 : New.LocField u) • 1 + (1 : New.LocField u) • s by simp [add_comm], det_smul_one_add_smul]; ring
    rw [show (x₁ + x₂) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (y₁ + y₂) • A = t₂ * (s + 1) by
        rw [Matrix.mul_add, Matrix.mul_one, hts]; simp only [t₁, t₂, add_smul]; abel, Matrix.det_mul, Valuation.map_mul]
    exact mul_le_one' ht₂ (hdet_s1 ▸ (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le (by simp) htr_s)) hdet_s))

/-- An elliptic element `γ ∈ GL₂(F_u)` with unit determinant automatically has integral trace
(otherwise Hensel contraction splits its characteristic polynomial over `F_u`). -/
theorem elliptic_v_trace_le_one {u : New.FinPlace F} (γ : GL (Fin 2) (New.LocField u))
    (hdet : Valued.v γ.val.det = 1) (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0) :
    Valued.v γ.val.trace ≤ 1 := elliptic_mat_v_trace_le_one γ.val hdet.le hellip

/-- The centralizer of a regular matrix `γ ∈ GL₂(F_v)` (`tr(γ)^2 ≠ 4 det(γ)`) inside
`M₂(F_v)` is the 2-dimensional subalgebra `F_v · 1 + F_v · γ`. -/
theorem regular_centralizer_eq_span {v : New.FinPlace F} (γ : GL (Fin 2) (New.LocField v))
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) (t : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    t * γ.val = γ.val * t ↔ ∃ c r : New.LocField v, t = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) + r • γ.val := by
  constructor
  · intro hcomm
    have h00 : t 0 1 * γ.val 1 0 = γ.val 0 1 * t 1 0 := by have h := congrFun (congrFun hcomm 0) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
    have h01 : (t 0 0 - t 1 1) * γ.val 0 1 = (γ.val 0 0 - γ.val 1 1) * t 0 1 := by have h := congrFun (congrFun hcomm 0) 1; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
    have h10 : (t 0 0 - t 1 1) * γ.val 1 0 = (γ.val 0 0 - γ.val 1 1) * t 1 0 := by have h := congrFun (congrFun hcomm 1) 0; simp only [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination -h
    by_cases ha01 : γ.val 0 1 ≠ 0
    · refine ⟨t 0 0 - (t 0 1 / γ.val 0 1) * γ.val 0 0, t 0 1 / γ.val 0 1, Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp
      · field_simp [ha01]
      · field_simp [ha01]; linear_combination -h00
      · field_simp [ha01]; linear_combination -h01
    · push Not at ha01; by_cases ha10 : γ.val 1 0 ≠ 0
      · refine ⟨t 0 0 - (t 1 0 / γ.val 1 0) * γ.val 0 0, t 1 0 / γ.val 1 0, Matrix.ext fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp
        · field_simp [ha10]; linear_combination h00
        · field_simp [ha10]
        · field_simp [ha10]; linear_combination -h10
      · push Not at ha10
        have hdiag : γ.val 0 0 - γ.val 1 1 ≠ 0 := fun hd ↦ hreg <| by
          have h00_11 : γ.val 0 0 = γ.val 1 1 := sub_eq_zero.mp hd; simp only [Matrix.trace_fin_two, Matrix.det_fin_two, ha01, ha10, h00_11]; ring
        have ht01 : t 0 1 = 0 := (mul_eq_zero.mp (by rw [← h01, ha01, mul_zero])).resolve_left hdiag
        have ht10 : t 1 0 = 0 := (mul_eq_zero.mp (by rw [← h10, ha10, mul_zero])).resolve_left hdiag
        refine ⟨t 0 0 - ((t 0 0 - t 1 1) / (γ.val 0 0 - γ.val 1 1)) * γ.val 0 0, (t 0 0 - t 1 1) / (γ.val 0 0 - γ.val 1 1), Matrix.ext fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp [ha01, ha10, ht01, ht10]; field_simp [hdiag]; ring
  · rintro ⟨c, r, rfl⟩; simp [Matrix.add_mul, Matrix.mul_add]

/-- Maximal order generator for the quadratic field `F_u[γ] ⊆ M₂(F_u)`: writes an elliptic
unit-determinant `γ` as `a · 1 + π_u^d · M` where `𝓞_u · 1 + 𝓞_u · M` contains all elements
of `F_u[γ]` with integral trace and integral determinant. -/
theorem elliptic_exists_maximal_order_gen {u : New.FinPlace F}
    (γ : GL (Fin 2) (New.LocField u)) (hdet : Valued.v γ.val.det = 1) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0) :
    ∃ (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ),
      M * γ.val = γ.val * M ∧ Valued.v M.trace ≤ 1 ∧ Valued.v M.det ≤ 1 ∧ Valued.v a ≤ 1 ∧
      γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + ((New.uniformizer u).val ^ d) • M ∧
      (∀ c r : New.LocField u,
        Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).trace ≤ 1 →
        Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).det ≤ 1 → Valued.v c ≤ 1 ∧ Valued.v r ≤ 1) := by
  classical
  set π : New.LocField u := (New.uniformizer u).val; have hπ_val : Valued.v π = WithZero.exp (-1 : ℤ) := New.v_uniformizer u
  have hπ_ne : π ≠ 0 := (New.uniformizer u).ne_zero
  let P : ℕ → Prop := fun m ↦ ∃ x₀ : New.LocField u,
    Valued.v (x₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (π⁻¹ ^ m) • γ.val).trace ≤ 1 ∧
    Valued.v (x₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (π⁻¹ ^ m) • γ.val).det ≤ 1
  have hP0 : P 0 := ⟨0, by simp [elliptic_v_trace_le_one γ hdet hellip], by simp [hdet]⟩
  set Δ : New.LocField u := γ.val.trace ^ 2 - 4 * γ.val.det
  obtain ⟨kΔ, hkΔ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.zero_iff Valued.v).not.mpr (sub_ne_zero.mpr hreg))
  have hv4 : Valued.v (4 : New.LocField u) ≤ 1 := by rw [show (4 : New.LocField u) = 2 * 2 by norm_num, Valuation.map_mul]; exact mul_le_one' (v_two_le_one u) (v_two_le_one u)
  have hP_bd : ∀ m : ℕ, P m → m ≤ (-Multiplicative.toAdd kΔ).toNat := by
    rintro m ⟨x₀, htr, hdetm⟩; set t := x₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (π⁻¹ ^ m) • γ.val
    have hv_le : Valued.v ((π⁻¹ ^ m) ^ 2 * Δ) ≤ 1 := by
      rw [show (π⁻¹ ^ m) ^ 2 * Δ = t.trace ^ 2 - 4 * t.det by dsimp only [t, Δ]; rw [trace_smul_one_add_smul, det_smul_one_add_smul]; ring]
      exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' htr 2) (by rw [Valuation.map_mul]; exact mul_le_one' hv4 hdetm))
    have hvm : Valued.v ((π⁻¹ ^ m) ^ 2 * Δ) = WithZero.exp (2 * (m : ℤ) + Multiplicative.toAdd kΔ) := by
      rw [Valuation.map_mul, map_pow, map_pow, map_inv₀, hπ_val, ← hkΔ]
      change ((WithZero.exp (-1 : ℤ))⁻¹ ^ m) ^ 2 * WithZero.exp (Multiplicative.toAdd kΔ) = _
      rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp [mul_comm]
    rw [hvm, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv_le; omega
  set S := (Finset.range ((-Multiplicative.toAdd kΔ).toNat + 1)).filter P
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hP0⟩
  set d := S.max' ⟨0, h0S⟩; have hd_max : ∀ m, P m → m ≤ d := fun m hm ↦ Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bd m hm)), hm⟩)
  obtain ⟨x₀, hM_tr, hM_det⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  set M := x₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (π⁻¹ ^ d) • γ.val; set a := -(π ^ d * x₀)
  have hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (π ^ d) • M := by
    simp only [M, a, smul_add, smul_smul]; rw [← mul_pow, mul_inv_cancel₀ hπ_ne, one_pow, one_smul]; exact Matrix.ext fun i j ↦ by simp
  have ha_le : Valued.v a ≤ 1 := by
    by_contra ha_gt; push Not at ha_gt
    have ha2 : Valued.v a < Valued.v (a ^ 2) := by rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans ha_gt) ha_gt
    have hv1 : Valued.v (a ^ 2 - a * γ.val.trace + γ.val.det) ≤ 1 := by
      rw [← show ((π ^ d) • M).det = a ^ 2 - a * γ.val.trace + γ.val.det by rw [show (π ^ d) • M = (-a) • 1 + (1 : New.LocField u) • γ.val by rw [hγ_eq]; simp [neg_smul], det_smul_one_add_smul]; ring,
        Matrix.det_smul, Fintype.card_fin, Valuation.map_mul, map_pow, map_pow, hπ_val]
      exact mul_le_one' (pow_le_one' (pow_le_one' (WithZero.exp_le_exp.mpr (by omega)) d) 2) hM_det
    have h12 : Valued.v (a ^ 2 - a * γ.val.trace) = Valued.v (a ^ 2) := Valuation.map_sub_eq_of_lt_left _
      (by rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (elliptic_v_trace_le_one γ hdet hellip)).trans_lt ha2)
    rw [(Valuation.map_add_eq_of_lt_left _ ((hdet ▸ ha_gt.trans ha2).trans_eq h12.symm)).trans h12] at hv1; exact not_lt_of_ge hv1 (ha_gt.trans ha2)
  refine ⟨M, a, d, by simp [M, Matrix.add_mul, Matrix.mul_add], hM_tr, hM_det, ha_le, hγ_eq, fun c r htr hdet_cr ↦ ?_⟩
  have hr_le : Valued.v r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt; obtain ⟨m, s₀, hm_pos, hs₀_val, hs₀_r⟩ := exists_scale_of_v_gt_one hr_gt hπ_val
    set x₁ := s₀ * c + π⁻¹ ^ m * x₀
    have ht_eq : s₀ • (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M) = x₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + (π⁻¹ ^ (d + m)) • γ.val := by
      simp only [M, x₁, smul_add, smul_smul, pow_add]; exact Matrix.ext fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linear_combination hs₀_r * (x₀ * (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j + π⁻¹ ^ d * γ.val i j)
    have hPdm : P (d + m) := ⟨x₁, by rw [← ht_eq, Matrix.trace_smul, smul_eq_mul, Valuation.map_mul, hs₀_val, one_mul]; exact htr,
      by rw [← ht_eq, Matrix.det_smul, Fintype.card_fin, Valuation.map_mul, map_pow, hs₀_val, one_pow, one_mul]; exact hdet_cr⟩
    have := hd_max (d + m) hPdm; omega
  exact ⟨v_fst_le_one_of_v_det_le_one hM_tr hM_det hr_le hdet_cr, hr_le⟩

/-- When `γ` remains elliptic over the inert unramified extension `L_w`, `𝓞_w · 1 + 𝓞_w · ι(M)`
remains the full integral order `{t ∈ L_w[ι(γ)] | v_w(det t) ≤ 1}`. -/
theorem elliptic_order_maximal_over_unram {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (γ : GL (Fin 2) (New.LocField u))
    (hdet : Valued.v γ.val.det = 1) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (hellip_w : ∀ μ : New.LocField w,
      μ ^ 2 - New.locMap (algebraMap F L) hw γ.val.trace * μ + New.locMap (algebraMap F L) hw γ.val.det ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ)
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) (ha : Valued.v a ≤ 1)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + ((New.uniformizer u).val ^ d) • M)
    (hmax : ∀ c r : New.LocField u,
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).trace ≤ 1 →
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).det ≤ 1 → Valued.v c ≤ 1 ∧ Valued.v r ≤ 1) :
    ∀ c r : New.LocField w,
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r • M.map (New.locMap (algebraMap F L) hw)).det ≤ 1 →
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1 := by
  let _ := hdet; let _ := hreg; let _ := ha
  set ι := New.locMap (algebraMap F L) hw; set σ_loc := New.locMap σ.toRingHom hw_fix
  set π : New.LocField u := (New.uniformizer u).val; have hπ_ne : π ≠ 0 := (New.uniformizer u).ne_zero
  have hι_v : ∀ x : New.LocField u, Valued.v (ι x) = Valued.v x := unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
  have hσ_v : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z := unram_v_sigma σ hw_fix
  have hσ_ι : ∀ x : New.LocField u, σ_loc (ι x) = ι x := RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix)
  have hM_ellip : ∀ μ : New.LocField u, μ ^ 2 - M.trace * μ + M.det ≠ 0 := elliptic_of_eq_smul_add hellip hπ_ne hγ_eq
  set M_w := M.map ι; have hMw_tr : M_w.trace = ι M.trace := by simp [M_w, Matrix.trace_fin_two]
  have hMw_det : M_w.det = ι M.det := by simp [M_w, Matrix.det_fin_two]
  have hMw_tr_v : Valued.v M_w.trace ≤ 1 := by rw [hMw_tr, hι_v]; exact hM_tr
  have hMw_det_v : Valued.v M_w.det ≤ 1 := by rw [hMw_det, hι_v]; exact hM_det
  have hMw_ellip : ∀ μ : New.LocField w, μ ^ 2 - M_w.trace * μ + M_w.det ≠ 0 := by
    have hιπ_ne : ι π ≠ 0 := fun h ↦ hπ_ne (by simpa [hι_v] using congrArg Valued.v h)
    have hγw_eq : γ.val.map ι = ι a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π ^ d) • M_w := by
      refine Matrix.ext fun i j ↦ ?_; have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ ι (X i j)) hγ_eq
      dsimp only [M_w]; rw [Matrix.map_apply, h]; simp [Matrix.one_apply, map_pow]; split_ifs <;> simp
    exact elliptic_of_eq_smul_add (by simpa [Matrix.trace_fin_two, Matrix.det_fin_two] using hellip_w) hιπ_ne hγw_eq
  intro c r hdet_cr
  have hr_le : Valued.v r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt
    have hιπ_val : Valued.v (ι π) = WithZero.exp (-1 : ℤ) := by rw [hι_v]; exact New.v_uniformizer u
    have hιπ_ne : ι π ≠ 0 := fun h ↦ (hιπ_val ▸ WithZero.exp_ne_zero : Valued.v (ι π) ≠ 0) (by simp [h])
    obtain ⟨m, s₁, hm_pos, hs₁_val, hs₁_r⟩ := exists_scale_of_v_gt_one hr_gt hιπ_val
    set s₀ := s₁ * (ι π) ^ (m - 1); set c₀ := s₀ * c
    have hs₀_val : Valued.v s₀ ≤ 1 := by rw [Valuation.map_mul, hs₁_val, one_mul, map_pow, hιπ_val, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_le_exp]; simp
    have hs₀_r : s₀ * r = (ι π)⁻¹ := by
      have hpow : (ι π) ^ m = (ι π) ^ (m - 1) * ι π := by rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      calc s₀ * r = (s₁ * r) * (ι π) ^ (m - 1) := by dsimp only [s₀]; ring
        _ = (ι π)⁻¹ ^ m * (ι π) ^ (m - 1) := by rw [hs₁_r]
        _ = (ι π)⁻¹ := by rw [inv_pow, hpow]; field_simp [hιπ_ne]
    have ht₀_det : Valued.v (c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π)⁻¹ • M_w).det ≤ 1 := by
      rw [show c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π)⁻¹ • M_w = s₀ • (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r • M_w) by rw [smul_add, smul_smul, smul_smul, hs₀_r],
        Matrix.det_smul, Fintype.card_fin, Valuation.map_mul, map_pow]; exact mul_le_one' (pow_le_one' hs₀_val 2) hdet_cr
    have ht₁_det : Valued.v (σ_loc c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π)⁻¹ • M_w).det ≤ 1 := by
      rw [show (σ_loc c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π)⁻¹ • M_w).det = σ_loc (c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π)⁻¹ • M_w).det by
          simp only [det_smul_one_add_smul, map_add, map_mul, map_pow, map_inv₀, hMw_tr, hMw_det, hσ_ι], hσ_v]; exact ht₀_det
    have ht₀_neg : Valued.v ((-c₀) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (-(ι π)⁻¹) • M_w).det ≤ 1 := by
      rw [show (-c₀) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (-(ι π)⁻¹) • M_w = (-1 : New.LocField w) • (c₀ • 1 + (ι π)⁻¹ • M_w) by simp [neg_smul], Matrix.det_smul, Fintype.card_fin, Valuation.map_mul]; simpa using ht₀_det
    have hdiff_v : Valued.v (σ_loc c₀ - c₀) ≤ 1 := by
      have h2 : Valued.v ((σ_loc c₀ - c₀) ^ 2) ≤ 1 := by simpa [sub_eq_add_neg, det_smul_one_add_smul] using elliptic_comb_add_v_det_le_one M_w hMw_ellip (σ_loc c₀) (ι π)⁻¹ (-c₀) (-(ι π)⁻¹) ht₁_det ht₀_neg
      rw [map_pow] at h2; exact (pow_le_one_iff two_ne_zero).mp h2
    obtain ⟨x, hx⟩ := unram_additive_hilbert90_int hw hp hdeg hw_inert σ hσ_ord hw_fix hdiff_v; set δ := c₀ - ι x
    have hδ_neg : Valued.v ((-δ) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (0 : New.LocField w) • M_w).det ≤ 1 := by
      rw [zero_smul, add_zero, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, map_pow]; simpa using pow_le_one' hx 2
    have hx_det_u : Valued.v (x • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + π⁻¹ • M).det ≤ 1 := by
      rw [← hι_v, show ι (x • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + π⁻¹ • M).det = ((ι x) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + (ι π)⁻¹ • M_w).det by
          simp only [det_smul_one_add_smul, map_add, map_mul, map_pow, map_inv₀, hMw_tr, hMw_det]]
      simpa [δ, sub_eq_add_neg] using elliptic_comb_add_v_det_le_one M_w hMw_ellip c₀ (ι π)⁻¹ (-δ) 0 ht₀_det hδ_neg
    have hπ_inv_le := (hmax x π⁻¹ (elliptic_comb_v_trace_le_one M hM_ellip x π⁻¹ hx_det_u) hx_det_u).2
    rw [map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hπ_inv_le; omega
  exact ⟨v_fst_le_one_of_v_det_le_one hMw_tr_v hMw_det_v hr_le hdet_cr, hr_le⟩

end UnramEllipticOrder

end Lib.HilbertGalois.BaseChange
