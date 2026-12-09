module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Unit Trace Gap and AM-GM + Bernoulli Norm-Domination (`M2a` Part 1b)

Proves:
1. `unitTraceGap`: uniform trace gap `c_U > 0` with `g + c_U ≤ ∑_w σ_w(u)` for all `u ∈ U \ {1}`.
2. `exists_norm_domination_params`: for any `μ ∈ PosSupport M_hi \ {0}` and large-norm `ν` whose
   ray approximates `μ`, `ν' := ν - μ` satisfies `2^{-g} N(ν) ≤ N(ν') < N(ν)` and
   `N(ν) < N(ν' + ν_y)` for every `ν_y ∈ (U · μ \ {μ}) ∪ {N(ν_y) > N(μ)}`.
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section UnitGapAndDomination

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Uniform trace gap for totally positive units: `∃ c_U > 0` such that every `u ∈ U \ {1}`
satisfies `g + c_U ≤ ∑_w σ_w(u)`. -/
theorem unitTraceGap (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) :
    ∃ c_U : ℝ, 0 < c_U ∧ ∀ u ∈ U, u ≠ 1 →
      (Fintype.card (InfinitePlace F) : ℝ) + c_U ≤
        ∑ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) := by
  classical
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hsum_gt (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
      (hne : u ≠ 1) : (g : ℝ) < ∑ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) := by
    have hpos (w : InfinitePlace F) : 0 < realEmb w ((u : 𝓞 F) : F) :=
      NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu) w
        (IsTotallyReal.isReal w)
    have hge := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : InfinitePlace F ↦ (1 : ℝ) / g) (fun w ↦ realEmb w ((u : 𝓞 F) : F))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, g, hg_pos.ne'])
      (fun w _ ↦ (hpos w).le)
    have hprod1 : ∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) ^ ((1 : ℝ) / g) = 1 := by
      rw [← finset_prod_rpow _ _ _ (fun w _ ↦ (hpos w).le),
        prod_realEmb_totPosUnit_eq_one hu, Real.one_rpow]
    rw [hprod1, ← Finset.mul_sum, one_div, inv_mul_eq_div, le_div_iff₀ hg_pos, one_mul] at hge
    refine lt_of_le_of_ne hge fun heq ↦ hne ?_
    have heq' : ∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) ^ ((1 : ℝ) / g) =
        ∑ w : InfinitePlace F, (1 / (g : ℝ)) * realEmb w ((u : 𝓞 F) : F) := by
      rw [hprod1, ← Finset.mul_sum, ← heq, one_div, inv_mul_cancel₀ hg_pos.ne']
    have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
      (fun _ : InfinitePlace F ↦ (1 : ℝ) / g) (fun w ↦ realEmb w ((u : 𝓞 F) : F))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, g, hg_pos.ne'])
      (fun w _ ↦ (hpos w).le)).mp heq'
    have hval1 : ∀ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) = 1 := fun w ↦ by
      have hsum_eq : ∑ k : InfinitePlace F, realEmb k ((u : 𝓞 F) : F) =
          (g : ℝ) * realEmb w ((u : 𝓞 F) : F) := by
        rw [Finset.sum_congr rfl fun k _ ↦ (hconst w (Finset.mem_univ w) k (Finset.mem_univ k)).symm,
          Finset.sum_const, nsmul_eq_mul]; rfl
      exact mul_left_cancel₀ hg_pos.ne' (hsum_eq.symm.trans (heq.symm.trans (mul_one _).symm))
    have w0 : InfinitePlace F := (Fintype.card_pos_iff.mp (by exact_mod_cast hg_pos)).some
    have h1 : realEmb w0 ((u : 𝓞 F) : F) = realEmb w0 ((1 : 𝓞 F) : F) := by simp [hval1 w0]
    exact Units.ext ((IsFractionRing.injective (𝓞 F) F) ((realEmb w0).injective h1))
  let S : Set (𝓞 F)ˣ :=
    {u | u ∈ U ∧ u ≠ 1 ∧ ∑ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) ≤ (g : ℝ) + 1}
  have hS_fin : S.Finite := by
    refine ((Embeddings.finite_of_norm_le F ℂ ((g : ℝ) + 1)).preimage
      (f := fun u : (𝓞 F)ˣ ↦ ((u : 𝓞 F) : F))
      (fun a _ b _ h ↦ Units.ext ((IsFractionRing.injective (𝓞 F) F) h))).subset ?_
    rintro u ⟨huU, -, hle⟩
    refine ⟨(u : 𝓞 F).2, fun φ ↦ ?_⟩
    let w : InfinitePlace F := InfinitePlace.mk φ
    have hpos : 0 < realEmb w ((u : 𝓞 F) : F) :=
      NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp (hU huU))
        w (IsTotallyReal.isReal w)
    have hnorm : ‖φ ((u : 𝓞 F) : F)‖ = realEmb w ((u : 𝓞 F) : F) := by
      change w ((u : 𝓞 F) : F) = _
      rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs]
      exact abs_of_pos hpos
    rw [hnorm]
    exact (Finset.single_le_sum (fun w' _ ↦
      (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp (hU huU))
        w' (IsTotallyReal.isReal w')).le) (Finset.mem_univ w)).trans hle
  by_cases hSne : hS_fin.toFinset.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hS_fin.toFinset.exists_min_image
      (fun u ↦ ∑ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) - (g : ℝ)) hSne
    have hu₀S := hS_fin.mem_toFinset.mp hu₀
    refine ⟨min 1 (∑ w : InfinitePlace F, realEmb w ((u₀ : 𝓞 F) : F) - g),
      lt_min one_pos (sub_pos.mpr (hsum_gt u₀ (hU hu₀S.1) hu₀S.2.1)), fun u huU hne ↦ ?_⟩
    by_cases hle : ∑ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) ≤ (g : ℝ) + 1
    · have := hmin u (hS_fin.mem_toFinset.mpr ⟨huU, hne, hle⟩)
      linarith [min_le_right (1 : ℝ) (∑ w : InfinitePlace F, realEmb w ((u₀ : 𝓞 F) : F) - g)]
    · linarith [min_le_left (1 : ℝ) (∑ w : InfinitePlace F, realEmb w ((u₀ : 𝓞 F) : F) - g)]
  · refine ⟨1, one_pos, fun u huU hne ↦ ?_⟩
    by_contra! hlt
    exact hSne ⟨u, hS_fin.mem_toFinset.mpr ⟨huU, hne, hlt.le⟩⟩

private lemma prod_add_ge_first_order {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∏ i ∈ s, a i + ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j ≤ ∏ i ∈ s, (a i + b i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, Finset.erase_insert hk]
    have hak : 0 ≤ a k := ha k (Finset.mem_insert_self _ _)
    have hbk : 0 ≤ b k := hb k (Finset.mem_insert_self _ _)
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hb i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hj)))
    have herase : ∑ i ∈ s, b i * ∏ j ∈ (insert k s).erase i, a j =
        a k * ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : k ≠ i := fun h ↦ hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hk])]
      ring
    rw [herase]
    nlinarith

private lemma one_sub_pow_ge (n : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg x]

/-- **Uniform AM-GM + Bernoulli Norm-Domination Lemma (`M2a`):**
Given a multiplicative norm gap `r_gap > 1`, there exist `ε ∈ (0, 1/2)` and `t₀ > 0` depending
ONLY on `(F, U, r_gap)` (independent of `M_hi` and `μ`) such that whenever
`μ, ν ∈ PosSupport M_hi \ {0}` satisfy `t := (N(μ)/N(ν))^{1/g} ≤ t₀` and
`∀ w, (1 - ε) t ≤ σ_w(μ)/σ_w(ν) ≤ (1 + ε) t`, the difference `ν' := ν - μ` lies in `PosSupport M_hi`,
satisfies `2^{-g} N(ν) ≤ N(ν') < N(ν)`, and strictly increases norm against every
`ν_y ∈ (U · μ \ {μ}) ∪ {N(ν_y) ≥ r_gap · N(μ)}`. -/
theorem exists_norm_domination_params (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (r_gap : ℝ) (hr_gap : 1 < r_gap) :
    ∃ ε t₀ : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < t₀ ∧ (1 + ε) * t₀ ≤ 1 / 2 ∧
      ∀ (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (μ : PosSupport M_hi), μ ≠ PosSupport.zero M_hi →
      ∀ (ν : PosSupport M_hi), ν ≠ PosSupport.zero M_hi →
        let t := (posNormReal μ / posNormReal ν) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
        t ≤ t₀ →
        (∀ w : InfinitePlace F, (1 - ε) * t ≤ realEmb w μ.1 / realEmb w ν.1 ∧
          realEmb w μ.1 / realEmb w ν.1 ≤ (1 + ε) * t) →
        ∃ ν' : PosSupport M_hi, ν'.1 = ν.1 - μ.1 ∧ ν' ≠ PosSupport.zero M_hi ∧
          (1 / 2 : ℝ) ^ Fintype.card (InfinitePlace F) * posNormReal ν ≤ posNormReal ν' ∧
          posNormInt M_hi ν' < posNormInt M_hi ν ∧
          ∀ (ν_y : PosSupport M_hi), ν_y ≠ PosSupport.zero M_hi →
            ((∃ u : U, PosSupport.smulUnit u.1 (hU u.2) μ = ν_y ∧ ν_y ≠ μ) ∨
              r_gap * posNormReal μ ≤ posNormReal ν_y) →
            posNormInt M_hi ν < posNormInt M_hi (PosSupport.add ν' ν_y) := by
  classical
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos_nat : 0 < g := by
    rw [show g = Fintype.card (InfinitePlace F) from rfl, card_infinitePlace_eq_finrank]
    exact Module.finrank_pos
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos_nat
  obtain ⟨c_U, hcU_pos, hcU⟩ := unitTraceGap U hU
  let c_gap : ℝ := (g : ℝ) * (r_gap ^ (1 / (g : ℝ)) - 1)
  have hc_gap_pos : 0 < c_gap :=
    mul_pos hg_pos (sub_pos.mpr (Real.one_lt_rpow hr_gap (by positivity)))
  let δ : ℝ := min c_U c_gap
  have hδ_pos : 0 < δ := lt_min hcU_pos hc_gap_pos
  let ε : ℝ := min (1 / 4) (δ / (4 * (g : ℝ) + 2 * δ))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_gap : (g : ℝ) * (1 + ε) < (1 - ε) * ((g : ℝ) + δ) := by
    have hmul : ε * (4 * (g : ℝ) + 2 * δ) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  let margin : ℝ := (1 - ε) * ((g : ℝ) + δ) - (g : ℝ) * (1 + ε)
  have hmargin : 0 < margin := sub_pos.mpr hε_gap
  let t₀ : ℝ := min (1 / (2 * (1 + ε))) (margin / (2 * ((g : ℝ) + 1) * (1 + ε) * ((g : ℝ) + δ)))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀_half : (1 + ε) * t₀ ≤ 1 / 2 := by
    have h1ε : (1 + ε : ℝ) ≠ 0 := by linarith
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans_eq (by field_simp [h1ε])
  refine ⟨ε, t₀, hε_pos, hε_lt, ht₀_pos, ht₀_half, fun M_hi μ hμ ν hν ht_le happrox ↦ ?_⟩
  let t : ℝ := (posNormReal μ / posNormReal ν) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
  change t ≤ t₀ at ht_le
  change ∀ w : InfinitePlace F, (1 - ε) * t ≤ realEmb w μ.1 / realEmb w ν.1 ∧
    realEmb w μ.1 / realEmb w ν.1 ≤ (1 + ε) * t at happrox
  have hν_pos (w : InfinitePlace F) : 0 < realEmb w ν.1 := realEmb_pos_of_posSupport_ne_zero hν w
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos (posNormReal_pos hμ) (posNormReal_pos hν)) _
  have hβ_le (w : InfinitePlace F) : realEmb w μ.1 / realEmb w ν.1 ≤ 1 / 2 :=
    (happrox w).2.trans ((mul_le_mul_of_nonneg_left ht_le (by linarith)).trans ht₀_half)
  have hsub_pos (w : InfinitePlace F) : (1 / 2 : ℝ) * realEmb w ν.1 ≤ realEmb w (ν.1 - μ.1) := by
    rw [map_sub]
    linarith [(div_le_iff₀ (hν_pos w)).mp (hβ_le w)]
  have hν'_totPos : NumberField.IsTotallyPositive (ν.1 - μ.1) :=
    NumberField.isTotallyPositive_iff.mpr fun w _ ↦
      lt_of_lt_of_le (mul_pos (by norm_num) (hν_pos w)) (hsub_pos w)
  let ν' : PosSupport M_hi := ⟨ν.1 - μ.1, Submodule.sub_mem _ ν.2.1 μ.2.1, Or.inr hν'_totPos⟩
  have hν'_ne : ν' ≠ PosSupport.zero M_hi := fun h0 ↦ by
    have w0 : InfinitePlace F := Classical.arbitrary _
    have hpos0 := NumberField.isTotallyPositive_iff.mp hν'_totPos w0 (IsTotallyReal.isReal w0)
    have hval : ν.1 - μ.1 = 0 := congrArg Subtype.val h0
    rw [hval, map_zero] at hpos0
    exact lt_irrefl 0 hpos0
  have hν'_norm_ge : (1 / 2 : ℝ) ^ g * posNormReal ν ≤ posNormReal ν' := by
    rw [posNormReal, posNormReal, show (1 / 2 : ℝ) ^ g = ∏ _ : InfinitePlace F, (1 / 2 : ℝ) by
      simp [g], ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ ↦ mul_nonneg (by norm_num) (hν_pos w).le)
      (fun w _ ↦ hsub_pos w)
  have hν'_norm_lt : posNormInt M_hi ν' < posNormInt M_hi ν := by
    rw [posNormInt_lt_iff]
    have hge := posNormReal_add_ge ν' μ
    rw [show PosSupport.add ν' μ = ν from Subtype.ext (sub_add_cancel ν.1 μ.1)] at hge
    linarith [posNormReal_pos hμ]
  refine ⟨ν', rfl, hν'_ne, hν'_norm_ge, hν'_norm_lt, fun ν_y hνy hcase ↦ ?_⟩
  rw [posNormInt_lt_iff]
  let β (w : InfinitePlace F) : ℝ := realEmb w μ.1 / realEmb w ν.1
  let α (w : InfinitePlace F) : ℝ := realEmb w ν_y.1 / realEmb w ν.1
  have hα_pos (w : InfinitePlace F) : 0 < α w :=
    div_pos (realEmb_pos_of_posSupport_ne_zero hνy w) (hν_pos w)
  have hsum_α : (1 - ε) * ((g : ℝ) + δ) * t ≤ ∑ w : InfinitePlace F, α w := by
    rcases hcase with ⟨u, hu_eq, hne_μ⟩ | hgt_int
    · have hu_ne1 : u.1 ≠ 1 := fun h1 ↦ hne_μ (by
        rw [← hu_eq]; exact Subtype.ext (by simp [PosSupport.smulUnit, h1]))
      have htr := hcU u.1 u.2 hu_ne1
      have hterm (w : InfinitePlace F) :
          (1 - ε) * t * realEmb w ((u.1 : 𝓞 F) : F) ≤ α w := by
        have hu_pos : 0 < realEmb w ((u.1 : 𝓞 F) : F) :=
          NumberField.isTotallyPositive_iff.mp
            (NumberField.mem_totallyPositiveIntegerUnits.mp (hU u.2)) w (IsTotallyReal.isReal w)
        have hαw : α w = realEmb w ((u.1 : 𝓞 F) : F) * β w := by
          dsimp only [α, β]; rw [← hu_eq]; simp [PosSupport.smulUnit, mul_div_assoc]
        rw [hαw, mul_comm (realEmb w ((u.1 : 𝓞 F) : F))]
        exact mul_le_mul_of_nonneg_right (happrox w).1 hu_pos.le
      have h1ε_nn : 0 ≤ 1 - ε := by linarith
      have htr' : (g : ℝ) + c_U ≤ ∑ w : InfinitePlace F, realEmb w ((u.1 : 𝓞 F) : F) := htr
      calc (1 - ε) * ((g : ℝ) + δ) * t
          ≤ (1 - ε) * ((g : ℝ) + c_U) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by linarith [min_le_left c_U c_gap]) h1ε_nn) ht_pos.le
        _ = (1 - ε) * t * ((g : ℝ) + c_U) := by ring
        _ ≤ (1 - ε) * t * ∑ w : InfinitePlace F, realEmb w ((u.1 : 𝓞 F) : F) :=
            mul_le_mul_of_nonneg_left htr' (mul_nonneg h1ε_nn ht_pos.le)
        _ = ∑ w : InfinitePlace F, (1 - ε) * t * realEmb w ((u.1 : 𝓞 F) : F) := by rw [Finset.mul_sum]
        _ ≤ ∑ w : InfinitePlace F, α w := Finset.sum_le_sum fun w _ ↦ hterm w
    · have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : InfinitePlace F ↦ (1 : ℝ) / g) α
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, g, hg_pos.ne'])
        (fun w _ ↦ (hα_pos w).le)
      have hprod_α : ∏ w : InfinitePlace F, α w = posNormReal ν_y / posNormReal ν := by
        simp only [α, Finset.prod_div_distrib, posNormReal]
      rw [← finset_prod_rpow _ _ _ (fun w _ ↦ (hα_pos w).le), hprod_α, ← Finset.mul_sum,
        one_div, inv_mul_eq_div, le_div_iff₀ hg_pos] at hamgm
      have hratio_ge : r_gap * (posNormReal μ / posNormReal ν) ≤
          posNormReal ν_y / posNormReal ν := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hgt_int (posNormReal_pos hν).le
      have hratio_nn : 0 ≤ posNormReal μ / posNormReal ν :=
        div_nonneg (posNormReal_nonneg _) (posNormReal_nonneg _)
      have hr_nn : 0 ≤ r_gap := by linarith
      have hrpow_ge := Real.rpow_le_rpow (mul_nonneg hr_nn hratio_nn) hratio_ge
        (by positivity : (0 : ℝ) ≤ 1 / g)
      rw [Real.mul_rpow hr_nn hratio_nn] at hrpow_ge
      have hstep : ((g : ℝ) + c_gap) * t ≤ ∑ w : InfinitePlace F, α w := by
        have heq : (g : ℝ) + c_gap = (g : ℝ) * r_gap ^ (1 / (g : ℝ)) := by
          dsimp only [c_gap]; ring
        rw [heq, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hrpow_ge hg_pos.le).trans
          (by simpa [mul_comm, one_div] using hamgm)
      have hδ_le : δ ≤ c_gap := min_le_right c_U c_gap
      have h1_le : (1 - ε) * ((g : ℝ) + δ) ≤ (g : ℝ) + c_gap := by nlinarith
      exact (mul_le_mul_of_nonneg_right h1_le ht_pos.le).trans hstep
  have hquot : posNormReal (PosSupport.add ν' ν_y) / posNormReal ν =
      ∏ w : InfinitePlace F, (1 - β w + α w) := by
    rw [posNormReal, posNormReal, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hnw : realEmb w ν.1 ≠ 0 := (hν_pos w).ne'
    have hadd_val : (PosSupport.add ν' ν_y).1 = (ν.1 - μ.1) + ν_y.1 := rfl
    rw [hadd_val, map_add, map_sub]; dsimp only [α, β]; field_simp [hnw]
  rw [← one_lt_div (posNormReal_pos hν), hquot]
  let x : ℝ := (1 + ε) * t
  have hx_nn : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht_le (by linarith)).trans ht₀_half
  have h1bx (w : InfinitePlace F) : 1 - x ≤ 1 - β w := by linarith [(happrox w).2]
  have h1x_pos : 0 < 1 - x := by linarith
  have hstep1 := prod_add_ge_first_order Finset.univ
    (a := fun w ↦ 1 - β w) (b := α) (fun w _ ↦ by linarith [h1bx w]) (fun w _ ↦ (hα_pos w).le)
  have hprod_ge : (1 - x) ^ g ≤ ∏ w : InfinitePlace F, (1 - β w) := by
    rw [show (1 - x) ^ g = ∏ _ : InfinitePlace F, (1 - x) by simp [g]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ h1x_pos.le) (fun w _ ↦ h1bx w)
  have herase_ge (w : InfinitePlace F) :
      (1 - x) ^ (g - 1) ≤ ∏ w' ∈ Finset.univ.erase w, (1 - β w') := by
    have hcard : (Finset.univ.erase w).card = g - 1 := by simp [g]
    rw [show (1 - x) ^ (g - 1) = ∏ _ ∈ Finset.univ.erase w, (1 - x) by simp [hcard]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ h1x_pos.le) (fun w' _ ↦ h1bx w')
  have hsum_ge : (1 - x) ^ (g - 1) * ∑ w : InfinitePlace F, α w ≤
      ∑ w : InfinitePlace F, α w * ∏ w' ∈ Finset.univ.erase w, (1 - β w') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (herase_ge w) (hα_pos w).le
  have hb1 := one_sub_pow_ge g (by linarith : x ≤ 1)
  have hb2 := one_sub_pow_ge (g - 1) (by linarith : x ≤ 1)
  have hgm1_le : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) + 1 := by
    have : g - 1 ≤ g + 1 := by omega
    exact_mod_cast this
  have ht_bound : ((g : ℝ) + 1) * (1 + ε) * ((g : ℝ) + δ) * t ≤ margin / 2 := by
    have hmul := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 2 * ((g : ℝ) + 1) * (1 + ε) * ((g : ℝ) + δ))).mp (ht_le.trans (min_le_right _ _))
    linarith
  have hlin : 1 < (1 - (g : ℝ) * x) + (1 - ((g - 1 : ℕ) : ℝ) * x) * ((1 - ε) * ((g : ℝ) + δ) * t) := by
    have hprod_err : ((g - 1 : ℕ) : ℝ) * x * ((1 - ε) * ((g : ℝ) + δ) * t) ≤ (margin / 2) * t := by
      have h1 : ((g - 1 : ℕ) : ℝ) * x ≤ ((g : ℝ) + 1) * ((1 + ε) * t) :=
        mul_le_mul_of_nonneg_right hgm1_le hx_nn
      have h2 : (1 - ε) * ((g : ℝ) + δ) ≤ (g : ℝ) + δ := by nlinarith
      have h3 : ((g - 1 : ℕ) : ℝ) * x * ((1 - ε) * ((g : ℝ) + δ)) ≤
          ((g : ℝ) + 1) * ((1 + ε) * t) * ((g : ℝ) + δ) :=
        mul_le_mul h1 h2 (by nlinarith) (by positivity)
      have h4 : ((g : ℝ) + 1) * ((1 + ε) * t) * ((g : ℝ) + δ) ≤ margin / 2 := by linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h3.trans h4) ht_pos.le
    have heq_lin : (1 - (g : ℝ) * x) + (1 - ε) * ((g : ℝ) + δ) * t = 1 + margin * t := by
      dsimp only [x, margin]; ring
    nlinarith
  have hmono : (1 - ((g - 1 : ℕ) : ℝ) * x) * ((1 - ε) * ((g : ℝ) + δ) * t) ≤
      (1 - x) ^ (g - 1) * ∑ w : InfinitePlace F, α w :=
    mul_le_mul hb2 hsum_α (mul_nonneg (mul_nonneg (by linarith) (by positivity)) ht_pos.le)
      (pow_nonneg h1x_pos.le _)
  linarith

end UnitGapAndDomination

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
