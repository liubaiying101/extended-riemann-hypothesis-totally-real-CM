module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
import Lib.AlgebraicGeometry.Degeneration.UnitsLaurentTate
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Wiener–Hopf Unit Factorization and Section Gluing on Overlapping Polyannuli

* `unit_factor_monomial_one_add`: factors any unit on a polyannulus as a dominant monomial times
  `1 + ξ` with `ξ.coeff 0 = 0` and `‖ξ‖ < 1`.
* `PolyannulusRadii.glueOverlap`, `PolyannulusRadii.glueUnion`,
  `exists_unit_factorization_polyannulus`, and `glue_polyannulus_of_restrict_eq`:
  Wiener–Hopf / Birkhoff unit factorization and section gluing on overlapping polyannuli (BL84 Lemma 2.5).
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

/-- Factor a polyannulus unit as `monomial r m₀ c * (1 + ξ)` with `ξ.coeff 0 = 0` and `‖ξ‖ < 1`. -/
theorem unit_factor_monomial_one_add {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g} (u : (Polyannulus K g r)ˣ) :
    ∃ (m₀ : Fin g → ℤ) (c : Kˣ) (ξ : Polyannulus K g r),
      (u : Polyannulus K g r) = Polyannulus.monomial r m₀ (c : K) * (1 + ξ) ∧
        ξ.coeff 0 = 0 ∧ ‖ξ‖ < 1 := by
  obtain ⟨m₀, ⟨hm₀_ne, hdom⟩, _⟩ := Polyannulus.exists_dominant_of_isUnit u.isUnit
  let c : Kˣ := Units.mk0 ((u : Polyannulus K g r).coeff m₀) hm₀_ne
  let v : Polyannulus K g r := Polyannulus.monomial r (-m₀) (c⁻¹ : Kˣ).val * (u : Polyannulus K g r)
  let ξ : Polyannulus K g r := v - 1
  have hv_coeff (m : Fin g → ℤ) : v.coeff m = (c⁻¹ : Kˣ).val * (u : Polyannulus K g r).coeff (m + m₀) := by
    change (Polyannulus.monomial r (-m₀) (c⁻¹ : Kˣ).val * (u : Polyannulus K g r)).coeff m = _
    rw [Polyannulus.mul_coeff, tsum_eq_single (-m₀) fun a ha ↦ by simp [ha]]; simp [sub_neg_eq_add]
  have hξ0 : ξ.coeff 0 = 0 := by
    change v.coeff 0 - (1 : Polyannulus K g r).coeff 0 = 0
    rw [hv_coeff, zero_add, ← Polyannulus.monomial_zero_one, Polyannulus.monomial_coeff]
    simp [c, inv_mul_cancel₀ hm₀_ne]
  have hξ_norm : ‖ξ‖ < 1 := by
    obtain ⟨m₁, hm₁⟩ := Polyannulus.exists_norm_coeff_mul_weight_eq_norm ξ
    rw [← hm₁]
    rcases eq_or_ne m₁ 0 with rfl | hm₁0
    · simp [hξ0]
    · have hξm : ξ.coeff m₁ = (c⁻¹ : Kˣ).val * (u : Polyannulus K g r).coeff (m₁ + m₀) := by
        change v.coeff m₁ - (1 : Polyannulus K g r).coeff m₁ = _
        rw [← Polyannulus.monomial_zero_one, Polyannulus.monomial_coeff]
        simp [hm₁0, hv_coeff]
      let ρ : Fin g → ℝ := fun j ↦ if 0 ≤ m₁ j then r.R j else r.ρ j
      have hρ : ∀ j, r.ρ j ≤ ρ j ∧ ρ j ≤ r.R j := fun j ↦ by
        dsimp [ρ]; split_ifs; exacts [⟨r.le j, le_rfl⟩, ⟨le_rfl, r.le j⟩]
      have hρpos : ∀ j, 0 < ρ j := fun j ↦ (r.pos j).trans_le (hρ j).1
      have hw_eq : polyannulusWeight r.ρ r.R m₁ = polyannulusWeight ρ ρ m₁ := by
        simp [polyannulusWeight, ρ]
      have hlt := hdom ρ hρ (m₁ + m₀) (by simpa using hm₁0)
      rw [polyannulusWeight_add_eq_of_eq hρpos m₁ m₀, ← mul_assoc,
        mul_lt_mul_iff_left₀ (polyannulusWeight_pos hρpos (fun _ ↦ le_rfl) m₀)] at hlt
      rw [hξm, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hw_eq, mul_assoc,
        inv_mul_lt_iff₀ (norm_pos_iff.mpr c.ne_zero), mul_one]
      exact hlt
  refine ⟨m₀, c, ξ, ?_, hξ0, hξ_norm⟩
  rw [add_sub_cancel]; dsimp [v]
  rw [← mul_assoc, Polyannulus.monomial_mul, add_neg_cancel, Units.val_inv_eq_inv_val,
    mul_inv_cancel₀ c.ne_zero, Polyannulus.monomial_zero_one, one_mul]

namespace PolyannulusRadii
/-- Overlapping intersection of two adjacent polyannuli `r₁` and `r₂` meeting at `r₁.R i = r₂.ρ i`. -/
def glueOverlap {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) : PolyannulusRadii g where
  ρ := r₂.ρ
  R := r₁.R
  pos := r₂.pos
  le j := by
    by_cases hj : j = i
    · subst hj; exact h.symm.le
    · rw [← (hneq j hj).1]; exact r₁.le j

/-- Union of two adjacent polyannuli `r₁` and `r₂` meeting at `r₁.R i = r₂.ρ i`. -/
def glueUnion {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) : PolyannulusRadii g where
  ρ := r₁.ρ
  R := r₂.R
  pos := r₁.pos
  le j := by
    by_cases hj : j = i
    · subst hj; exact (r₁.le j).trans (h.le.trans (r₂.le j))
    · rw [(hneq j hj).1]; exact r₂.le j

theorem glueOverlap_le_left {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) : glueOverlap h hneq ≤ r₁ := fun j ↦ by
  by_cases hj : j = i
  · subst hj; exact ⟨(r₁.le j).trans h.le, le_rfl⟩
  · exact ⟨(hneq j hj).1.le, le_rfl⟩

theorem glueOverlap_le_right {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) : glueOverlap h hneq ≤ r₂ := fun j ↦ by
  by_cases hj : j = i
  · subst hj; exact ⟨le_rfl, h.le.trans (r₂.le j)⟩
  · exact ⟨le_rfl, (hneq j hj).2.le⟩

theorem left_le_glueUnion {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) : r₁ ≤ glueUnion h hneq := fun j ↦ by
  by_cases hj : j = i
  · subst hj; exact ⟨le_rfl, h.le.trans (r₂.le j)⟩
  · exact ⟨le_rfl, (hneq j hj).2.le⟩

theorem right_le_glueUnion {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) : r₂ ≤ glueUnion h hneq := fun j ↦ by
  by_cases hj : j = i
  · subst hj; exact ⟨(r₁.le j).trans h.le, le_rfl⟩
  · exact ⟨(hneq j hj).1.le, le_rfl⟩
end PolyannulusRadii

private def posPart {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f : Polyannulus K g r) : Polyannulus K g r where
  coeff k := if 0 ≤ k i then f.coeff k else 0
  tendsto_zero := tendsto_const_nhds.squeeze f.tendsto_zero
    (fun k ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le k).le)
    fun k ↦ by dsimp only; split_ifs <;> simp [mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le k).le]

private def negPart {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f : Polyannulus K g r) : Polyannulus K g r where
  coeff k := if k i < 0 then f.coeff k else 0
  tendsto_zero := tendsto_const_nhds.squeeze f.tendsto_zero
    (fun k ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le k).le)
    fun k ↦ by dsimp only; split_ifs <;> simp [mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le k).le]

private lemma posPart_add_negPart {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f : Polyannulus K g r) : posPart i f + negPart i f = f := by
  ext k; change (if 0 ≤ k i then f.coeff k else 0) + (if k i < 0 then f.coeff k else 0) = f.coeff k
  split_ifs <;> first | omega | simp

private lemma posPart_sub {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f h : Polyannulus K g r) : posPart i f - posPart i h = posPart i (f - h) := by
  ext k; change (if 0 ≤ k i then f.coeff k else 0) - (if 0 ≤ k i then h.coeff k else 0) =
    if 0 ≤ k i then f.coeff k - h.coeff k else 0
  split_ifs <;> simp

private lemma negPart_sub {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f h : Polyannulus K g r) : negPart i f - negPart i h = negPart i (f - h) := by
  ext k; change (if k i < 0 then f.coeff k else 0) - (if k i < 0 then h.coeff k else 0) =
    if k i < 0 then f.coeff k - h.coeff k else 0
  split_ifs <;> simp

private lemma norm_posPart_le {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f : Polyannulus K g r) : ‖posPart i f‖ ≤ ‖f‖ :=
  Polyannulus.norm_le_iff.mpr fun k ↦ by
    change ‖if 0 ≤ k i then f.coeff k else 0‖ * polyannulusWeight r.ρ r.R k ≤ ‖f‖
    split_ifs
    · exact Polyannulus.norm_coeff_mul_weight_le f k
    · simp [norm_nonneg]

private lemma norm_negPart_le {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g}
    (i : Fin g) (f : Polyannulus K g r) : ‖negPart i f‖ ≤ ‖f‖ :=
  Polyannulus.norm_le_iff.mpr fun k ↦ by
    change ‖if k i < 0 then f.coeff k else 0‖ * polyannulusWeight r.ρ r.R k ≤ ‖f‖
    split_ifs
    · exact Polyannulus.norm_coeff_mul_weight_le f k
    · simp [norm_nonneg]

/-- **Wiener–Hopf / Birkhoff unit factorization (BL84 Lemma 2.5)**:
every unit on the overlap `r₁ ∩ r₂` factors as a product of units on `r₁` and `r₂`. -/
theorem exists_unit_factorization_polyannulus {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j)
    (u : (Polyannulus K g (PolyannulusRadii.glueOverlap h hneq))ˣ) :
    ∃ (u₁ : (Polyannulus K g r₁)ˣ) (u₂ : (Polyannulus K g r₂)ˣ),
      (u : Polyannulus K g (PolyannulusRadii.glueOverlap h hneq)) =
        Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) (u₁ : Polyannulus K g r₁) *
          Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h hneq) (u₂ : Polyannulus K g r₂) := by
  let r_cap := PolyannulusRadii.glueOverlap h hneq
  obtain ⟨m₀, c, η, hu_eq, _, hη_lt⟩ := unit_factor_monomial_one_add u
  let E := Polyannulus K g r_cap × Polyannulus K g r_cap
  let S : Set E := Metric.closedBall (0 : E) ‖η‖
  let T : E → E := fun p ↦ (posPart i (η - p.1 * p.2), negPart i (η - p.1 * p.2))
  have hS_maps : Set.MapsTo T S S := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
    have hp1 : ‖p.1‖ ≤ ‖η‖ := (le_max_left _ _).trans hp
    have hp2 : ‖p.2‖ ≤ ‖η‖ := (le_max_right _ _).trans hp
    have hηp : ‖η - p.1 * p.2‖ ≤ ‖η‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg]
      exact (norm_mul_le _ _).trans ((mul_le_mul hp1 hp2 (norm_nonneg _) (norm_nonneg _)).trans
        (mul_le_of_le_one_right (norm_nonneg _) hη_lt.le))
    exact max_le ((norm_posPart_le i _).trans hηp) ((norm_negPart_le i _).trans hηp)
  let κ : NNReal := ⟨‖η‖, norm_nonneg _⟩
  have hT_contr : ContractingWith κ (hS_maps.restrict T S S) := by
    refine ⟨hη_lt, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
    have hp₁ : ‖p₁.1.1‖ ≤ ‖η‖ ∧ ‖p₁.1.2‖ ≤ ‖η‖ := by
      have hp := p₁.2; rw [Metric.mem_closedBall, dist_zero_right] at hp
      exact ⟨(le_max_left _ _).trans hp, (le_max_right _ _).trans hp⟩
    have hp₂ : ‖p₂.1.1‖ ≤ ‖η‖ ∧ ‖p₂.1.2‖ ≤ ‖η‖ := by
      have hp := p₂.2; rw [Metric.mem_closedBall, dist_zero_right] at hp
      exact ⟨(le_max_left _ _).trans hp, (le_max_right _ _).trans hp⟩
    have hdiff : ‖(η - p₁.1.1 * p₁.1.2) - (η - p₂.1.1 * p₂.1.2)‖ ≤ ‖η‖ * dist p₁ p₂ := by
      have hid : (η - p₁.1.1 * p₁.1.2) - (η - p₂.1.1 * p₂.1.2) =
          p₂.1.1 * (p₂.1.2 - p₁.1.2) + (p₂.1.1 - p₁.1.1) * p₁.1.2 := by ring
      rw [hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (norm_mul_le _ _).trans ?_
        rw [← dist_eq_norm p₂.1.2 p₁.1.2, dist_comm]
        exact mul_le_mul hp₂.1 (le_max_right _ _) dist_nonneg (norm_nonneg _)
      · refine (norm_mul_le _ _).trans ?_
        rw [← dist_eq_norm p₂.1.1 p₁.1.1, dist_comm, mul_comm]
        exact mul_le_mul hp₁.2 (le_max_left _ _) dist_nonneg (norm_nonneg _)
    dsimp only [Set.MapsTo.restrict, Subtype.map]
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, posPart_sub, negPart_sub]
    exact max_le ((norm_posPart_le i _).trans hdiff) ((norm_negPart_le i _).trans hdiff)
  obtain ⟨⟨a, b⟩, hab_mem, hab_fix, _⟩ :=
    hT_contr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hS_maps
      (Metric.mem_closedBall_self (norm_nonneg _)) (edist_ne_top _ _)
  have ha_fix : a = posPart i (η - a * b) := (congrArg Prod.fst hab_fix).symm
  have hb_fix : b = negPart i (η - a * b) := (congrArg Prod.snd hab_fix).symm
  have hab_norm : ‖a‖ ≤ ‖η‖ ∧ ‖b‖ ≤ ‖η‖ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hab_mem
    exact ⟨(le_max_left _ _).trans hab_mem, (le_max_right _ _).trans hab_mem⟩
  have ha_zero : ∀ k, k i < 0 → a.coeff k = 0 := fun k hk ↦ by
    rw [ha_fix]; change (if 0 ≤ k i then _ else 0) = 0; simp [not_le.mpr hk]
  have hb_zero : ∀ k, 0 ≤ k i → b.coeff k = 0 := fun k hk ↦ by
    rw [hb_fix]; change (if k i < 0 then _ else 0) = 0; simp [not_lt.mpr hk]
  have hw1 : ∀ k, ‖a.coeff k‖ * polyannulusWeight r₁.ρ r₁.R k =
      ‖a.coeff k‖ * polyannulusWeight r_cap.ρ r_cap.R k := fun k ↦ by
    by_cases hk : 0 ≤ k i
    · congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [hk, r_cap, PolyannulusRadii.glueOverlap]
      · simp [r_cap, PolyannulusRadii.glueOverlap, (hneq j hj).1, (hneq j hj).2]
    · simp [ha_zero k (not_le.mp hk)]
  have hw2 : ∀ k, ‖b.coeff k‖ * polyannulusWeight r₂.ρ r₂.R k =
      ‖b.coeff k‖ * polyannulusWeight r_cap.ρ r_cap.R k := fun k ↦ by
    by_cases hk : k i < 0
    · congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [not_le.mpr hk, r_cap, PolyannulusRadii.glueOverlap]
      · simp [r_cap, PolyannulusRadii.glueOverlap, (hneq j hj).2]
    · simp [hb_zero k (not_lt.mp hk)]
  let a₁ : Polyannulus K g r₁ := ⟨a.coeff, a.tendsto_zero.congr fun k ↦ (hw1 k).symm⟩
  let b₂ : Polyannulus K g r₂ := ⟨b.coeff, b.tendsto_zero.congr fun k ↦ (hw2 k).symm⟩
  have ha₁_lt : ‖-a₁‖ < 1 := by
    rw [norm_neg]; change ⨆ k, ‖a.coeff k‖ * polyannulusWeight r₁.ρ r₁.R k < 1
    simp_rw [hw1]; exact hab_norm.1.trans_lt hη_lt
  have hb₂_lt : ‖-b₂‖ < 1 := by
    rw [norm_neg]; change ⨆ k, ‖b.coeff k‖ * polyannulusWeight r₂.ρ r₂.R k < 1
    simp_rw [hw2]; exact hab_norm.2.trans_lt hη_lt
  obtain ⟨u_mon, hu_mon⟩ := (Polyannulus.isUnit_monomial r₁ m₀ c.ne_zero).exists_left_inv
  let m_unit : (Polyannulus K g r₁)ˣ := ⟨Polyannulus.monomial r₁ m₀ (c : K), u_mon,
    (mul_comm _ _).trans hu_mon, hu_mon⟩
  refine ⟨m_unit * Units.oneSub (-a₁) ha₁_lt, Units.oneSub (-b₂) hb₂_lt, ?_⟩
  have ha_eq : Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) a₁ = a :=
    Polyannulus.ext fun _ ↦ rfl
  have hb_eq : Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h hneq) b₂ = b :=
    Polyannulus.ext fun _ ↦ rfl
  have hm_eq : Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) (m_unit : Polyannulus K g r₁) =
      Polyannulus.monomial r_cap m₀ (c : K) := Polyannulus.ext fun _ ↦ rfl
  have hab_eq : 1 + η = (1 + a) * (1 + b) := by
    have hsum : a + b = η - a * b := by
      rw [← posPart_add_negPart i (η - a * b), ← ha_fix, ← hb_fix]
    linear_combination -hsum
  simp only [Units.val_mul, map_mul, Units.val_oneSub, sub_neg_eq_add, hm_eq, mul_assoc]
  rw [map_add, map_one, ha_eq, map_add, map_one, hb_eq, ← hab_eq, hu_eq]

/-- **Section gluing on adjacent polyannuli**: sections on `r₁` and `r₂` agreeing on `r₁ ∩ r₂`
glue uniquely to a section on `r₁ ∪ r₂`. -/
theorem glue_polyannulus_of_restrict_eq {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ}
    {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j)
    {f₁ : Polyannulus K g r₁} {f₂ : Polyannulus K g r₂}
    (heq : Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) f₁ =
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h hneq) f₂) :
    ∃! f : Polyannulus K g (PolyannulusRadii.glueUnion h hneq),
      Polyannulus.restrict (PolyannulusRadii.left_le_glueUnion h hneq) f = f₁ ∧
        Polyannulus.restrict (PolyannulusRadii.right_le_glueUnion h hneq) f = f₂ := by
  have hcoeff : ∀ k, f₁.coeff k = f₂.coeff k := fun k ↦ congrArg (·.coeff k) heq
  let rU := PolyannulusRadii.glueUnion h hneq
  have hwU : ∀ k, ‖f₁.coeff k‖ * polyannulusWeight rU.ρ rU.R k ≤
      ‖f₁.coeff k‖ * polyannulusWeight r₁.ρ r₁.R k + ‖f₂.coeff k‖ * polyannulusWeight r₂.ρ r₂.R k := fun k ↦ by
    by_cases hk : 0 ≤ k i
    · have hw2 : polyannulusWeight rU.ρ rU.R k = polyannulusWeight r₂.ρ r₂.R k := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp [hk, rU, PolyannulusRadii.glueUnion]
        · simp [rU, PolyannulusRadii.glueUnion, (hneq j hj).1]
      rw [hw2, hcoeff k]
      exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r₁.pos r₁.le k).le)
    · have hw1 : polyannulusWeight rU.ρ rU.R k = polyannulusWeight r₁.ρ r₁.R k := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp [hk, rU, PolyannulusRadii.glueUnion]
        · simp [rU, PolyannulusRadii.glueUnion, (hneq j hj).2]
      rw [hw1]
      exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r₂.pos r₂.le k).le)
  let f : Polyannulus K g rU := ⟨f₁.coeff, tendsto_const_nhds.squeeze
    (by simpa only [add_zero] using f₁.tendsto_zero.add f₂.tendsto_zero)
    (fun k ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos rU.pos rU.le k).le) hwU⟩
  exact ⟨f, ⟨Polyannulus.ext fun _ ↦ rfl, Polyannulus.ext fun k ↦ hcoeff k⟩,
    fun f' ⟨hf', _⟩ ↦ Polyannulus.restrict_injective (PolyannulusRadii.left_le_glueUnion h hneq) hf'⟩

end Lib.AlgebraicGeometry.Degeneration
