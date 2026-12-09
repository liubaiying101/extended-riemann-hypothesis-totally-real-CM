module

public import Lib.AlgebraicGeometry.Degeneration.UnitTorusSlice
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Laurent Weierstrass Division and Uniqueness on the Unit Poly-Torus

Proves closure under monic divisors (`mem_unitWeierstrassSet_of_dvd`), norm-bounded Laurent
Weierstrass division (`unitWeierstrass_div`), uniqueness (`unitWeierstrass_unique`), and
divisibility detection (`unitWeierstrass_dvd_iff`) for `unitWeierstrassSet`.

## Main results

* `Lib.AlgebraicGeometry.Degeneration.mem_unitWeierstrassSet_of_dvd`: monic divisors of members of
  `unitWeierstrassSet` remain in `unitWeierstrassSet`.
* `Lib.AlgebraicGeometry.Degeneration.unitWeierstrass_div`: norm-bounded Laurent Weierstrass
  division by any `w ∈ unitWeierstrassSet`.
* `Lib.AlgebraicGeometry.Degeneration.unitWeierstrass_unique`: uniqueness of Laurent Weierstrass
  division.
* `Lib.AlgebraicGeometry.Degeneration.unitWeierstrass_dvd_iff`: `unitPolyEmbed w ∣ unitPolyEmbed p ↔ w ∣ p`.
-/

@[expose] public section
noncomputable section

open Filter Polynomial
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

private lemma norm_tsum_eq_of_forall_lt {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {F : α → E} (hF : Summable F) (a₀ : α) (hpos : 0 < ‖F a₀‖) (h : ∀ a ≠ a₀, ‖F a‖ < ‖F a₀‖) :
    ‖∑' a, F a‖ = ‖F a₀‖ := by
  classical
  have hfin : {a | ‖F a₀‖ / 2 ≤ ‖F a‖}.Finite := by
    simpa [eventually_cofinite, not_lt, Real.dist_eq] using
      Metric.tendsto_nhds.mp hF.tendsto_cofinite_zero (‖F a₀‖ / 2) (half_pos hpos)
  let T : Finset α := hfin.toFinset.erase a₀
  let M : ℝ := max (‖F a₀‖ / 2) (if hT : T.Nonempty then T.sup' hT (fun a ↦ ‖F a‖) else 0)
  have hMlt : M < ‖F a₀‖ := max_lt (half_lt_self hpos) <| by
    split_ifs with hT
    · exact (Finset.sup'_lt_iff hT).mpr fun a ha ↦ h a (Finset.ne_of_mem_erase ha)
    · exact hpos
  let S : α → E := fun x ↦ if x = a₀ then F a₀ else 0
  have hS : Summable S := (hasSum_single a₀ (f := S) fun x hx ↦ ite_eq_right hx).summable
  have hlt : ‖(∑' x, F x) - F a₀‖ < ‖F a₀‖ := by
    have hSa : ∑' x, S x = F a₀ := by simp [S]
    conv_lhs => rw [← hSa, ← hF.tsum_sub hS]
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      ((half_pos hpos).le.trans (le_max_left _ _)) fun x ↦ ?_).trans_lt hMlt
    dsimp only [S]; by_cases hx : x = a₀
    · rw [ite_eq_left hx, hx, sub_self, norm_zero]; exact (half_pos hpos).le.trans (le_max_left _ _)
    · rw [ite_eq_right hx, sub_zero]
      by_cases hxT : x ∈ T
      · exact (le_max_right _ _).trans'
          (by rw [dite_eq_left ⟨x, hxT⟩]; exact Finset.le_sup' (fun a ↦ ‖F a‖) hxT)
      · exact (le_of_not_ge fun hge ↦
          hxT (Finset.mem_erase.mpr ⟨hx, hfin.mem_toFinset.mpr hge⟩)).trans (le_max_left _ _)
  rw [← sub_add_cancel (∑' x, F x) (F a₀),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

section UnitWeierstrass

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

local notation "UPoly " n:max => Polyannulus K n (PolyannulusRadii.unit n)

/-- Monic divisors of members of `unitWeierstrassSet` stay in `unitWeierstrassSet`. -/
theorem mem_unitWeierstrassSet_of_dvd {w p : Polynomial (UPoly g)}
    (hw : w ∈ unitWeierstrassSet) (hp : p.Monic) (hpw : p ∣ w) : p ∈ unitWeierstrassSet := by
  obtain ⟨q, rfl⟩ := hpw
  have hq : q.Monic := by
    have h := hw.1
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul] at h; exact h
  have hp1 : 1 ≤ ‖unitPolyEmbed p‖ := by
    simpa [hp.coeff_natDegree] using norm_coeff_le_unitPolyEmbed p p.natDegree
  have hq1 : 1 ≤ ‖unitPolyEmbed q‖ := by
    simpa [hq.coeff_natDegree] using norm_coeff_le_unitPolyEmbed q q.natDegree
  have hprod : ‖unitPolyEmbed p‖ * ‖unitPolyEmbed q‖ = 1 := by
    rw [← norm_mul_unit, ← map_mul]; exact norm_unitPolyEmbed_eq_one_of_mem hw
  have hpeq : ‖unitPolyEmbed p‖ = 1 := le_antisymm (by nlinarith) hp1
  have hqeq : ‖unitPolyEmbed q‖ = 1 := le_antisymm (by nlinarith) hq1
  have hp0 : ‖p.coeff 0‖ ≤ 1 := (norm_coeff_le_unitPolyEmbed p 0).trans_eq hpeq
  have hq0 : ‖q.coeff 0‖ ≤ 1 := (norm_coeff_le_unitPolyEmbed q 0).trans_eq hqeq
  have h0mul : p.coeff 0 * q.coeff 0 = (p * q).coeff 0 := (Polynomial.mul_coeff_zero p q).symm
  have h0norm : ‖p.coeff 0‖ * ‖q.coeff 0‖ = 1 := by rw [← norm_mul_unit, h0mul]; exact hw.2.2.2
  refine ⟨hp, fun k ↦ (norm_coeff_le_unitPolyEmbed p k).trans_eq hpeq,
    isUnit_of_mul_isUnit_left (h0mul.symm ▸ hw.2.2.1),
    le_antisymm hp0 (by nlinarith [norm_nonneg (p.coeff 0), norm_nonneg (q.coeff 0)])⟩

private lemma weierstrass_pos_basis {w : Polynomial (UPoly g)} (hw : w ∈ unitWeierstrassSet) (k : ℕ) :
    ∃ q r : Polynomial (UPoly g), X ^ k = q * w + r ∧ (∀ m ≥ w.natDegree, r.coeff m = 0) ∧
      ‖unitPolyEmbed q‖ ≤ 1 ∧ ‖unitPolyEmbed r‖ ≤ 1 := by
  have hw1 := norm_unitPolyEmbed_eq_one_of_mem hw
  induction k with
  | zero =>
    rcases Nat.eq_zero_or_pos w.natDegree with hd | hd
    · exact ⟨1, 0, by rw [pow_zero, one_mul, add_zero, Polynomial.eq_one_of_monic_natDegree_zero hw.1 hd],
        fun _ _ ↦ by simp, by simp, by simp⟩
    · exact ⟨0, 1, by simp, fun m hm ↦ by rw [coeff_one, ite_eq_right]; omega, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨q, r, heq, hdeg, hq, hr⟩ := ih
    let c := (X * r).coeff w.natDegree
    have hXr : ‖unitPolyEmbed (X * r)‖ ≤ 1 := by
      rw [map_mul, norm_mul_unit, unitPolyEmbed_X, norm_unitEmbedTerm, norm_one, one_mul]; exact hr
    have hc : ‖c‖ ≤ 1 := (norm_coeff_le_unitPolyEmbed (X * r) w.natDegree).trans hXr
    refine ⟨X * q + C c, X * r - C c * w, by rw [pow_succ', heq]; ring, fun m hm ↦ ?_, ?_, ?_⟩
    · simp only [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · simp [c, hw.1.coeff_natDegree]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Polynomial.coeff_X_mul, hdeg m' (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero]
    · rw [map_add]; refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ?_ (by rw [unitPolyEmbed_C, norm_unitEmbedTerm]; exact hc))
      rw [map_mul, norm_mul_unit, unitPolyEmbed_X, norm_unitEmbedTerm, norm_one, one_mul]; exact hq
    · rw [map_sub]; refine (norm_sub_le_max_ultra _ _).trans (max_le hXr ?_)
      rw [map_mul, norm_mul_unit, unitPolyEmbed_C, norm_unitEmbedTerm, hw1, mul_one]; exact hc

private lemma weierstrass_neg_basis {w : Polynomial (UPoly g)} (hw : w ∈ unitWeierstrassSet) (n : ℕ) :
    ∃ (q : UPoly (g + 1)) (r : Polynomial (UPoly g)),
      unitEmbedTerm (-(n : ℤ)) 1 = q * unitPolyEmbed w + unitPolyEmbed r ∧
        (∀ m ≥ w.natDegree, r.coeff m = 0) ∧ ‖q‖ ≤ 1 ∧ ‖unitPolyEmbed r‖ ≤ 1 := by
  let u₀ : (UPoly g)ˣ := hw.2.2.1.unit
  have hu₀ : (u₀ : UPoly g) = w.coeff 0 := hw.2.2.1.unit_spec
  have hu₀inv : ‖((u₀⁻¹ : (UPoly g)ˣ) : UPoly g)‖ = 1 := norm_inv_eq_one_unit u₀ (hu₀ ▸ hw.2.2.2)
  have hw_div : ‖unitPolyEmbed w.divX‖ ≤ 1 :=
    (norm_unitPolyEmbed_le_iff zero_le_one).mpr fun m ↦ by rw [coeff_divX]; exact hw.2.1 (m + 1)
  have hstep : ∀ p : Polynomial (UPoly g),
      unitEmbedTerm (-1) 1 * unitPolyEmbed p = unitPolyEmbed p.divX + unitEmbedTerm (-1) (p.coeff 0) := fun p ↦ by
    conv_lhs => rw [← Polynomial.X_mul_divX_add p]
    rw [map_add, map_mul, unitPolyEmbed_X, unitPolyEmbed_C, mul_add, ← mul_assoc, unitEmbedTerm_mul,
      unitEmbedTerm_mul, mul_one, one_mul, neg_add_cancel, add_zero, unitEmbedTerm_zero_one, one_mul]
  induction n with
  | zero =>
    obtain ⟨q, r, heq, hdeg, hq, hr⟩ := weierstrass_pos_basis hw 0
    exact ⟨unitPolyEmbed q, r, by simpa [unitEmbedTerm_zero_one] using congrArg unitPolyEmbed heq, hdeg, hq, hr⟩
  | succ n ih =>
    obtain ⟨q, r, heq, hdeg, hq, hr⟩ := ih
    let c : UPoly g := r.coeff 0 * ((u₀⁻¹ : (UPoly g)ˣ) : UPoly g)
    have hc : ‖c‖ ≤ 1 := by
      rw [norm_mul_unit, hu₀inv, mul_one]; exact (norm_coeff_le_unitPolyEmbed r 0).trans hr
    have hcw : unitEmbedTerm (-1) c * unitPolyEmbed w =
        unitPolyEmbed (C c * w.divX) + unitEmbedTerm (-1) (r.coeff 0) := by
      rw [show unitEmbedTerm (-1) c = unitEmbedTerm 0 c * unitEmbedTerm (-1) 1 by
          rw [unitEmbedTerm_mul, mul_one, zero_add],
        mul_assoc, hstep w, mul_add, unitEmbedTerm_mul, zero_add, ← unitPolyEmbed_C, ← map_mul]
      congr 2; dsimp [c]; rw [mul_assoc, ← hu₀, Units.inv_mul, mul_one]
    refine ⟨unitEmbedTerm (-1) 1 * q + unitEmbedTerm (-1) c, r.divX - C c * w.divX, ?_, fun m hm ↦ ?_, ?_, ?_⟩
    · rw [add_mul, mul_assoc, hcw, map_sub, map_mul,
        show unitEmbedTerm (-((n + 1 : ℕ) : ℤ)) 1 = unitEmbedTerm (-1) 1 * unitEmbedTerm (-(n : ℤ)) 1 by
          rw [unitEmbedTerm_mul, mul_one, show (-((n + 1 : ℕ) : ℤ)) = -1 + -(n : ℤ) by push_cast; ring],
        heq, mul_add, hstep r]
      ring
    · rw [coeff_sub, coeff_divX, coeff_C_mul, coeff_divX, hdeg (m + 1) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_unitEmbedTerm]; exact hc))
      rw [norm_mul_unit, norm_unitEmbedTerm, norm_one, one_mul]; exact hq
    · rw [map_sub]; refine (norm_sub_le_max_ultra _ _).trans (max_le ?_ ?_)
      · exact (norm_unitPolyEmbed_le_iff zero_le_one).mpr fun m ↦ by
          rw [coeff_divX]; exact (norm_coeff_le_unitPolyEmbed r (m + 1)).trans hr
      · rw [map_mul, norm_mul_unit, unitPolyEmbed_C, norm_unitEmbedTerm]
        exact (mul_le_mul hc hw_div (norm_nonneg _) zero_le_one).trans_eq (mul_one _)

/-- **Laurent Weierstrass division** on `Polyannulus K (g + 1) (unit (g + 1))` by `w ∈ unitWeierstrassSet`. -/
theorem unitWeierstrass_div {w : Polynomial (UPoly g)} (hw : w ∈ unitWeierstrassSet)
    (b : UPoly (g + 1)) :
    ∃ (q : UPoly (g + 1)) (r : Polynomial (UPoly g)),
      b = q * unitPolyEmbed w + unitPolyEmbed r ∧ (∀ m ≥ w.natDegree, r.coeff m = 0) ∧
        ‖q‖ ≤ ‖b‖ ∧ ‖unitPolyEmbed r‖ ≤ ‖b‖ := by
  have hbasis : ∀ k : ℤ, ∃ (q : UPoly (g + 1)) (r : Polynomial (UPoly g)),
      unitEmbedTerm k 1 = q * unitPolyEmbed w + unitPolyEmbed r ∧
        (∀ m ≥ w.natDegree, r.coeff m = 0) ∧ ‖q‖ ≤ 1 ∧ ‖unitPolyEmbed r‖ ≤ 1 := fun k ↦ by
    by_cases hk : 0 ≤ k
    · obtain ⟨q, r, heq, hdeg, hq, hr⟩ := weierstrass_pos_basis hw k.toNat
      have h1 := congrArg unitPolyEmbed heq
      rw [map_pow, unitPolyEmbed_X, unitEmbedTerm_pow_one, Int.toNat_of_nonneg hk, map_add, map_mul] at h1
      exact ⟨unitPolyEmbed q, r, h1, hdeg, hq, hr⟩
    · obtain ⟨q, r, heq, hdeg, hq, hr⟩ := weierstrass_neg_basis hw (-k).toNat
      rw [Int.toNat_of_nonneg (by omega), neg_neg] at heq; exact ⟨q, r, heq, hdeg, hq, hr⟩
  choose qb rb hbeq hbdeg hbq hbr using hbasis
  have hsumB : ∀ {F : ℤ → UPoly (g + 1)}, (∀ k, ‖F k‖ ≤ 1) →
      Summable fun k : ℤ ↦ unitEmbedA (unitSlice k b) * F k := fun hF ↦
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (a := fun k ↦ ‖unitSlice k b‖)
      (fun k ↦ by
        rw [norm_mul_unit, show ‖unitEmbedA (unitSlice k b)‖ = ‖unitSlice k b‖ from norm_unitEmbedTerm 0 _]
        exact (mul_le_mul_of_nonneg_left (hF k) (norm_nonneg _)).trans_eq (mul_one _))
      (tendsto_unitSlice_zero b)
  have hsumQ := hsumB hbq; have hsumR_B := hsumB hbr
  have hsumR : ∀ m : ℕ, Summable fun k : ℤ ↦ unitSlice k b * (rb k).coeff m := fun m ↦
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (a := fun k ↦ ‖unitSlice k b‖)
      (fun k ↦ by
        rw [norm_mul_unit]
        exact (mul_le_mul_of_nonneg_left ((norm_coeff_le_unitPolyEmbed (rb k) m).trans (hbr k))
          (norm_nonneg _)).trans_eq (mul_one _))
      (tendsto_unitSlice_zero b)
  let q : UPoly (g + 1) := ∑' k : ℤ, unitEmbedA (unitSlice k b) * qb k
  let r : Polynomial (UPoly g) :=
    ∑ m ∈ Finset.range w.natDegree, C (∑' k : ℤ, unitSlice k b * (rb k).coeff m) * X ^ m
  have coeff_range : ∀ (f : ℕ → UPoly g) (m : ℕ),
      (∑ i ∈ Finset.range w.natDegree, C (f i) * X ^ i).coeff m = if m < w.natDegree then f m else 0 := fun f m ↦ by
    change (Polynomial.lcoeff (UPoly g) m) (∑ i ∈ Finset.range w.natDegree, C (f i) * X ^ i) = _
    rw [map_sum]; simp [Polynomial.lcoeff_apply]
  have hr_sum : unitPolyEmbed r = ∑' k : ℤ, unitEmbedA (unitSlice k b) * unitPolyEmbed (rb k) := by
    have hterm : ∀ k : ℤ, unitEmbedA (unitSlice k b) * unitPolyEmbed (rb k) =
        ∑ m ∈ Finset.range w.natDegree, unitEmbedTerm m (unitSlice k b * (rb k).coeff m) := fun k ↦ by
      have hrb : rb k = ∑ m ∈ Finset.range w.natDegree, C ((rb k).coeff m) * X ^ m :=
        AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ by
          change (rb k).coeff m = _; rw [coeff_range]; split_ifs with hm; exacts [rfl, hbdeg k m (not_lt.mp hm)])
      conv_lhs => rw [hrb, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [unitPolyEmbed_C_mul_X_pow]; exact (unitEmbedTerm_mul 0 m _ _).trans (by rw [zero_add])
    have hsumT : ∀ m : ℕ, Summable fun k : ℤ ↦ unitEmbedTerm m (unitSlice k b * (rb k).coeff m) := fun m ↦
      ((hsumR m).hasSum.map (unitEmbedTerm m) (continuous_unitEmbedTerm m)).summable
    simp_rw [hterm]; rw [Summable.tsum_finsetSum fun m _ ↦ hsumT m, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [unitPolyEmbed_C_mul_X_pow]
      exact ((hsumR m).hasSum.map (unitEmbedTerm m) (continuous_unitEmbedTerm m)).tsum_eq.symm
  refine ⟨q, r, ?_, fun m hm ↦ by rw [coeff_range, ite_eq_right]; omega, ?_, ?_⟩
  · rw [(hsumQ.hasSum.mul_right (unitPolyEmbed w)).tsum_eq.symm, hr_sum,
      ← (hsumQ.mul_right (unitPolyEmbed w)).tsum_add hsumR_B]
    have hcongr : ∀ k : ℤ, unitEmbedA (unitSlice k b) * qb k * unitPolyEmbed w +
        unitEmbedA (unitSlice k b) * unitPolyEmbed (rb k) = unitEmbedTerm k (unitSlice k b) := fun k ↦ by
      rw [mul_assoc, ← mul_add, ← hbeq k]
      exact (unitEmbedTerm_mul 0 k _ _).trans (by rw [mul_one, zero_add])
    simp_rw [hcongr]; exact (tsum_unitEmbedTerm_slice b).symm
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg b) fun k ↦ by
      rw [norm_mul_unit, show ‖unitEmbedA (unitSlice k b)‖ = ‖unitSlice k b‖ from norm_unitEmbedTerm 0 _]
      exact (mul_le_mul (norm_unitSlice_le b k) (hbq k) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  · refine (norm_unitPolyEmbed_le_iff (norm_nonneg b)).mpr fun m ↦ ?_
    rw [coeff_range]; split_ifs
    · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg b) fun k ↦ by
        rw [norm_mul_unit]
        exact (mul_le_mul (norm_unitSlice_le b k) ((norm_coeff_le_unitPolyEmbed (rb k) m).trans (hbr k))
          (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    · simp

/-- **Uniqueness of Laurent Weierstrass division** by `w ∈ unitWeierstrassSet`. -/
theorem unitWeierstrass_unique {w : Polynomial (UPoly g)} (hw : w ∈ unitWeierstrassSet)
    {q : UPoly (g + 1)} {r : Polynomial (UPoly g)}
    (hr : ∀ m ≥ w.natDegree, r.coeff m = 0) (heq : q * unitPolyEmbed w = unitPolyEmbed r) :
    q = 0 ∧ r = 0 := by
  classical
  suffices hq : q = 0 by exact ⟨hq, unitPolyEmbed_injective (by rw [map_zero, ← heq, hq, zero_mul])⟩
  by_contra hq0; have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hfin : {k : ℤ | ‖unitSlice k q‖ = ‖q‖}.Finite :=
    (eventually_cofinite.mp (Metric.tendsto_nhds.mp (tendsto_unitSlice_zero q) ‖q‖ hqpos)).subset fun k hk ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), not_lt] using hk.ge
  obtain ⟨k₀, hk₀⟩ := exists_norm_unitSlice_eq_norm q
  let F : Finset ℤ := hfin.toFinset; have hFne : F.Nonempty := ⟨k₀, hfin.mem_toFinset.mpr hk₀⟩
  let kmax := F.max' hFne; let kmin := F.min' hFne
  have hkmax_eq : ‖unitSlice kmax q‖ = ‖q‖ := hfin.mem_toFinset.mp (Finset.max'_mem F hFne)
  have hkmin_eq : ‖unitSlice kmin q‖ = ‖q‖ := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  have htop : ‖unitSlice (kmax + w.natDegree) (q * unitPolyEmbed w)‖ = ‖q‖ := by
    rw [unitSlice_mul]
    have hmain : ‖unitSlice kmax q * unitSlice (kmax + w.natDegree - kmax) (unitPolyEmbed w)‖ = ‖q‖ := by
      rw [add_sub_cancel_left, unitSlice_polyEmbed, ite_eq_left (Nat.cast_nonneg _), Int.toNat_natCast,
        hw.1.coeff_natDegree, mul_one, hkmax_eq]
    rw [norm_tsum_eq_of_forall_lt (summable_unitSlice_mul q (unitPolyEmbed w) _) kmax (hmain ▸ hqpos)
      fun j hj ↦ ?_, hmain]
    rw [hmain]; rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [unitSlice_polyEmbed, ite_eq_left (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, norm_zero]; exact hqpos
    · rw [norm_mul_unit]
      exact (mul_le_mul_of_nonneg_left
        ((norm_unitSlice_le (unitPolyEmbed w) _).trans_eq (norm_unitPolyEmbed_eq_one_of_mem hw))
        (norm_nonneg _)).trans_lt (by
          simpa using lt_of_le_of_ne (norm_unitSlice_le q j) fun h' ↦
            not_le_of_gt hgt (Finset.le_max' F j (hfin.mem_toFinset.mpr h')))
  have hbot : ‖unitSlice kmin (q * unitPolyEmbed w)‖ = ‖q‖ := by
    rw [unitSlice_mul]
    have hmain : ‖unitSlice kmin q * unitSlice (kmin - kmin) (unitPolyEmbed w)‖ = ‖q‖ := by
      rw [sub_self, unitSlice_polyEmbed, ite_eq_left le_rfl, Int.toNat_zero, norm_mul_unit,
        hkmin_eq, hw.2.2.2, mul_one]
    rw [norm_tsum_eq_of_forall_lt (summable_unitSlice_mul q (unitPolyEmbed w) _) kmin (hmain ▸ hqpos)
      fun j hj ↦ ?_, hmain]
    rw [hmain]; rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [norm_mul_unit]
      exact (mul_le_mul_of_nonneg_left
        ((norm_unitSlice_le (unitPolyEmbed w) _).trans_eq (norm_unitPolyEmbed_eq_one_of_mem hw))
        (norm_nonneg _)).trans_lt (by
          simpa using lt_of_le_of_ne (norm_unitSlice_le q j) fun h' ↦
            not_le_of_gt hlt (Finset.min'_le F j (hfin.mem_toFinset.mpr h')))
    · rw [unitSlice_polyEmbed, ite_eq_right (by omega), mul_zero, norm_zero]; exact hqpos
  have hkmax_neg : kmax < 0 := by
    by_contra hge; push Not at hge
    rw [heq, unitSlice_polyEmbed, ite_eq_left (by omega), hr _ (by omega), norm_zero] at htop
    exact hqpos.ne htop
  have hkmin_nonneg : 0 ≤ kmin := by
    by_contra hlt; push Not at hlt
    rw [heq, unitSlice_polyEmbed, ite_eq_right (by omega), norm_zero] at hbot
    exact hqpos.ne hbot
  have hle : kmin ≤ kmax := Finset.min'_le F kmax (Finset.max'_mem F hFne); omega

/-- Divisibility by `w ∈ unitWeierstrassSet` is detected after applying `unitPolyEmbed`. -/
theorem unitWeierstrass_dvd_iff {w : Polynomial (UPoly g)} (hw : w ∈ unitWeierstrassSet)
    (p : Polynomial (UPoly g)) : unitPolyEmbed w ∣ unitPolyEmbed p ↔ w ∣ p := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, map_dvd unitPolyEmbed⟩
  have hdiv : p %ₘ w + w * (p /ₘ w) = p := Polynomial.modByMonic_add_div p w
  have hrem : ∀ m ≥ w.natDegree, (p %ₘ w).coeff m = 0 := fun m hm ↦ by
    rcases eq_or_ne w 1 with rfl | hw1
    · simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_modByMonic_lt p hw.1 hw1).trans_le hm)
  have heq : (q - unitPolyEmbed (p /ₘ w)) * unitPolyEmbed w = unitPolyEmbed (p %ₘ w) := by
    rw [sub_mul, mul_comm q, ← hq, ← map_mul, ← map_sub, mul_comm (p /ₘ w), eq_sub_iff_add_eq.mpr hdiv]
  exact ⟨p /ₘ w, by have h0 := (unitWeierstrass_unique hw hrem heq).2; rw [h0, zero_add] at hdiv; exact hdiv.symm⟩

end UnitWeierstrass
end Lib.AlgebraicGeometry.Degeneration
