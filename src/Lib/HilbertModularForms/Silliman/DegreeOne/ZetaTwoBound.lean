module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

/-!
# Elementary `∑ d⁻²` Separation Bound (`g = 1`)

Defines `S_zmod N v := ∑' d : ℤ, if (d : ZMod N) = v then (d : ℝ)^(-2 : ℤ) else 0` and proves:
- `1 ≤ S_zmod N 1` and `1 ≤ S_zmod N (-1)` for `NeZero N`,
- `S_zmod N v < 1` for `4 ≤ N` and `v ∈ (ZMod N)ˣ` with `v ≠ ±1`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ZetaTwoBound

/-- Sum of `d⁻²` over integers `d ≡ v (mod N)`. -/
def S_zmod (N : ℕ) (v : ZMod N) : ℝ :=
  ∑' d : ℤ, if (d : ZMod N) = v then (d : ℝ) ^ (-2 : ℤ) else 0

private lemma summable_inv_int_sq : Summable (fun d : ℤ ↦ (d : ℝ) ^ (-2 : ℤ)) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have h1 : Summable (fun n : ℕ ↦ ((n : ℤ) : ℝ) ^ (-2 : ℤ)) := by
    simp [zpow_neg, hnat]
  have h2 : Summable (fun n : ℕ ↦ (-(n + 1 : ℕ) : ℝ) ^ (-2 : ℤ)) := by
    have hneg : ∀ n : ℕ, (-(n + 1 : ℕ) : ℝ) ^ (-2 : ℤ) = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun n ↦ by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, neg_sq]
    simpa only [hneg] using (summable_nat_add_iff 1).mpr hnat
  exact h1.of_nat_of_neg_add_one (by simpa using h2)

theorem S_zmod_one_ge_one (N : ℕ) [NeZero N] : 1 ≤ S_zmod N 1 := by
  have hs : Summable (fun d : ℤ ↦ if (d : ZMod N) = 1 then (d : ℝ) ^ (-2 : ℤ) else 0) :=
    summable_inv_int_sq.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
      (fun d ↦ by split_ifs <;> [exact le_rfl; positivity])
  have h1 : (if ((1 : ℤ) : ZMod N) = 1 then ((1 : ℤ) : ℝ) ^ (-2 : ℤ) else 0) = 1 := by simp
  exact h1.symm.trans_le (hs.le_tsum (1 : ℤ) fun d _ ↦ by split_ifs <;> positivity)

theorem S_zmod_neg_one_ge_one (N : ℕ) [NeZero N] : 1 ≤ S_zmod N (-1) := by
  have hs : Summable (fun d : ℤ ↦ if (d : ZMod N) = -1 then (d : ℝ) ^ (-2 : ℤ) else 0) :=
    summable_inv_int_sq.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
      (fun d ↦ by split_ifs <;> [exact le_rfl; positivity])
  have h1 : (if ((-1 : ℤ) : ZMod N) = -1 then ((-1 : ℤ) : ℝ) ^ (-2 : ℤ) else 0) = 1 := by simp
  exact h1.symm.trans_le (hs.le_tsum (-1 : ℤ) fun d _ ↦ by split_ifs <;> positivity)

private lemma tsum_succ_sq_inv_le_two : ∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hs : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine hs.tsum_le_of_sum_range_le fun M ↦ ?_
  cases M with
  | zero => norm_num
  | succ M =>
    have hrec : ∀ k : ℕ, 1 ≤ k →
        ∑ i ∈ Finset.range k, ((i + 1 : ℝ) ^ 2)⁻¹ ≤ 2 - (k : ℝ)⁻¹ := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k =>
          have ih' := ih (by omega)
          rw [Finset.sum_range_succ]
          have hstep : ((k + 2 : ℝ) ^ 2)⁻¹ ≤ ((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹ := by
            have hk0 : (0 : ℝ) < k + 1 := by positivity
            have hk2 : (0 : ℝ) < k + 2 := by positivity
            rw [inv_sub_inv hk0.ne' hk2.ne']
            field_simp
            nlinarith
          have h1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
          have h2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
          have h3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [h1, h2]
          rw [h3] at ih'
          linarith
    have := hrec (M + 1) (by omega)
    have hpos : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

theorem S_zmod_lt_one_of_ne_pm_one {N : ℕ} (hN : 4 ≤ N) (v : (ZMod N)ˣ)
    (hv1 : (v : ZMod N) ≠ 1) (hvm1 : (v : ZMod N) ≠ -1) : S_zmod N (v : ZMod N) < 1 := by
  have : NeZero N := ⟨by omega⟩
  have hN5 : 5 ≤ N := by
    by_contra hlt
    have hN4 : N = 4 := by omega
    subst hN4
    have hunit : ∀ u : ZMod 4, IsUnit u → u = 1 ∨ u = -1 := by decide
    rcases hunit (v : ZMod 4) v.isUnit with hv | hv
    · exact hv1 hv
    · exact hvm1 hv
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  let k := (v : ZMod N).val
  have hk_lt : k < N := ZMod.val_lt _
  have hk_ne0 : k ≠ 0 := fun h0 ↦ v.ne_zero ((ZMod.val_eq_zero (v : ZMod N)).mp h0)
  have hk_ne1 : k ≠ 1 := fun h1 ↦ hv1 (by
    rw [← ZMod.natCast_zmod_val (v : ZMod N), show (v : ZMod N).val = 1 from h1, Nat.cast_one])
  have hk_ne_m1 : k ≠ N - 1 := fun h1 ↦ hvm1 (by
    rw [← ZMod.natCast_zmod_val (v : ZMod N), show (v : ZMod N).val = N - 1 from h1,
      Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, Nat.cast_one, zero_sub])
  have hk2 : 2 ≤ k := by omega
  have hNk2 : 2 ≤ N - k := by omega
  have hNk_r : (2 : ℝ) ≤ (N : ℝ) - k := by
    have : (k : ℝ) + 2 ≤ N := by exact_mod_cast show k + 2 ≤ N by omega
    linarith
  let f : ℤ → ℝ := fun d ↦ if (d : ZMod N) = (v : ZMod N) then (d : ℝ) ^ (-2 : ℤ) else 0
  have hf_sum : Summable f := summable_inv_int_sq.of_nonneg_of_le
    (fun d ↦ by dsimp [f]; split_ifs <;> positivity)
    (fun d ↦ by dsimp [f]; split_ifs <;> [exact le_rfl; positivity])
  let g : ℕ → ℝ := fun n ↦ ((N * n + k : ℝ) ^ 2)⁻¹ + ((N * n + (N - k) : ℝ) ^ 2)⁻¹
  have hg_sum : Summable g := by
    have hbound (n : ℕ) : g n ≤ 2 * ((n + 1 : ℝ) ^ 2)⁻¹ := by
      dsimp [g]
      have h1 : ((N * n + k : ℝ) ^ 2)⁻¹ ≤ ((n + 1 : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
          (by nlinarith [show (5 : ℝ) ≤ N by exact_mod_cast hN5,
            show (2 : ℝ) ≤ k by exact_mod_cast hk2]) 2)
      have h2 : ((N * n + (N - k) : ℝ) ^ 2)⁻¹ ≤ ((n + 1 : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
          (by nlinarith [show (5 : ℝ) ≤ N by exact_mod_cast hN5, hNk_r]) 2)
      linarith
    have hpow : Summable (fun n : ℕ ↦ 2 * ((n + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))).mul_left (2 : ℝ)
    exact hpow.of_nonneg_of_le (fun _ ↦ by positivity) hbound
  have hS_le : S_zmod N (v : ZMod N) ≤ ∑' n : ℕ, g n := by
    refine hf_sum.tsum_le_of_sum_le fun F ↦ ?_
    let M := F.sup (fun d ↦ d.natAbs + 1)
    have hF_sub : ∀ d ∈ F, (∃ n ∈ Finset.range (M + 1),
        d = (N : ℤ) * n + k ∨ d = -((N : ℤ) * n + ((N - k : ℕ) : ℤ))) ∨ f d = 0 := by
      intro d hd
      by_cases hdv : (d : ZMod N) = (v : ZMod N)
      · left
        have hmod : d % (N : ℤ) = (k : ℤ) := by
          have hmeq : d % (N : ℤ) = (k : ℤ) % (N : ℤ) :=
            (ZMod.intCast_eq_intCast_iff d k N).mp (by simpa [k, ZMod.natCast_zmod_val] using hdv)
          exact hmeq.trans (Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk_lt))
        let q := d / (N : ℤ)
        have hdq : d = (N : ℤ) * q + k := by
          have hdiv := Int.mul_ediv_add_emod d N; linarith
        by_cases hq0 : 0 ≤ q
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq0
          have hnM : n < M + 1 := by
            have hdn : d.natAbs ≤ M - 1 := by
              have h1 := Finset.le_sup (f := fun x : ℤ ↦ x.natAbs + 1) hd
              change d.natAbs + 1 ≤ M at h1; omega
            have hle : n ≤ d.natAbs := by
              have : (n : ℤ) ≤ d := by nlinarith [show (1 : ℤ) ≤ N by omega]
              omega
            omega
          exact ⟨n, Finset.mem_range.mpr hnM, Or.inl (by rw [hdq, hn])⟩
        · let m : ℕ := (-q - 1).toNat
          have hm : q = -(m : ℤ) - 1 := by omega
          have hmM : m < M + 1 := by
            have hdn : d.natAbs ≤ M - 1 := by
              have h1 := Finset.le_sup (f := fun x : ℤ ↦ x.natAbs + 1) hd
              change d.natAbs + 1 ≤ M at h1; omega
            have hle : m ≤ d.natAbs := by
              have hd_neg : d ≤ -((m : ℤ) + 2) := by
                rw [hdq, hm]
                nlinarith [show (5 : ℤ) ≤ N by omega, show (k : ℤ) ≤ N - 2 by omega]
              omega
            omega
          refine ⟨m, Finset.mem_range.mpr hmM, Or.inr ?_⟩
          rw [hdq, hm, Nat.cast_sub (by omega : k ≤ N)]; ring
      · right; simp [f, hdv]
    have hsum_F : ∑ d ∈ F, f d ≤ ∑ n ∈ Finset.range (M + 1), g n := by
      have hunion (s t : Finset ℤ) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
        rw [← Finset.sum_union_inter]
        have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x :=
          Finset.sum_nonneg fun x _ ↦ by dsimp [f]; split_ifs <;> positivity
        linarith
      have hsub2 : F ⊆ (Finset.range (M + 1)).image (fun n : ℕ ↦ (N : ℤ) * n + k) ∪
          (Finset.range (M + 1)).image (fun n : ℕ ↦ -((N : ℤ) * n + ((N - k : ℕ) : ℤ))) ∪
          F.filter (fun d ↦ f d = 0) := by
        intro d hd
        rcases hF_sub d hd with ⟨n, hn, rfl | rfl⟩ | hf0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, hf0⟩)
      calc ∑ d ∈ F, f d
          ≤ ∑ d ∈ ((Finset.range (M + 1)).image (fun n : ℕ ↦ (N : ℤ) * n + k) ∪
              (Finset.range (M + 1)).image (fun n : ℕ ↦ -((N : ℤ) * n + ((N - k : ℕ) : ℤ))) ∪
              F.filter (fun d ↦ f d = 0)), f d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by dsimp [f]; split_ifs <;> positivity
        _ ≤ ∑ d ∈ (Finset.range (M + 1)).image (fun n : ℕ ↦ (N : ℤ) * n + k), f d +
            ∑ d ∈ (Finset.range (M + 1)).image (fun n : ℕ ↦ -((N : ℤ) * n + ((N - k : ℕ) : ℤ))), f d +
            ∑ d ∈ F.filter (fun d ↦ f d = 0), f d := by
            exact (hunion _ _).trans (add_le_add (hunion _ _) le_rfl)
        _ ≤ ∑ n ∈ Finset.range (M + 1), ((N * n + k : ℝ) ^ 2)⁻¹ +
            ∑ n ∈ Finset.range (M + 1), ((N * n + (N - k) : ℝ) ^ 2)⁻¹ + 0 := by
            gcongr
            · refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity).trans ?_
              refine Finset.sum_le_sum fun n _ ↦ ?_
              dsimp [f]; split_ifs <;> [skip; positivity]
              rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
              push_cast; rfl
            · refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> positivity).trans ?_
              refine Finset.sum_le_sum fun n _ ↦ ?_
              dsimp [f]; split_ifs <;> [skip; positivity]
              rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, Int.cast_neg, zpow_neg, zpow_natCast, neg_sq]
              push_cast [Nat.cast_sub (by omega : k ≤ N)]; rfl
            · exact (Finset.sum_eq_zero fun d hd ↦ (Finset.mem_filter.mp hd).2).le
        _ = ∑ n ∈ Finset.range (M + 1), g n := by rw [add_zero, ← Finset.sum_add_distrib]
    exact hsum_F.trans (hg_sum.sum_le_tsum _ (fun _ _ ↦ by positivity))
  have hg0_le : g 0 ≤ 1 / 4 + 1 / 9 := by
    dsimp [g]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    by_cases hk3 : 3 ≤ k
    · have hk3_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have h1 : ((k : ℝ) ^ 2)⁻¹ ≤ 1 / 9 := by
        rw [one_div, show (9 : ℝ) = 3 ^ 2 by norm_num]
        exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hk3_r 2)
      have h2 : (((N : ℝ) - k) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [one_div, show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hNk_r 2)
      linarith
    · have hNk3_r : (3 : ℝ) ≤ (N : ℝ) - k := by
        have : (k : ℝ) + 3 ≤ N := by exact_mod_cast show k + 3 ≤ N by omega
        linarith
      have h1 : ((k : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
        rw [one_div, show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hk_r 2)
      have h2 : (((N : ℝ) - k) ^ 2)⁻¹ ≤ 1 / 9 := by
        rw [one_div, show (9 : ℝ) = 3 ^ 2 by norm_num]
        exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hNk3_r 2)
      linarith
  have hg_succ_le (n : ℕ) : g (n + 1) ≤ (2 / 25 : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    dsimp [g]
    have h1 : ((N * (n + 1) + k : ℝ) ^ 2)⁻¹ ≤ (1 / 25 : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
      rw [one_div, ← mul_inv, show (25 : ℝ) * (n + 1 : ℝ) ^ 2 = (5 * (n + 1)) ^ 2 by ring]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [show (5 : ℝ) ≤ N by exact_mod_cast hN5, show (0 : ℝ) ≤ (k : ℝ) by positivity]) 2)
    have h2 : ((N * (n + 1) + (N - k) : ℝ) ^ 2)⁻¹ ≤ (1 / 25 : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
      rw [one_div, ← mul_inv, show (25 : ℝ) * (n + 1 : ℝ) ^ 2 = (5 * (n + 1)) ^ 2 by ring]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [show (5 : ℝ) ≤ N by exact_mod_cast hN5, hNk_r]) 2)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have htsum_split : ∑' n : ℕ, g n = g 0 + ∑' n : ℕ, g (n + 1) := hg_sum.tsum_eq_zero_add
  have htail_sum : Summable (fun n : ℕ ↦ (2 / 25 : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))).mul_left
        (2 / 25 : ℝ)
  have htail_le : ∑' n : ℕ, g (n + 1) ≤ (2 / 25 : ℝ) * 2 := by
    calc ∑' n : ℕ, g (n + 1)
        ≤ ∑' n : ℕ, (2 / 25 : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹ :=
          ((summable_nat_add_iff 1).mpr hg_sum).tsum_le_tsum hg_succ_le htail_sum
      _ = (2 / 25 : ℝ) * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ (2 / 25 : ℝ) * 2 := mul_le_mul_of_nonneg_left tsum_succ_sq_inv_le_two (by norm_num)
  linarith

end ZetaTwoBound

end Lib.HilbertModularForms.Silliman.DegreeOne
