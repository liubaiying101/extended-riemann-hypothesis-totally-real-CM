module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.KernelMajorant
import Lib.HilbertGalois.Rational.QuadricCount
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Absolute/uniform convergence and polynomial `m`-growth of `ω_m(z)` for `k ≥ 3`

* `norm_kernelWeight_le`: uniform weight bound `‖kernelWeight d 𝔫 ψ X‖ ≤ kernelUnramRad 𝔫 ψ`.
* `summable_majorant_on_fiber`: dyadic shell decomposition proving
  `Summable (fun X : kernelFiber d 𝔫 ψ m ↦ (kernelNormSq d X.1 + m) ^ (-(k : ℝ) / 2))` for
  `3 ≤ k`, `1 ≤ m`, with explicit polynomial-in-`m` bound `≤ C_0 * (d m)^{1/4} + C_1`.
* `exists_box_majorant_kernelTermOnC`: uniform Weierstrass M-test majorant `u : kernelFiber → ℝ` on
  `kernelBox d R δ` (`0 < δ`) with `∑' X, u X ≤ C * m ^ (1 / 4)`.
* `summable_norm_kernelTerm` & `norm_kernelOmegaM_le_on_box`: pointwise absolute summability and
  uniform polynomial growth `‖ω_m(z)‖ ≤ C * m ^ (1 / 4)` on `kernelBox d R δ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Uniform bound `‖kernelWeight d 𝔫 ψ X‖ ≤ kernelUnramRad 𝔫 ψ` independent of `X`. -/
theorem norm_kernelWeight_le {d : ℕ} [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (X : KernelVec d) :
    ‖kernelWeight d 𝔫 ψ X‖ ≤ (kernelUnramRad 𝔫 ψ : ℝ) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  set χ := ratDirichletChar 𝔫 ψ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim : ‖starRingEnd ℂ (χ.primitiveCharacter (X.c : ZMod χ.conductor))‖ ≤ 1 := by
    rw [Complex.norm_conj]
    by_cases hu : IsUnit (X.c : ZMod χ.conductor)
    · have hk : (χ.primitiveCharacter (hu.unit : ZMod χ.conductor)) ^
          Fintype.card (ZMod χ.conductor)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      rw [← hu.unit_spec]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
        (by rw [← norm_pow, hk, norm_one])).le
    · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
  have hprod : ‖∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter (fun p ↦ ¬ p ∣ χ.conductor),
      (if (p : ℤ) ∣ X.c then ((p : ℂ) - 1) else -1)‖ ≤ (kernelUnramRad 𝔫 ψ : ℝ) := by
    rw [norm_prod, show (kernelUnramRad 𝔫 ψ : ℝ) =
        ∏ p ∈ (Ideal.absNorm 𝔫.1).primeFactors.filter (fun p ↦ ¬ p ∣ χ.conductor), (p : ℝ) by
      simp [kernelUnramRad, Nat.cast_prod, χ]]
    gcongr with p hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
    split_ifs
    · rw [show ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
      linarith
    · rw [norm_neg, norm_one]; exact hp1
  have hleg : ∀ z : ℤ, |(legendreSym d z : ℝ)| ≤ 1 := fun z ↦ by
    rcases quadraticChar_isQuadratic (ZMod d) (z : ZMod d) with h | h | h <;>
      simp [legendreSym, h]
  have hgenus : ‖(kernelGenusChar d (kernelCofactor 𝔫 ψ) X : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    unfold kernelGenusChar
    split_ifs <;> simp [hleg]
  have hlev : ‖kernelLevelWeight 𝔫 ψ X.c‖ ≤ (kernelUnramRad 𝔫 ψ : ℝ) := by
    unfold kernelLevelWeight
    rw [norm_mul]
    simpa using mul_le_mul hprim hprod (norm_nonneg _) zero_le_one
  unfold kernelWeight
  rw [norm_mul]
  simpa using mul_le_mul hlev hgenus (norm_nonneg _) (Nat.cast_nonneg _)

private lemma kernelNormSq_nonneg {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (X : KernelVec d) : 0 ≤ kernelNormSq d X := by
  unfold kernelNormSq; positivity

/-- Dyadic convergence and `m^{1/4}` growth of the majorant sum on `kernelFiber d 𝔫 ψ m` for
`k ≥ 3` and `m ≥ 1`. -/
theorem summable_and_tsum_majorant_le {d k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
      Summable (fun X : kernelFiber d 𝔫 ψ m ↦
        (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2)) ∧
      (∑' X : kernelFiber d 𝔫 ψ m,
        (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2)) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  set q : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 2 := by
    calc q < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  set r : ℝ := q / 2
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  set C0 : ℝ := 700 * (2 * (d : ℝ)) ^ (1 / 4 : ℝ)
  set C1 : ℝ := 700 * 4 * q * (2 * (d : ℝ)) ^ (1 / 4 : ℝ)
  set C : ℝ := C0 + C1 * (1 - r)⁻¹
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hC_pos : 0 < C := by
    have h0 : 0 < C0 := by positivity
    have h1 : 0 < C1 := by positivity
    have h2 : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr_lt)
    dsimp only [C]; linarith [mul_pos h1 h2]
  refine ⟨C, hC_pos, fun {m} hm ↦ ?_⟩
  let f : kernelFiber d 𝔫 ψ m → ℝ := fun X ↦ (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2)
  have hf_nonneg : 0 ≤ f := fun X ↦
    Real.rpow_nonneg (add_nonneg (kernelNormSq_nonneg X.1) (Nat.cast_nonneg m)) _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.one_le
  have hdm1 : (1 : ℝ) ≤ (d : ℝ) * m := one_le_mul_of_one_le_of_one_le hd1 hm1
  have hfin_bound : ∀ F : Finset (kernelFiber d 𝔫 ψ m),
      ∑ X ∈ F, f X ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
    intro F
    classical
    let S : ℕ → Finset (kernelFiber d 𝔫 ψ m) := fun j ↦
      (finite_kernelShell hd hd8 𝔫 ψ m ((2 : ℝ) ^ j)).toFinset
    let A : ℕ → Finset (kernelFiber d 𝔫 ψ m) := fun j ↦
      match j with | 0 => S 0 | j + 1 => S (j + 1) \ S j
    have hS_mono : ∀ {i j : ℕ}, i ≤ j → S i ⊆ S j := fun {i j} hij X hX ↦ by
      simp only [S, Set.Finite.mem_toFinset] at hX ⊢
      have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
      have hsq : ((2 : ℝ) ^ i) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 :=
        sq_le_sq' (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i]) hpow
      exact le_trans hX hsq
    have hA_lt_disj : ∀ {i j : ℕ}, i < j → Disjoint (A i) (A j) := by
      intro i j hij
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
      refine Finset.disjoint_left.mpr fun X hXi hXj ↦ (Finset.mem_sdiff.mp hXj).2 ?_
      have hAi : A i ⊆ S i := by cases i <;> [exact Finset.Subset.rfl; exact Finset.sdiff_subset]
      exact hS_mono (Nat.lt_succ_iff.mp hij) (hAi hXi)
    have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
      (lt_or_gt_of_ne hij).elim hA_lt_disj fun h ↦ (hA_lt_disj h).symm
    have hex : ∀ X : kernelFiber d 𝔫 ψ m, ∃ j : ℕ, X ∈ A j := by
      intro X
      have hcov : ∃ n : ℕ, X ∈ S n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (kernelNormSq d X.1) (by norm_num : (1 : ℝ) < 2)
        refine ⟨n, ?_⟩
        simp only [S, Set.Finite.mem_toFinset]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        change kernelNormSq d X.1 ≤ ((2 : ℝ) ^ n) ^ 2
        nlinarith
      let j := Nat.find hcov
      refine ⟨j, ?_⟩
      have hj : X ∈ S j := Nat.find_spec hcov
      cases hj0 : j with
      | zero => simpa [A, hj0] using hj
      | succ j' => exact Finset.mem_sdiff.mpr ⟨hj0 ▸ hj, Nat.find_min hcov (by omega)⟩
    let idx : kernelFiber d 𝔫 ψ m → ℕ := fun X ↦ (hex X).choose
    let N : ℕ := F.sup idx
    have hF_sub : F ⊆ (Finset.range (N + 1)).biUnion A := fun X hX ↦
      Finset.mem_biUnion.mpr ⟨idx X,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hX)), (hex X).choose_spec⟩
    have hs0 : ∑ X ∈ A 0, f X ≤ C0 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hf_le1 : ∀ X ∈ A 0, f X ≤ 1 := fun X _ ↦ by
        have h1 : (1 : ℝ) ≤ kernelNormSq d X.1 + (m : ℝ) := by linarith [kernelNormSq_nonneg X.1]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))
      have hS0 : ((A 0).card : ℝ) = ((kernelShell d 𝔫 ψ m 1).ncard : ℝ) := by
        rw [Set.ncard_eq_toFinset_card _ (finite_kernelShell hd hd8 𝔫 ψ m 1)]
        rfl
      have hnc := ncard_kernelShell_le hd hd8 𝔫 ψ hm le_rfl
      have hrpow : ((d : ℝ) * m + 1 ^ 2) ^ (1 / 4 : ℝ) ≤
          (2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : ((d : ℝ) * m + 1 ^ 2) ^ (1 / 4 : ℝ) ≤ (2 * (d : ℝ) * m) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        rwa [Real.mul_rpow (mul_nonneg (by norm_num) hd_pos.le) (Nat.cast_nonneg m)] at h1
      calc ∑ X ∈ A 0, f X ≤ (A 0).card • (1 : ℝ) := Finset.sum_le_card_nsmul _ _ _ hf_le1
        _ = ((kernelShell d 𝔫 ψ m 1).ncard : ℝ) := by simpa using hS0
        _ ≤ 700 * 1 ^ 2 * ((d : ℝ) * m + 1 ^ 2) ^ (1 / 4 : ℝ) := hnc
        _ ≤ 700 * 1 ^ 2 * ((2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = C0 * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [C0]; ring
    have hs_succ : ∀ j : ℕ, ∑ X ∈ A (j + 1), f X ≤ C1 * (m : ℝ) ^ (1 / 4 : ℝ) * r ^ j := fun j ↦ by
      have hf_le : ∀ X ∈ A (j + 1), f X ≤ (1 / 8 : ℝ) ^ j := fun X hX ↦ by
        have hnot : X ∉ S j := (Finset.mem_sdiff.mp hX).2
        simp only [S, Set.Finite.mem_toFinset] at hnot
        change ¬ kernelNormSq d X.1 ≤ ((2 : ℝ) ^ j) ^ 2 at hnot
        have hlow : ((2 : ℝ) ^ j) ^ 2 ≤ kernelNormSq d X.1 + (m : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hk_le : -(k : ℝ) / 2 ≤ -(3 : ℝ) / 2 := by
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          linarith
        have hbase1 : (1 : ℝ) ≤ kernelNormSq d X.1 + (m : ℝ) := by linarith [kernelNormSq_nonneg X.1]
        have hstep3 : (((2 : ℝ) ^ j) ^ 2) ^ (-(3 : ℝ) / 2) = (1 / 8 : ℝ) ^ j := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
            ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          norm_num
        exact (Real.rpow_le_rpow_of_exponent_le hbase1 hk_le).trans
          ((Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)).trans_eq hstep3)
      have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      have hTsq1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := one_le_pow₀ hT1
      have hqpow : (((2 : ℝ) ^ (j + 1)) ^ 2) ^ (1 / 4 : ℝ) = q ^ (j + 1) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (j + 1)) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
          ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hrpow : ((d : ℝ) * m + ((2 : ℝ) ^ (j + 1)) ^ 2) ^ (1 / 4 : ℝ) ≤
          (2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * q ^ (j + 1) := by
        have h1 : ((d : ℝ) * m + ((2 : ℝ) ^ (j + 1)) ^ 2) ^ (1 / 4 : ℝ) ≤
            (2 * (d : ℝ) * m * ((2 : ℝ) ^ (j + 1)) ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) (Nat.cast_nonneg m))
            (by positivity),
          Real.mul_rpow (mul_nonneg (by norm_num) hd_pos.le) (Nat.cast_nonneg m), hqpow] at h1
        exact h1
      have hcard : ((A (j + 1)).card : ℝ) ≤
          700 * 4 ^ (j + 1) * (2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * q ^ (j + 1) := by
        have hS_eq : ((S (j + 1)).card : ℝ) =
            ((kernelShell d 𝔫 ψ m ((2 : ℝ) ^ (j + 1))).ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card _ (finite_kernelShell hd hd8 𝔫 ψ m ((2 : ℝ) ^ (j + 1)))]
        have h4pow : ((2 : ℝ) ^ (j + 1)) ^ 2 = (4 : ℝ) ^ (j + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc ((A (j + 1)).card : ℝ)
            ≤ ((S (j + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
          _ = ((kernelShell d 𝔫 ψ m ((2 : ℝ) ^ (j + 1))).ncard : ℝ) := hS_eq
          _ ≤ 700 * ((2 : ℝ) ^ (j + 1)) ^ 2 *
                ((d : ℝ) * m + ((2 : ℝ) ^ (j + 1)) ^ 2) ^ (1 / 4 : ℝ) :=
              ncard_kernelShell_le hd hd8 𝔫 ψ hm hT1
          _ ≤ 700 * ((2 : ℝ) ^ (j + 1)) ^ 2 *
                ((2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * q ^ (j + 1)) := by gcongr
          _ = 700 * 4 ^ (j + 1) * (2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) *
                q ^ (j + 1) := by rw [h4pow]; ring
      calc ∑ X ∈ A (j + 1), f X
          ≤ (A (j + 1)).card • ((1 / 8 : ℝ) ^ j) := Finset.sum_le_card_nsmul _ _ _ hf_le
        _ = ((A (j + 1)).card : ℝ) * (1 / 8 : ℝ) ^ j := by simp
        _ ≤ (700 * 4 ^ (j + 1) * (2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) *
              q ^ (j + 1)) * (1 / 8 : ℝ) ^ j := by gcongr
        _ = C1 * (m : ℝ) ^ (1 / 4 : ℝ) * r ^ j := by
          have h48 : (4 : ℝ) ^ j * (1 / 8 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
          dsimp only [C1, r]
          rw [pow_succ, pow_succ, show 700 * (4 ^ j * 4) * (2 * (d : ℝ)) ^ (1 / 4 : ℝ) *
              (m : ℝ) ^ (1 / 4 : ℝ) * (q ^ j * q) * (1 / 8 : ℝ) ^ j =
            700 * 4 * q * (2 * (d : ℝ)) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) * q ^ j *
              ((4 : ℝ) ^ j * (1 / 8 : ℝ) ^ j) by ring, h48, mul_assoc, ← mul_pow,
            show q * (1 / 2 : ℝ) = q / 2 by ring]
    have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ :=
      ((summable_geometric_of_lt_one hr_nonneg hr_lt).sum_le_tsum _ fun _ _ ↦
        pow_nonneg hr_nonneg _).trans_eq (tsum_geometric_of_lt_one hr_nonneg hr_lt)
    calc ∑ X ∈ F, f X
        ≤ ∑ X ∈ (Finset.range (N + 1)).biUnion A, f X :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun X _ _ ↦ hf_nonneg X
      _ = ∑ j ∈ Finset.range (N + 1), ∑ X ∈ A j, f X :=
          Finset.sum_biUnion fun i _ j _ hij ↦ hA_disj hij
      _ = (∑ X ∈ A 0, f X) + ∑ j ∈ Finset.range N, ∑ X ∈ A (j + 1), f X := by
          rw [Finset.sum_range_succ', add_comm]
      _ ≤ C0 * (m : ℝ) ^ (1 / 4 : ℝ) +
            ∑ j ∈ Finset.range N, C1 * (m : ℝ) ^ (1 / 4 : ℝ) * r ^ j := by
          gcongr with j _; exact hs_succ j
      _ = C0 * (m : ℝ) ^ (1 / 4 : ℝ) +
            C1 * (m : ℝ) ^ (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, r ^ j := by rw [← Finset.mul_sum]
      _ ≤ C0 * (m : ℝ) ^ (1 / 4 : ℝ) + C1 * (m : ℝ) ^ (1 / 4 : ℝ) * (1 - r)⁻¹ := by gcongr
      _ = C * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [C]; ring
  exact ⟨summable_of_sum_le hf_nonneg hfin_bound, Real.tsum_le_of_sum_le hf_nonneg hfin_bound⟩

/-- Uniform Weierstrass M-test majorant for `kernelTermOnC` on `kernelBox d R δ` (`0 < δ`), with
sum bounded by `C * m ^ (1 / 4)` uniformly in `m ≥ 1`. -/
theorem exists_box_majorant_kernelTermOnC {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {R δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∃ u : kernelFiber d 𝔫 ψ m → ℝ,
        Summable u ∧
        (∀ X, 0 ≤ u X) ∧
        (∑' X, u X) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) ∧
        (∀ X, ∀ z ∈ kernelBox d R δ, ‖kernelTermOnC d k 𝔫 ψ X.1 z‖ ≤ u X) := by
  have hd : d.Prime := Fact.out
  obtain ⟨c, hc_pos, hbox⟩ := kernelBox_poly_lower_bound hd hd8 𝔫 ψ (R := R) hδ
  obtain ⟨C₀, hC₀_pos, hmaj⟩ := summable_and_tsum_majorant_le hd hd8 hk3 𝔫 ψ
  have hrad_pos : (0 : ℝ) < kernelUnramRad 𝔫 ψ := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero <|
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  set K : ℝ := (kernelUnramRad 𝔫 ψ : ℝ) * c ^ (-(k : ℝ) / 2)
  have hK_pos : 0 < K := mul_pos hrad_pos (Real.rpow_pos_of_pos hc_pos _)
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun {m} hm ↦ ?_⟩
  obtain ⟨hsum, htsum⟩ := hmaj hm
  let u : kernelFiber d 𝔫 ψ m → ℝ := fun X ↦ K * (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2)
  refine ⟨u, hsum.mul_left K, fun X ↦ mul_nonneg hK_pos.le (Real.rpow_nonneg
    (add_nonneg (kernelNormSq_nonneg X.1) (Nat.cast_nonneg m)) _), ?_, fun X z hz ↦ ?_⟩
  · calc ∑' X : kernelFiber d 𝔫 ψ m, u X
        = K * ∑' X : kernelFiber d 𝔫 ψ m, (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2) := by
          dsimp only [u]; exact hsum.tsum_mul_left K
      _ ≤ K * (C₀ * (m : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = (K * C₀) * (m : ℝ) ^ (1 / 4 : ℝ) := by ring
  · have hm_pos : (0 : ℝ) < kernelNormSq d X.1 + (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith [kernelNormSq_nonneg X.1]
    have hlow := hbox m X z hz
    have hQ_pos : 0 < ‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖ := by
      nlinarith [norm_nonneg (kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z),
        mul_pos hc_pos hm_pos]
    have hpow_eq : ‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖ ^ (-(k : ℤ)) =
        (‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖ ^ 2) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_intCast _ (-(k : ℤ)),
        ← Real.rpow_natCast (‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖) 2,
        ← Real.rpow_mul hQ_pos.le]
      congr 1; push_cast; ring
    have hpow_le : (‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖ ^ 2) ^
          (-(k : ℝ) / 2) ≤
        c ^ (-(k : ℝ) / 2) * (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos hm_pos) hlow
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_two)
      rwa [Real.mul_rpow hc_pos.le hm_pos.le] at h1
    rw [kernelTermOnC, norm_mul, norm_zpow, hpow_eq]
    calc ‖kernelWeight d 𝔫 ψ X.1‖ *
          (‖kernelPolyOnC d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 z‖ ^ 2) ^ (-(k : ℝ) / 2)
        ≤ (kernelUnramRad 𝔫 ψ : ℝ) *
            (c ^ (-(k : ℝ) / 2) * (kernelNormSq d X.1 + (m : ℝ)) ^ (-(k : ℝ) / 2)) :=
          mul_le_mul (norm_kernelWeight_le 𝔫 ψ X.1) hpow_le (Real.rpow_nonneg (sq_nonneg _) _)
            (Nat.cast_nonneg _)
      _ = u X := by dsimp only [u, K]; ring

/-- Pointwise absolute summability of `kernelTerm` on `HilbertHalfSpace (realQuadField d)` and
uniform `O(m^{1/4})` bound on `kernelOmegaMOnC` over every compact box `kernelBox d R δ`. -/
theorem summable_kernelTerm_and_box_bound {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    (∀ {m : ℕ}, 1 ≤ m → ∀ z : HilbertHalfSpace (realQuadField d),
      Summable fun X : kernelFiber d 𝔫 ψ m ↦ ‖kernelTerm d k 𝔫 ψ X.1 z‖) ∧
    (∀ {R δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ z ∈ kernelBox d R δ, ‖kernelOmegaMOnC d k 𝔫 ψ m z‖ ≤ C * (m : ℝ) ^ (1 / 4 : ℝ)) := by
  refine ⟨fun {m} hm z ↦ ?_, fun {R δ} hδ ↦ ?_⟩
  · let zC : InfinitePlace (realQuadField d) → ℂ := fun w ↦ (z w : ℂ)
    let δz : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun w : InfinitePlace (realQuadField d) ↦ (z w).im)
    let Rz : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun w : InfinitePlace (realQuadField d) ↦ max |(z w : ℂ).re| (z w).im)
    have hδz : 0 < δz := by
      obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun w : InfinitePlace (realQuadField d) ↦ (z w).im)
      dsimp only [δz]
      rw [hw₀]
      exact (z w₀).im_pos
    have hz_box : zC ∈ kernelBox d Rz δz := fun w ↦ ⟨
      (le_max_left _ _).trans (Finset.le_sup' (fun v ↦ max |(z v : ℂ).re| (z v).im) (Finset.mem_univ w)),
      Finset.inf'_le _ (Finset.mem_univ w),
      (le_max_right _ _).trans (Finset.le_sup' (fun v ↦ max |(z v : ℂ).re| (z v).im) (Finset.mem_univ w))⟩
    obtain ⟨_, _, hu⟩ := exists_box_majorant_kernelTermOnC (k := k) hd8 hk3 𝔫 ψ hδz
    obtain ⟨u, hsum_u, _, _, hle⟩ := hu hm
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun X ↦ hle X zC hz_box) hsum_u
  · obtain ⟨C, hC_pos, hu⟩ := exists_box_majorant_kernelTermOnC (k := k) hd8 hk3 𝔫 ψ hδ
    refine ⟨C, hC_pos, fun {m} hm z hz ↦ ?_⟩
    obtain ⟨u, hsum_u, _, htsum_u, hle⟩ := hu hm
    have hsum_norm : Summable fun X : kernelFiber d 𝔫 ψ m ↦ ‖kernelTermOnC d k 𝔫 ψ X.1 z‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun X ↦ hle X z hz) hsum_u
    calc ‖kernelOmegaMOnC d k 𝔫 ψ m z‖
        ≤ ∑' X : kernelFiber d 𝔫 ψ m, ‖kernelTermOnC d k 𝔫 ψ X.1 z‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' X : kernelFiber d 𝔫 ψ m, u X := hsum_norm.tsum_le_tsum (fun X ↦ hle X z hz) hsum_u
      _ ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := htsum_u

end Lib.HilbertGalois.Rational
