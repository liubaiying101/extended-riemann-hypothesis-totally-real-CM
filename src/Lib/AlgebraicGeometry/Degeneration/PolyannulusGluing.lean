module

public import Lib.AlgebraicGeometry.Degeneration.PolyannulusRatPower
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusWienerHopf
public import Lib.AlgebraicGeometry.Degeneration.UnitsLaurentTate
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Mittag-Leffler Exhaustion and Gluing API for Polyannuli

Re-exports rational-power affinoidness (`PolyannulusRatPower`) and Wiener–Hopf factorization /
section gluing (`PolyannulusWienerHopf`), and proves:

* `exists_entireLaurent_of_compatible_units`: Mittag-Leffler exhaustion of `EntireLaurent K g` from
  strictly shrinking polyannuli with unit transition cocycles.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

private lemma polyannulusWeight_le_pow_mul {g : ℕ} {r : ℕ → PolyannulusRadii g} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ n i, (r n).R i ≤ q * (r (n + 1)).R i ∧ (r (n + 1)).ρ i ≤ q * (r n).ρ i)
    {k n : ℕ} (hkn : k ≤ n) {m : Fin g → ℤ} (hm : m ≠ 0) :
    polyannulusWeight (r k).ρ (r k).R m ≤ q ^ (n - k) * polyannulusWeight (r n).ρ (r n).R m := by
  have hstep : ∀ d i, (r k).R i ≤ q ^ d * (r (k + d)).R i ∧ (r (k + d)).ρ i ≤ q ^ d * (r k).ρ i := by
    intro d; induction d with
    | zero => intro i; simp
    | succ d ih =>
      intro i; obtain ⟨hR, hρ⟩ := ih i; obtain ⟨hR', hρ'⟩ := hq (k + d) i
      refine ⟨hR.trans ((mul_le_mul_of_nonneg_left hR' (pow_nonneg hq0.le _)).trans_eq ?_),
        hρ'.trans ((mul_le_mul_of_nonneg_left hρ hq0.le).trans_eq ?_)⟩
      · rw [pow_succ', mul_assoc, mul_left_comm]; rfl
      · rw [pow_succ', mul_assoc]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; rw [Nat.add_sub_cancel_left]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
  simp only [Pi.zero_apply] at hi₀
  have hfac : ∀ i : Fin g,
      (if 0 ≤ m i then (r k).R i else (r k).ρ i) ^ m i ≤
        (if 0 ≤ m i then (r (k + d)).R i else (r (k + d)).ρ i) ^ m i := fun i ↦ by
    obtain ⟨hR, hρ⟩ := hstep d i
    have hqpow : q ^ d ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hle : (r k).R i ≤ (r (k + d)).R i ∧ (r (k + d)).ρ i ≤ (r k).ρ i :=
      ⟨hR.trans (mul_le_of_le_one_left ((r (k + d)).pos i |>.le.trans ((r (k + d)).le i)) hqpow),
       hρ.trans (mul_le_of_le_one_left ((r k).pos i).le hqpow)⟩
    split_ifs with hmi
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, m i = t := ⟨(m i).toNat, (Int.toNat_of_nonneg hmi).symm⟩
      rw [ht, zpow_natCast, zpow_natCast]
      exact pow_le_pow_left₀ ((r k).pos i |>.le.trans ((r k).le i)) hle.1 t
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, -m i = t := ⟨(-m i).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      rw [show m i = -(t : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos ((r (k + d)).pos i) t) (pow_le_pow_left₀ ((r (k + d)).pos i).le hle.2 t)
  have hi₀_le : (if 0 ≤ m i₀ then (r k).R i₀ else (r k).ρ i₀) ^ m i₀ ≤
      q ^ d * (if 0 ≤ m i₀ then (r (k + d)).R i₀ else (r (k + d)).ρ i₀) ^ m i₀ := by
    obtain ⟨hR, hρ⟩ := hstep d i₀
    have hqpow_pos : 0 < q ^ d := pow_pos hq0 d
    have hqpow_le : q ^ d ≤ 1 := pow_le_one₀ hq0.le hq1.le
    split_ifs with hmi
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, m i₀ = (t + 1 : ℕ) := ⟨(m i₀).toNat - 1, by omega⟩
      rw [ht, zpow_natCast, zpow_natCast]
      calc (r k).R i₀ ^ (t + 1) ≤ (q ^ d * (r (k + d)).R i₀) ^ (t + 1) :=
            pow_le_pow_left₀ ((r k).pos i₀ |>.le.trans ((r k).le i₀)) hR _
        _ = (q ^ d) ^ (t + 1) * (r (k + d)).R i₀ ^ (t + 1) := mul_pow _ _ _
        _ ≤ q ^ d * (r (k + d)).R i₀ ^ (t + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one hqpow_pos.le hqpow_le (Nat.succ_ne_zero t))
              (pow_nonneg ((r (k + d)).pos i₀ |>.le.trans ((r (k + d)).le i₀)) _)
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, -m i₀ = (t + 1 : ℕ) := ⟨(-m i₀).toNat - 1, by omega⟩
      rw [show m i₀ = -((t + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        ← inv_pow, ← inv_pow]
      have hinv : ((r k).ρ i₀)⁻¹ ≤ q ^ d * ((r (k + d)).ρ i₀)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ ((r (k + d)).pos i₀), inv_mul_le_iff₀ ((r k).pos i₀)]
        linarith [hρ]
      calc ((r k).ρ i₀)⁻¹ ^ (t + 1) ≤ (q ^ d * ((r (k + d)).ρ i₀)⁻¹) ^ (t + 1) :=
            pow_le_pow_left₀ (inv_nonneg.mpr ((r k).pos i₀).le) hinv _
        _ = (q ^ d) ^ (t + 1) * ((r (k + d)).ρ i₀)⁻¹ ^ (t + 1) := mul_pow _ _ _
        _ ≤ q ^ d * ((r (k + d)).ρ i₀)⁻¹ ^ (t + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one hqpow_pos.le hqpow_le (Nat.succ_ne_zero t))
              (pow_nonneg (inv_nonneg.mpr ((r (k + d)).pos i₀).le) _)
  simp only [polyannulusWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  rw [← mul_assoc]
  refine mul_le_mul hi₀_le
    (Finset.prod_le_prod₀ (fun i _ ↦ (zpow_pos (by split_ifs; exacts [((r k).pos i).trans_le ((r k).le i), (r k).pos i]) _).le)
      fun i _ ↦ hfac i)
    (Finset.prod_nonneg fun i _ ↦ (zpow_pos (by split_ifs; exacts [((r k).pos i).trans_le ((r k).le i), (r k).pos i]) _).le)
    (mul_nonneg (pow_nonneg hq0.le d) (zpow_pos (by split_ifs; exacts [((r (k + d)).pos i₀).trans_le ((r (k + d)).le i₀), (r (k + d)).pos i₀]) _).le)

/-- **Mittag-Leffler exhaustion of `EntireLaurent K g`**: compatible sections on a strictly
expanding sequence of polyannuli whose transitions are units lift to global entire Laurent series
up to rescaling by units on each polyannulus. -/
theorem exists_entireLaurent_of_compatible_units {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r : ℕ → PolyannulusRadii g}
    (hle : ∀ n, r n ≤ r (n + 1)) (hcov : ∀ R : PolyannulusRadii g, ∃ n, R ≤ r n)
    (hq : ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ n i, (r n).R i ≤ q * (r (n + 1)).R i ∧ (r (n + 1)).ρ i ≤ q * (r n).ρ i)
    {ι : Type*} (f : ∀ n : ℕ, ι → Polyannulus K g (r n)) (u : ∀ n : ℕ, (Polyannulus K g (r n))ˣ)
    (hcompat : ∀ n j, Polyannulus.restrict (hle n) (f (n + 1) j) = (u n : Polyannulus K g (r n)) * f n j) :
    ∃ (F : ι → EntireLaurent K g) (w : ∀ n : ℕ, (Polyannulus K g (r n))ˣ),
      ∀ n j, (F j).toPolyannulus (r n) = (w n : Polyannulus K g (r n)) * f n j := by
  classical
  obtain ⟨q, ⟨hq0, hq1⟩, hq_step⟩ := hq
  have hle_add : ∀ k d : ℕ, r k ≤ r (k + d) := fun k d ↦ by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (hle (k + d))
  have hle_of : ∀ {k n : ℕ}, k ≤ n → r k ≤ r n := fun {k n} hkn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; exact hle_add k d
  choose m_u c_u ξ h_u hξ0 hξ_lt using fun n ↦ unit_factor_monomial_one_add (u n)
  let M : ℕ → Fin g → ℤ := Nat.rec 0 (fun n acc ↦ acc + m_u n)
  let C : ℕ → Kˣ := Nat.rec 1 (fun n acc ↦ acc * c_u n)
  let g_glob : ℕ → (EntireLaurent K g)ˣ := fun n ↦
    ⟨EntireLaurent.monomial (-M n) ((C n)⁻¹ : Kˣ).val, EntireLaurent.monomial (M n) (C n).val,
      by rw [EntireLaurent.monomial_mul, neg_add_cancel, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, EntireLaurent.monomial_zero_one],
      by rw [EntireLaurent.monomial_mul, add_neg_cancel, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, EntireLaurent.monomial_zero_one]⟩
  let f' (n : ℕ) (j : ι) : Polyannulus K g (r n) :=
    EntireLaurent.toPolyannulus (r n) (g_glob n : EntireLaurent K g) * f n j
  have hcompat' (n : ℕ) (j : ι) :
      Polyannulus.restrict (hle n) (f' (n + 1) j) = (1 + ξ n) * f' n j := by
    dsimp [f']; rw [map_mul, hcompat n j]
    have hg_eq : Polyannulus.restrict (hle n) (EntireLaurent.toPolyannulus (r (n + 1)) (g_glob (n + 1) : EntireLaurent K g)) *
        Polyannulus.monomial (r n) (m_u n) (c_u n : K) =
        EntireLaurent.toPolyannulus (r n) (g_glob n : EntireLaurent K g) := by
      apply Polyannulus.ext; intro k
      change (Polyannulus.monomial (r n) (-M (n + 1)) ((C (n + 1))⁻¹ : Kˣ).val *
        Polyannulus.monomial (r n) (m_u n) (c_u n : K)).coeff k =
        (Polyannulus.monomial (r n) (-M n) ((C n)⁻¹ : Kˣ).val).coeff k
      rw [Polyannulus.monomial_mul]
      have hM : -M (n + 1) + m_u n = -M n := by change -(M n + m_u n) + m_u n = -M n; abel
      have hC : ((C (n + 1))⁻¹ : Kˣ).val * (c_u n : K) = ((C n)⁻¹ : Kˣ).val := by
        change ((C n * c_u n)⁻¹ : Kˣ).val * (c_u n : K) = _
        rw [← Units.val_mul, mul_inv_rev]; congr 1
        rw [mul_right_comm, inv_mul_cancel, one_mul]
      rw [hM, hC]
    rw [h_u n]
    calc Polyannulus.restrict (hle n) (EntireLaurent.toPolyannulus (r (n + 1)) (g_glob (n + 1) : EntireLaurent K g)) *
          (Polyannulus.monomial (r n) (m_u n) (c_u n : K) * (1 + ξ n) * f n j)
        = (Polyannulus.restrict (hle n) (EntireLaurent.toPolyannulus (r (n + 1)) (g_glob (n + 1) : EntireLaurent K g)) *
            Polyannulus.monomial (r n) (m_u n) (c_u n : K)) * ((1 + ξ n) * f n j) := by ring
      _ = (1 + ξ n) * (EntireLaurent.toPolyannulus (r n) (g_glob n : EntireLaurent K g) * f n j) := by
          rw [hg_eq]; ring
  have hξ_bound : ∀ {k n : ℕ} (hkn : k ≤ n),
      ‖Polyannulus.restrict (hle_of hkn) (ξ n)‖ ≤ q ^ (n - k) := fun {k n} hkn ↦
    Polyannulus.norm_le_iff.mpr fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [Polyannulus.restrict_coeff, hξ0 n, hq0.le]
      · simp only [Polyannulus.restrict_coeff]
        calc ‖(ξ n).coeff m‖ * polyannulusWeight (r k).ρ (r k).R m
            ≤ ‖(ξ n).coeff m‖ * (q ^ (n - k) * polyannulusWeight (r n).ρ (r n).R m) :=
              mul_le_mul_of_nonneg_left (polyannulusWeight_le_pow_mul hq0 hq1 hq_step hkn hm0) (norm_nonneg _)
          _ = q ^ (n - k) * (‖(ξ n).coeff m‖ * polyannulusWeight (r n).ρ (r n).R m) := by ring
          _ ≤ q ^ (n - k) * 1 :=
              mul_le_mul_of_nonneg_left ((Polyannulus.norm_coeff_mul_weight_le _ _).trans (hξ_lt n).le)
                (pow_nonneg hq0.le _)
          _ = q ^ (n - k) := mul_one _
  let Q (k N : ℕ) : Polyannulus K g (r k) :=
    ∏ t ∈ Finset.range N, (1 + Polyannulus.restrict (hle_of (Nat.le_add_right k (t + 1))) (ξ (k + t + 1)))
  have hQ_norm (k N : ℕ) : ‖Q k N‖ ≤ 1 := by
    induction N with
    | zero => simp [Q]
    | succ N ih =>
      dsimp only [Q]; rw [Finset.prod_range_succ]
      have hfac : ‖1 + Polyannulus.restrict (hle_of (Nat.le_add_right k (N + 1))) (ξ (k + N + 1))‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp)
          ((hξ_bound (Nat.le_add_right k (N + 1))).trans (pow_le_one₀ hq0.le hq1.le)))
      exact (norm_mul_le _ _).trans ((mul_le_mul ih hfac (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hQ_sub (k N : ℕ) : ‖Q k N - 1‖ ≤ q := by
    induction N with
    | zero => simp [Q, hq0.le]
    | succ N ih =>
      have heq : Q k (N + 1) - 1 = (Q k N - 1) +
          Q k N * Polyannulus.restrict (hle_of (Nat.le_add_right k (N + 1))) (ξ (k + N + 1)) := by
        dsimp only [Q]; rw [Finset.prod_range_succ]; ring
      rw [heq]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
      have hxi : ‖Polyannulus.restrict (hle_of (Nat.le_add_right k (N + 1))) (ξ (k + N + 1))‖ ≤ q := by
        refine (hξ_bound (Nat.le_add_right k (N + 1))).trans ?_
        rw [Nat.add_sub_cancel_left]
        exact pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero N)
      exact (norm_mul_le _ _).trans ((mul_le_mul (hQ_norm k N) hxi (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hQ_cauchy (k : ℕ) : CauchySeq (Q k) := by
    refine cauchySeq_of_le_geometric q 1 hq1 fun N ↦ ?_
    rw [dist_eq_norm, show Q k N - Q k (N + 1) =
        -(Q k N * Polyannulus.restrict (hle_of (Nat.le_add_right k (N + 1))) (ξ (k + N + 1))) from by
      dsimp only [Q]; rw [Finset.prod_range_succ]; ring, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    have hxi := hξ_bound (Nat.le_add_right k (N + 1))
    rw [Nat.add_sub_cancel_left, pow_succ] at hxi
    calc ‖Q k N‖ * ‖Polyannulus.restrict _ (ξ (k + N + 1))‖ ≤ 1 * (q ^ N * q) :=
          mul_le_mul (hQ_norm k N) hxi (norm_nonneg _) zero_le_one
      _ ≤ 1 * q ^ N := by gcongr; exact mul_le_of_le_one_right (pow_nonneg hq0.le N) hq1.le
  choose Q_inf hQ_tendsto using fun k ↦ cauchySeq_tendsto_of_complete (hQ_cauchy k)
  have hQ_inf_sub (k : ℕ) : ‖1 - Q_inf k‖ < 1 := by
    have hle_q : ‖1 - Q_inf k‖ ≤ q := by
      rw [norm_sub_rev]
      exact le_of_tendsto ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto _ |>.comp (hQ_tendsto k))
        (.of_forall fun N ↦ hQ_sub k N)
    exact hle_q.trans_lt hq1
  have hQ_rel (k : ℕ) : Q_inf k = (1 + Polyannulus.restrict (hle k) (ξ (k + 1))) *
      Polyannulus.restrict (hle k) (Q_inf (k + 1)) := by
    have hstep (N : ℕ) : Q k (N + 1) = (1 + Polyannulus.restrict (hle k) (ξ (k + 1))) *
        Polyannulus.restrict (hle k) (Q (k + 1) N) := by
      dsimp only [Q]; rw [Finset.prod_range_succ', mul_comm _ (1 + _), map_prod]
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ Polyannulus.ext fun m ↦ ?_
      have ht : k + (t + 1) + 1 = k + 1 + t + 1 := by omega
      change (1 : Polyannulus K g (r k)).coeff m + (ξ (k + (t + 1) + 1)).coeff m =
        (1 : Polyannulus K g (r k)).coeff m + (ξ (k + 1 + t + 1)).coeff m
      rw [ht]
    have hcont : Continuous (Polyannulus.restrict (K := K) (hle k)) :=
      AddMonoidHomClass.continuous_of_bound (Polyannulus.restrict (hle k)).toAddMonoidHom 1
        fun x ↦ by simpa using Polyannulus.norm_restrict_le (hle k) x
    have hlimR := (tendsto_const_nhds.mul (hcont.continuousAt.tendsto.comp (hQ_tendsto (k + 1)))).congr
      (fun N ↦ (hstep N).symm)
    exact tendsto_nhds_unique ((hQ_tendsto k).comp (tendsto_add_atTop_nat 1)) hlimR
  let v (k : ℕ) : (Polyannulus K g (r k))ˣ := Units.oneSub (-ξ k) (by simpa using hξ_lt k) * Units.oneSub (1 - Q_inf k) (hQ_inf_sub k)
  have hv_rel (k : ℕ) : (v k : Polyannulus K g (r k)) =
      (1 + ξ k) * Polyannulus.restrict (hle k) (v (k + 1) : Polyannulus K g (r (k + 1))) := by
    simp only [v, Units.val_mul, Units.val_oneSub, sub_neg_eq_add, sub_sub_cancel, map_mul, map_add, map_one]
    rw [hQ_rel k]
  let s (n : ℕ) (j : ι) : Polyannulus K g (r n) := (v n : Polyannulus K g (r n)) * f' n j
  have hs_rel (n : ℕ) (j : ι) : Polyannulus.restrict (hle n) (s (n + 1) j) = s n j := by
    dsimp [s]; rw [map_mul, hcompat' n j, ← mul_assoc, mul_comm (Polyannulus.restrict _ _) (1 + ξ n), ← hv_rel n]
  have hs_coeff (n : ℕ) (j : ι) (m : Fin g → ℤ) : (s n j).coeff m = (s 0 j).coeff m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Polyannulus.restrict_coeff (hle n) (s (n + 1) j), hs_rel n j, ih]
  refine ⟨fun j ↦ ⟨fun m ↦ (s 0 j).coeff m, fun R ↦ ?_⟩,
    fun n ↦ v n * Units.map (EntireLaurent.toPolyannulus (r n)).toMonoidHom (g_glob n), fun n j ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hcov R
    exact (Polyannulus.restrict hn (s n j)).tendsto_zero.congr fun m ↦ by
      simp [Polyannulus.restrict_coeff, hs_coeff n j m]
  · apply Polyannulus.ext; intro m
    change (s 0 j).coeff m = _
    rw [← hs_coeff n j m]
    congr 1
    change (v n : Polyannulus K g (r n)) * (EntireLaurent.toPolyannulus (r n) (g_glob n : EntireLaurent K g) * f n j) =
      ((v n : Polyannulus K g (r n)) * EntireLaurent.toPolyannulus (r n) (g_glob n : EntireLaurent K g)) * f n j
    rw [mul_assoc]

end Lib.AlgebraicGeometry.Degeneration
