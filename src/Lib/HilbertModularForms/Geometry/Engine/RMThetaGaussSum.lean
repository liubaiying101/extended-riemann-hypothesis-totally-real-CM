module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaGaussSumOdd
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaQuadForm
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Milgram–Braun Eighth-Power Gauss Sum Identity (`gaussSum_pow_eight`)

Proves `FiniteQuadForm.gaussSum_pow_eight`: for any finite abelian group `Q` with a
`FiniteQuadForm Q`, `(∑ x : Q, F.q x) ^ 8 = (Fintype.card Q : ℂ) ^ 4`, together with
`FiniteQuadForm.shiftedGaussSum_pow_eight` for linear shifts `b · t` with `F.q t ^ 8 = 1`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.HilbertModularForms.Geometry.Engine

section MainTheorem

open FiniteQuadForm

universe u

private lemma four_nsmul_eq_zero_of_two_group {Q : Type u} [AddCommGroup Q] [Fintype Q]
    (hno8 : ∀ x : Q, ¬ 8 ∣ addOrderOf x)
    (hodd : ¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Fintype.card Q) (x : Q) : 4 • x = 0 := by
  have hdvd_card : addOrderOf x ∣ Fintype.card Q := addOrderOf_dvd_card
  have hx_pos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd_card Fintype.card_pos
  have h2pow : ∀ p ∈ (addOrderOf x).primeFactors, p = 2 := fun p hp ↦ by
    by_contra hp2
    exact hodd ⟨p, Nat.prime_of_mem_primeFactors hp, hp2, (Nat.dvd_of_mem_primeFactors hp).trans hdvd_card⟩
  have hord_pow : addOrderOf x = 2 ^ ((addOrderOf x).factorization 2) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx_pos.ne']
    rw [Finsupp.prod]; refine Finset.prod_eq_single 2 (fun p hp hp2 ↦ False.elim (hp2 (h2pow p hp))) ?_
    intro h2; simp [Finsupp.notMem_support_iff.mp h2]
  have hk_lt : (addOrderOf x).factorization 2 ≤ 2 := by
    by_contra hk3; apply hno8 x; rw [hord_pow, show (8 : ℕ) = 2 ^ 3 from rfl]
    exact Nat.pow_dvd_pow 2 (by omega)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hord_pow ▸ Nat.pow_dvd_pow 2 hk_lt)

private lemma two_group_pow_eight {Q : Type u} [AddCommGroup Q] [Fintype Q] (F : FiniteQuadForm Q)
    (hN_gt : 1 < Fintype.card Q) (hiso : ∀ x : Q, x ≠ 0 → F.q x ≠ 1)
    (hodd : ¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Fintype.card Q)
    (ih : ∀ M < Fintype.card Q, ∀ (Q' : Type u) [AddCommGroup Q'] [Fintype Q'],
      Fintype.card Q' = M → ∀ (F' : FiniteQuadForm Q'), (∑ x : Q', F'.q x) ^ 8 = (Fintype.card Q' : ℂ) ^ 4) :
    (∑ x : Q, F.q x) ^ 8 = (Fintype.card Q : ℂ) ^ 4 := by
  have hno8 (x : Q) : ¬ 8 ∣ addOrderOf x := fun ⟨m, hm⟩ ↦ by
    let y := m • x; have hm0 : 0 < m := by
      by_contra hm0
      have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos addOrderOf_dvd_card Fintype.card_pos
      rw [show m = 0 by omega, mul_zero] at hm; omega
    have hy_ord : addOrderOf y = 8 := by
      rw [addOrderOf_nsmul' x hm0.ne', hm, Nat.gcd_eq_right (dvd_mul_left m 8), Nat.mul_div_cancel _ hm0]
    have h4y_ne : 4 • y ≠ 0 := fun h0 ↦ by
      have hdvd : addOrderOf y ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
      rw [hy_ord] at hdvd; omega
    refine hiso (4 • y) h4y_ne ?_
    rw [F.q_nsmul, show (4 ^ 2 : ℕ) = 2 * 8 by norm_num, pow_mul, F.sq_q_eq_b, ← F.b_nsmul_left,
      show 8 • y = 0 from hy_ord ▸ addOrderOf_nsmul_eq_zero y, F.b_zero_left]
  have h4 := four_nsmul_eq_zero_of_two_group hno8 hodd
  have split_step (K : AddSubgroup Q) (hK_nondeg : ∀ u ∈ K, (∀ v ∈ K, F.b u v = 1) → u = 0)
      (_hK_gt : 1 < Fintype.card K) (hK8 : (∑ u : K, F.q u.1) ^ 8 = (Fintype.card K : ℂ) ^ 4) :
      (∑ x : Q, F.q x) ^ 8 = (Fintype.card Q : ℂ) ^ 4 := by
    obtain ⟨hsum, hcard_split, hperp_nondeg⟩ := F.splitting_of_nondeg K hK_nondeg
    have hperp_lt : Fintype.card (F.perp K) < Fintype.card Q := by
      rw [hcard_split]; have := Fintype.card_pos (α := F.perp K); nlinarith
    have hIH := ih _ hperp_lt (F.perp K) rfl (F.restrictSubgroup (F.perp K) hperp_nondeg)
    change (∑ v : F.perp K, F.q v.1) ^ 8 = (Fintype.card (F.perp K) : ℂ) ^ 4 at hIH
    rw [hsum, mul_pow, hK8, hIH, hcard_split]; push_cast; ring
  by_cases hb_diag : ∃ x : Q, F.b x x ≠ 1
  · obtain ⟨x, hb_ne⟩ := hb_diag; let K := AddSubgroup.zmultiples x
    by_cases h2x : 2 • x = 0
    · have hbxm : F.b x x = -1 := (sq_eq_one_iff.mp (by rw [← F.b_nsmul_left, h2x, F.b_zero_left])).resolve_left hb_ne
      have hx_ord : addOrderOf x = 2 := (addOrderOf_eq_iff (by omega)).mpr
        ⟨h2x, fun m hm _ h0 ↦ by
          have : m = 1 := by omega
          subst this; simp at h0; subst h0; exact hb_ne (F.b_zero_left 0)⟩
      let eK := zmultiplesFinEquiv x (by omega) hx_ord
      have hK_card : Fintype.card K = 2 := by rw [← Fintype.card_congr eK, Fintype.card_fin]
      refine split_step K (fun u hu huv ↦ by
        obtain ⟨i, hi⟩ := eK.surjective ⟨u, hu⟩; have hux : u = i.1 • x := congrArg Subtype.val hi.symm
        fin_cases i
        · simpa using hux
        · exfalso; apply hb_ne; have h1 := huv x (AddSubgroup.mem_zmultiples x)
          simp only [hux, one_smul] at h1; exact h1)
        (by omega) (by
          rw [hK_card, ← Equiv.sum_comp eK, Fin.sum_univ_two]
          change (F.q ((0 : Fin 2).1 • x) + F.q ((1 : Fin 2).1 • x)) ^ 8 = _
          simp only [Fin.val_zero, Fin.val_one, zero_smul, one_smul, F.q_zero]
          have h12 : (1 + F.q x) ^ 2 = 2 * F.q x := by
            have := F.sq_q_eq_b x; rw [hbxm] at this; linear_combination this
          rw [show (1 + F.q x) ^ 8 = ((1 + F.q x) ^ 2) ^ 4 by ring, h12, mul_pow,
            show F.q x ^ 4 = (F.q x ^ 2) ^ 2 by ring, F.sq_q_eq_b, hbxm]; norm_num)
    · have hbyy : F.b (2 • x) (2 • x) = 1 := by
        rw [F.b_nsmul_left, F.b_nsmul_right, ← pow_mul, show 2 * 2 = 4 by norm_num, ← F.b_nsmul_left, h4 x, F.b_zero_left]
      have hqy : F.q (2 • x) = -1 := (sq_eq_one_iff.mp (by rw [F.sq_q_eq_b, hbyy])).resolve_left (hiso (2 • x) h2x)
      have hbx2 : F.b x x ^ 2 = -1 := by
        rw [← F.sq_q_eq_b, ← pow_mul, show 2 * 2 = 2 ^ 2 by norm_num, ← F.q_nsmul, hqy]
      have hx_ord : addOrderOf x = 4 := (addOrderOf_eq_iff (by omega)).mpr ⟨h4 x, fun m hm hm0 h0 ↦ by
        interval_cases m
        · simp at h0; exact h2x (by rw [h0, smul_zero])
        · exact h2x h0
        · apply h2x
          have h43 : 4 • x - 3 • x = x := by rw [show 4 • x = 3 • x + x from succ_nsmul x 3, add_sub_cancel_left]
          have hx0 : x = 0 := by rw [← h43, h4 x, h0, sub_self]
          rw [hx0, smul_zero]⟩
      let eK := zmultiplesFinEquiv x (by omega) hx_ord
      have hK_card : Fintype.card K = 4 := by rw [← Fintype.card_congr eK, Fintype.card_fin]
      refine split_step K (fun u hu huv ↦ by
        obtain ⟨i, hi⟩ := eK.surjective ⟨u, hu⟩; have hux : u = i.1 • x := congrArg Subtype.val hi.symm
        have hb1 : F.b (i.1 • x) x = 1 := hux ▸ huv x (AddSubgroup.mem_zmultiples x)
        fin_cases i
        · simpa using hux
        · simp at hb1; exact absurd hb1 hb_ne
        · rw [F.b_nsmul_left] at hb1; norm_num [hbx2] at hb1
        · rw [F.b_nsmul_left] at hb1
          have hbx4 : F.b x x ^ 4 = 1 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, hbx2]; norm_num
          have h3 : F.b x x ^ 3 = 1 := hb1
          exact absurd (show F.b x x = 1 by linear_combination -(F.b x x) * h3 + hbx4) hb_ne)
        (by omega) (by
          rw [hK_card, ← Equiv.sum_comp eK, Fin.sum_univ_four]
          change (F.q ((0 : Fin 4).1 • x) + F.q ((1 : Fin 4).1 • x) +
            F.q ((2 : Fin 4).1 • x) + F.q ((3 : Fin 4).1 • x)) ^ 8 = _
          simp only [Fin.val_zero, Fin.val_one, zero_smul, one_smul]
          change (F.q 0 + F.q x + F.q (2 • x) + F.q (3 • x)) ^ 8 = _
          have h3x : 3 • x = -x := eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul, h4 x])
          rw [F.q_zero, hqy, h3x, F.q_neg, show (1 + F.q x + -1 + F.q x) = 2 * F.q x by ring,
            mul_pow, show F.q x ^ 8 = ((F.q x ^ 2) ^ 2) ^ 2 by ring, F.sq_q_eq_b, hbx2]; norm_num)
  · push Not at hb_diag
    have h2_all (z : Q) : 2 • z = 0 := by
      have hq2 : F.q z ^ 2 = 1 := by rw [F.sq_q_eq_b, hb_diag z]
      have hq2z : F.q (2 • z) = 1 := by rw [F.q_nsmul, show 2 ^ 2 = 2 * 2 by norm_num, pow_mul, hq2, one_pow]
      by_contra hnz; exact hiso (2 • z) hnz hq2z
    have hqm1 (z : Q) (hz : z ≠ 0) : F.q z = -1 :=
      (sq_eq_one_iff.mp (by rw [F.sq_q_eq_b, hb_diag z])).resolve_left (hiso z hz)
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hN_gt
    obtain ⟨y, hy0⟩ := exists_ne (0 : Q)
    have hv_ex : ∃ v : Q, F.b y v ≠ 1 := by by_contra h; push Not at h; exact hy0 (F.b_nondeg y h)
    obtain ⟨v, hbyv_ne⟩ := hv_ex
    have hbyv : F.b y v = -1 := (sq_eq_one_iff.mp (by rw [← F.b_nsmul_left, h2_all y, F.b_zero_left])).resolve_left hbyv_ne
    have hv0 : v ≠ 0 := fun h0 ↦ hbyv_ne (by simp [h0, F.b_zero_right])
    have hyvp : y + v ≠ 0 := fun h0 ↦ by
      have := congrArg (F.b y ·) h0; rw [F.b_add_right, hb_diag y, hbyv, F.b_zero_right, one_mul] at this
      norm_num at this
    let K := AddSubgroup.zmultiples y ⊔ AddSubgroup.zmultiples v
    let φ : Fin 2 × Fin 2 → K := fun p ↦ ⟨p.1.1 • y + p.2.1 • v, K.add_mem
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨p.1.1, by simp⟩))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨p.2.1, by simp⟩))⟩
    have hφ_inj : Function.Injective φ := fun ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ hp ↦ by
      have heq : i₁ • y + j₁ • v = i₂ • y + j₂ • v := congrArg Subtype.val hp
      have hy_b := congrArg (F.b · y) heq; have hv_b := congrArg (F.b · v) heq
      simp only [F.b_add_left', F.b_nsmul_left, hb_diag, F.b_symm v y, hbyv, one_pow, one_mul, mul_one] at hy_b hv_b
      have hi : i₁ = i₂ := by interval_cases i₁ <;> interval_cases i₂ <;> first | rfl | (exfalso; norm_num at hv_b)
      have hj : j₁ = j₂ := by interval_cases j₁ <;> interval_cases j₂ <;> first | rfl | (exfalso; norm_num at hy_b)
      ext <;> simp [hi, hj]
    have hφ_surj : Function.Surjective φ := fun u ↦ by
      obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := AddSubgroup.mem_sup.mp u.2
      obtain ⟨k₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu₁
      obtain ⟨k₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu₂
      have hmod (z : Q) (hz2 : 2 • z = 0) (k : ℤ) : (k % 2).toNat • z = k • z := by
        have h2z : (2 : ℤ) • z = 0 := by exact_mod_cast hz2
        have hnat : ((k % 2).toNat : ℤ) = k % 2 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
        have hdiv : k = (k / 2) * (2 : ℤ) + k % 2 := by rw [Int.emod_def]; ring
        conv_rhs => rw [hdiv, add_zsmul, mul_zsmul, h2z, zsmul_zero, zero_add, ← hnat, natCast_zsmul]
      refine ⟨(⟨(k₁ % 2).toNat, by have := Int.emod_lt_of_pos k₁ (by decide : (0 : ℤ) < 2); omega⟩,
        ⟨(k₂ % 2).toNat, by have := Int.emod_lt_of_pos k₂ (by decide : (0 : ℤ) < 2); omega⟩), Subtype.ext ?_⟩
      dsimp [φ]; rw [hmod y (h2_all y) k₁, hmod v (h2_all v) k₂, hu]
    let eK := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have hK_card : Fintype.card K = 4 := by rw [← Fintype.card_congr eK, Fintype.card_prod, Fintype.card_fin]
    refine split_step K (fun u hu huv ↦ by
      obtain ⟨p, hp⟩ := eK.surjective ⟨u, hu⟩; have hup : u = p.1.1 • y + p.2.1 • v := congrArg Subtype.val hp.symm
      have hy1 : F.b u y = 1 := huv y (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y))
      have hv1 : F.b u v = 1 := huv v (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples v))
      rw [hup, F.b_add_left', F.b_nsmul_left, F.b_nsmul_left, hb_diag y, F.b_symm v y, hbyv, one_pow, one_mul] at hy1
      rw [hup, F.b_add_left', F.b_nsmul_left, F.b_nsmul_left, hbyv, hb_diag v, one_pow, mul_one] at hv1
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp_all)
      (by omega) (by
        rw [hK_card, ← Equiv.sum_comp eK, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        change (F.q ((0 : Fin 2).1 • y + (0 : Fin 2).1 • v) + F.q ((0 : Fin 2).1 • y + (1 : Fin 2).1 • v) +
          (F.q ((1 : Fin 2).1 • y + (0 : Fin 2).1 • v) + F.q ((1 : Fin 2).1 • y + (1 : Fin 2).1 • v))) ^ 8 = _
        simp only [Fin.val_zero, Fin.val_one, zero_smul, one_smul, zero_add, add_zero, F.q_zero,
          hqm1 y hy0, hqm1 v hv0, hqm1 (y + v) hyvp]; norm_num)

/-- **Milgram–Braun Eighth-Power Gauss Sum Identity**:
for any finite abelian group `Q` with a `FiniteQuadForm Q`,
`(∑ x : Q, F.q x) ^ 8 = (Fintype.card Q : ℂ) ^ 4`. -/
theorem FiniteQuadForm.gaussSum_pow_eight {Q : Type u} [AddCommGroup Q] [Fintype Q]
    (F : FiniteQuadForm Q) :
    (∑ x : Q, F.q x) ^ 8 = (Fintype.card Q : ℂ) ^ 4 := by
  suffices h : ∀ (N : ℕ) (Q : Type u) [AddCommGroup Q] [Fintype Q],
      Fintype.card Q = N → ∀ (F : FiniteQuadForm Q),
      (∑ x : Q, F.q x) ^ 8 = (Fintype.card Q : ℂ) ^ 4 from h _ Q rfl F
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Q _ _ hcard F
    by_cases h1 : N = 1
    · have : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [Fintype.sum_subsingleton _ 0, F.q_zero, one_pow, hcard, h1, Nat.cast_one, one_pow]
    have hN_gt : 1 < N := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(hcard ▸ Fintype.card_pos).ne', h1⟩
    by_cases hiso : ∃ x : Q, x ≠ 0 ∧ F.q x = 1
    · obtain ⟨x, hx0, hqx⟩ := hiso; let H := AddSubgroup.zmultiples x
      have hH_iso : ∀ h ∈ H, F.q h = 1 := fun h hh ↦ by
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
        cases k <;> simp [F.q_nsmul, F.q_neg, hqx]
      obtain ⟨F', hsum, hcard_tot⟩ := F.isotropic_quotient_reduction H hH_iso
      have hH_gt : 1 < Fintype.card H :=
        Fintype.one_lt_card_iff.mpr ⟨⟨x, AddSubgroup.mem_zmultiples x⟩, ⟨0, H.zero_mem⟩, by simp [hx0]⟩
      have hH_sq : 1 < Fintype.card H ^ 2 := one_lt_pow₀ hH_gt (by decide)
      have hQ'_lt : Fintype.card (F.perp H ⧸ H.addSubgroupOf (F.perp H)) < N := by
        rw [← hcard, hcard_tot]; have := Fintype.card_pos (α := F.perp H ⧸ H.addSubgroupOf (F.perp H)); nlinarith
      rw [hsum, mul_pow, ih _ hQ'_lt _ rfl F', hcard_tot]; push_cast; ring
    push Not at hiso
    by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ N
    · obtain ⟨p, hp_prime, hp_ne2, hp_dvd⟩ := hodd; have : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (hcard.symm ▸ hp_dvd)
      have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hx; exact hp_prime.ne_one hx.symm
      have hb_ne : F.b x x ≠ 1 := fun hbe ↦ hiso x hx0 <| by
        have hpx : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
        have hsq : F.q x ^ 2 = 1 := by rw [F.sq_q_eq_b, hbe]
        have hp2 : F.q x ^ (p ^ 2) = 1 := by rw [← F.q_nsmul, hpx, F.q_zero]
        rcases sq_eq_one_iff.mp hsq with hq1 | hqm1
        · exact hq1
        · exfalso; rw [hqm1, ((hp_prime.odd_of_ne_two hp_ne2).pow).neg_one_pow] at hp2; norm_num at hp2
      let K := AddSubgroup.zmultiples x
      have hK_card : Fintype.card K = p := by
        rw [← Fintype.card_congr (zmultiplesFinEquiv x hp_prime.pos hx), Fintype.card_fin]
      have hK_nondeg : ∀ u ∈ K, (∀ v ∈ K, F.b u v = 1) → u = 0 := fun u hu huv ↦ by
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
        have hbx1 : F.b (k • x) x = 1 := huv x (AddSubgroup.mem_zmultiples x)
        have hb_pow : F.b x x ^ k = 1 := by
          cases k with
          | ofNat a => simpa [F.b_nsmul_left] using hbx1
          | negSucc a => simpa [F.b_neg_left, F.b_nsmul_left] using hbx1
        have hpx : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
        have hbp : F.b x x ^ p = 1 := by rw [← F.b_nsmul_left, hpx, F.b_zero_left]
        have hdvd : p ∣ k.natAbs := by
          by_contra hnd
          have hcop : Nat.Coprime k.natAbs p := (hp_prime.coprime_iff_not_dvd.mpr hnd).symm
          have hg : (k.natAbs : ℤ) * Nat.gcdA k.natAbs p + p * Nat.gcdB k.natAbs p = 1 := by
            have h := Nat.gcd_eq_gcd_ab k.natAbs p; rw [hcop] at h; exact h.symm
          have hb_abs : F.b x x ^ (k.natAbs : ℤ) = 1 := by
            cases k with
            | ofNat a => simpa [zpow_natCast] using hb_pow
            | negSucc a =>
              rw [Int.natAbs_negSucc, zpow_natCast]
              rw [zpow_negSucc] at hb_pow
              exact inv_eq_one.mp hb_pow
          exact hb_ne <| by
            calc F.b x x = F.b x x ^ (1 : ℤ) := (zpow_one _).symm
              _ = (F.b x x ^ (k.natAbs : ℤ)) ^ Nat.gcdA k.natAbs p *
                    (F.b x x ^ (p : ℤ)) ^ Nat.gcdB k.natAbs p := by
                  rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ (F.b_ne_zero x x), hg]
              _ = 1 := by rw [hb_abs, zpow_natCast, hbp, one_zpow, one_zpow, mul_one]
        have hdiv : k = (k / p) * (p : ℤ) + k % p := by rw [Int.emod_def]; ring
        have hpz : (p : ℤ) • x = 0 := by rw [natCast_zsmul, ← hx]; exact addOrderOf_nsmul_eq_zero x
        have hrem : k % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hdvd)
        rw [hdiv, add_zsmul, mul_zsmul, hpz, zsmul_zero, hrem, zero_zsmul, zero_add]
      obtain ⟨hsum, hcard_split, hperp_nondeg⟩ := F.splitting_of_nondeg K hK_nondeg
      let xK : K := ⟨x, AddSubgroup.mem_zmultiples x⟩
      have hxK_ord : addOrderOf xK = p := (addOrderOf_eq_iff hp_prime.pos).mpr
        ⟨Subtype.ext (hx ▸ addOrderOf_nsmul_eq_zero x), fun m _ hm_pos h0 ↦ by
          have hd0 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrArg Subtype.val h0)
          rw [hx] at hd0; exact absurd (Nat.le_of_dvd hm_pos hd0) (by omega)⟩
      have hK4 := odd_prime_pow_four_of_quadForm p hp_ne2 (F.restrictSubgroup K hK_nondeg) hK_card xK hxK_ord hb_ne
      change (∑ u : K, F.q u.1) ^ 4 = (p : ℂ) ^ 2 at hK4
      have hperp_lt : Fintype.card (F.perp K) < N := by
        rw [← hcard, hcard_split, hK_card]; have := hp_prime.two_le; have := Fintype.card_pos (α := F.perp K); nlinarith
      have hIH := ih _ hperp_lt (F.perp K) rfl (F.restrictSubgroup (F.perp K) hperp_nondeg)
      change (∑ v : F.perp K, F.q v.1) ^ 8 = (Fintype.card (F.perp K) : ℂ) ^ 4 at hIH
      rw [hsum, mul_pow, show (∑ u : K, F.q u.1) ^ 8 = ((∑ u : K, F.q u.1) ^ 4) ^ 2 by ring,
        hK4, hIH, hcard_split, hK_card]; push_cast; ring
    · exact two_group_pow_eight F (hcard ▸ hN_gt) hiso (hcard ▸ hodd) fun M hM Q' _ _ hc F' ↦
        ih M (hcard ▸ hM) Q' hc F'

/-- Linearly shifted quadratic Gauss sum eighth-power identity. -/
theorem FiniteQuadForm.shiftedGaussSum_pow_eight {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (F : FiniteQuadForm Q) (t : Q) (ht : F.q t ^ 8 = 1) :
    (∑ x : Q, F.q x * F.b x t) ^ 8 = (Fintype.card Q : ℂ) ^ 4 := by
  have hsum : ∑ x : Q, F.q x * F.b x t = (F.q t)⁻¹ * ∑ y : Q, F.q y := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.addRight t) (fun _ ↦ by simp) fun x _ ↦ ?_
    change F.q x * F.b x t = (F.q t)⁻¹ * F.q (x + t)
    rw [F.q_add x t]; field_simp [F.q_ne_zero t]
  rw [hsum, mul_pow, inv_pow, ht, inv_one, one_mul, F.gaussSum_pow_eight]

end MainTheorem

end Lib.HilbertModularForms.Geometry.Engine
