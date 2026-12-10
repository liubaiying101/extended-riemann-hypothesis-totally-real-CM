module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Quaternion.Existence
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finiteness of ramified finite places for global quaternion algebras

Proves `QuatAlg.finite_ramFinPlaces`: every global quaternion algebra `D/F` is ramified at only
finitely many finite places, via pigeonhole on conics over finite residue fields and Hensel lifting
at places `v ∤ 2ab`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private lemma card_image_add_mul_sq {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (c₀ : k) {c₁ : k} (hc₁ : c₁ ≠ 0) :
    Fintype.card k + 1 ≤ 2 * (Finset.image (fun x : k ↦ c₀ + c₁ * x ^ 2) Finset.univ).card := by
  let f : k → k := fun x ↦ c₀ + c₁ * x ^ 2
  let S : Finset k := Finset.univ.erase 0
  have hle : S.card ≤ ∑ _u ∈ S.image f, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) fun _ hx ↦ Finset.mem_image_of_mem _ hx]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hu
    refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      ((Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ ?_).trans Finset.card_le_two)
    have hsq : x ^ 2 = x₀ ^ 2 := mul_left_cancel₀ hc₁ (add_left_cancel (Finset.mem_filter.mp hx).2)
    simpa [Finset.mem_insert, Finset.mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have h0_mem : c₀ ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have h0_not : c₀ ∉ S.image f := fun h ↦ by
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hx).1 (sq_eq_zero_iff.mp (mul_left_cancel₀ hc₁ (by simpa [f] using hfx)))
  have hsub : S.image f ⊆ (Finset.univ.image f).erase c₀ := fun u hu ↦ by
    obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hu
    exact Finset.mem_erase.mpr ⟨fun h ↦ h0_not (h ▸ hu),
      hyu ▸ Finset.mem_image_of_mem f (Finset.erase_subset _ _ hy)⟩
  have h1 : S.card = Fintype.card k - 1 := by simp [S]
  have h2 : (S.image f).card ≤ (Finset.univ.image f).card - 1 := by
    simpa [Finset.card_erase_of_mem h0_mem] using Finset.card_le_card hsub
  have h3 : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨c₀, h0_mem⟩
  rw [Finset.sum_const, smul_eq_mul] at hle
  change Fintype.card k + 1 ≤ 2 * (Finset.univ.image f).card
  omega

private lemma finiteField_exists_sq_conic {k : Type*} [Field k] [Finite k]
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ x y : k, a * x ^ 2 + b * y ^ 2 = 1 := by
  classical
  let _ := Fintype.ofFinite k
  let S₁ := Finset.image (fun x : k ↦ 0 + a * x ^ 2) Finset.univ
  let S₂ := Finset.image (fun y : k ↦ 1 + (-b) * y ^ 2) Finset.univ
  have h1 := card_image_add_mul_sq (0 : k) ha
  have h2 := card_image_add_mul_sq (1 : k) (neg_ne_zero.mpr hb)
  have hnonempty : ¬ Disjoint S₁ S₂ := fun hd ↦ by
    have hunion := Finset.card_union_of_disjoint hd
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card k := Finset.card_le_univ _
    change Fintype.card k + 1 ≤ 2 * S₁.card at h1
    change Fintype.card k + 1 ≤ 2 * S₂.card at h2
    omega
  obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnonempty
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hu1
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hu2
  exact ⟨x, y, by linear_combination hx - hy⟩

private lemma hensel_lift_sq_locField (v : New.FinPlace F)
    (h2 : Valued.v (2 : New.LocField v) = 1) {c x₀ : New.LocField v}
    (hx₀ : Valued.v x₀ = 1) (hdiff : Valued.v (x₀ ^ 2 - c) < 1) :
    ∃ x : New.LocField v, x ^ 2 = c := by
  let r := Valued.v (x₀ ^ 2 - c)
  by_cases hr0 : r = 0
  · exact ⟨x₀, sub_eq_zero.mp (Valued.v.zero_iff.mp hr0)⟩
  let x : ℕ → New.LocField v := Nat.rec x₀ fun _ y ↦ (y ^ 2 + c) / (2 * y)
  have hstep (n : ℕ) (hxn : Valued.v (x n) = 1) :
      x (n + 1) - x n = (c - x n ^ 2) / (2 * x n) ∧
      x (n + 1) ^ 2 - c = ((x n ^ 2 - c) / (2 * x n)) ^ 2 ∧ Valued.v (2 * x n) = 1 := by
    have h2x : Valued.v (2 * x n) = 1 := by rw [map_mul, h2, hxn, mul_one]
    have h2x_ne : (2 * x n : New.LocField v) ≠ 0 := Valued.v.zero_iff.not.mp (h2x ▸ one_ne_zero)
    have hx1 : x (n + 1) = (x n ^ 2 + c) / (2 * x n) := rfl
    refine ⟨?_, ?_, h2x⟩ <;> rw [hx1] <;> field_simp [h2x_ne, right_ne_zero_of_mul h2x_ne] <;> ring
  have hx_step (n : ℕ) : Valued.v (x n) = 1 ∧ Valued.v (x n ^ 2 - c) ≤ r ^ (n + 1) := by
    induction n with
    | zero => exact ⟨hx₀, by simp [x, r]⟩
    | succ n ih =>
      obtain ⟨hsub, hsq, h2x⟩ := hstep n ih.1
      have hlt : Valued.v (x (n + 1) - x n) < 1 := by
        rw [hsub, map_div₀, h2x, div_one, Valuation.map_sub_swap]
        exact ih.2.trans_lt (pow_lt_one₀ zero_le hdiff (Nat.succ_ne_zero n))
      refine ⟨ih.1 ▸ Valuation.map_eq_of_sub_lt _ (ih.1 ▸ hlt), ?_⟩
      rw [hsq, map_pow, map_div₀, h2x, div_one]
      calc Valued.v (x n ^ 2 - c) ^ 2 ≤ (r ^ (n + 1)) ^ 2 := pow_le_pow_left' ih.2 2
        _ = r ^ (n + 1) * r ^ (n + 1) := sq _
        _ ≤ r ^ (n + 1) * r := mul_le_mul_of_nonneg_left
            (pow_le_of_le_one zero_le hdiff.le (Nat.succ_ne_zero n)) zero_le
        _ = r ^ (n + 2) := (pow_succ _ _).symm
  have hdiff_tail (N k : ℕ) : Valued.v (x (N + k) - x N) ≤ r ^ (N + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega, ← sub_add_sub_cancel (x (N + k + 1)) (x (N + k)) (x N)]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      obtain ⟨hsub, _, h2x⟩ := hstep (N + k) (hx_step (N + k)).1
      rw [hsub, map_div₀, h2x, div_one, Valuation.map_sub_swap]
      exact (hx_step (N + k)).2.trans (pow_le_pow_right_of_le_one' hdiff.le (by omega))
  have hr_tend (γ : (Valued.v (R := New.LocField v)).ValueGroup₀ˣ) :
      ∃ N : ℕ, r ^ (N + 1) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hr0
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    have hk_add : Multiplicative.toAdd k ≤ -1 :=
      Int.le_sub_one_of_lt (WithZero.coe_lt_coe.mp (hk ▸ hdiff : (k : WithZero (Multiplicative ℤ)) < 1))
    refine ⟨(Multiplicative.toAdd m).natAbs + 1, ?_⟩
    rw [← hm, ← hk, ← WithZero.coe_pow, WithZero.coe_lt_coe]
    change Multiplicative.toAdd (k ^ ((Multiplicative.toAdd m).natAbs + 1 + 1)) < Multiplicative.toAdd m
    rw [toAdd_pow, nsmul_eq_mul]
    have hm_le : -((Multiplicative.toAdd m).natAbs : ℤ) ≤ Multiplicative.toAdd m := by
      have := neg_abs_le (Multiplicative.toAdd m)
      rwa [Int.abs_eq_natAbs] at this
    have hmul_le : ((Multiplicative.toAdd m).natAbs + 1 + 1 : ℤ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) - 2 := by
      have := mul_le_mul_of_nonneg_left hk_add (by omega : (0 : ℤ) ≤ (Multiplicative.toAdd m).natAbs + 1 + 1)
      linarith
    have hmul_nat : ((Multiplicative.toAdd m).natAbs + 1 + 1 : ℕ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) - 2 := by
      convert hmul_le using 2
      push_cast; rfl
    linarith
  have hcauchy : CauchySeq x := by
    rw [cauchySeq_iff]
    intro s hs
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity (New.LocField v) _).mem_iff.mp hs
    obtain ⟨N, hN⟩ := hr_tend γ
    refine ⟨N, fun m hm n hn ↦ hγ ?_⟩
    change Valued.v.restrict (x n - x m) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding, ← sub_add_sub_cancel (x n) (x N) (x m)]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hdiff_tail N k).trans_lt hN
    · rw [Valuation.map_sub_swap]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact (hdiff_tail N k).trans_lt hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzero : Filter.Tendsto (fun n ↦ x n ^ 2 - c) Filter.atTop (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero (New.LocField v) _).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := hr_tend γ
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    change Valued.v.restrict (x n ^ 2 - c) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt ((hx_step n).2.trans (pow_le_pow_right_of_le_one' hdiff.le (Nat.succ_le_succ hn))) hN
  exact ⟨L, sub_eq_zero.mp (tendsto_nhds_unique ((hL.pow 2).sub tendsto_const_nhds) hzero)⟩

private lemma exists_local_conic_of_val_eq_one (v : New.FinPlace F)
    (h2 : Valued.v (algebraMap F (New.LocField v) 2) = 1)
    {a b : New.LocField v} (ha : Valued.v a = 1) (hb : Valued.v b = 1) :
    ∃ x y : New.LocField v, a * x ^ 2 + b * y ^ 2 = 1 := by
  let R := New.LocInt v
  let toInt {z : New.LocField v} (hz : Valued.v z = 1) : R := ⟨z, New.mem_LocInt.mpr hz.le⟩
  have res_ne {z : New.LocField v} (hz : Valued.v z = 1) :
      (IsLocalRing.residue R (toInt hz) : New.ResField v) ≠ 0 := by
    have hzne : z ≠ 0 := Valued.v.zero_iff.not.mp (hz ▸ one_ne_zero)
    exact (IsUnit.map (IsLocalRing.residue R) ⟨⟨toInt hz, toInt (by rw [map_inv₀, hz, inv_one]),
      Subtype.ext (by simp [toInt, mul_inv_cancel₀ hzne]),
      Subtype.ext (by simp [toInt, inv_mul_cancel₀ hzne])⟩, rfl⟩).ne_zero
  obtain ⟨x₀, y₀, hxy₀⟩ := finiteField_exists_sq_conic (k := New.ResField v) (res_ne ha) (res_ne hb)
  obtain ⟨x₁, hx₁⟩ := IsLocalRing.residue_surjective x₀
  obtain ⟨y₁, hy₁⟩ := IsLocalRing.residue_surjective y₀
  wlog hx0 : x₀ ≠ 0 generalizing a b x₀ y₀ x₁ y₁
  · obtain ⟨y, x, h⟩ := this hb ha y₀ x₀ (by linear_combination hxy₀) y₁ hy₁ x₁ hx₁
      (fun h ↦ by simp [not_ne_iff.mp hx0, h] at hxy₀)
    exact ⟨x, y, by linear_combination h⟩
  have hA_ne : a ≠ 0 := Valued.v.zero_iff.not.mp (ha ▸ one_ne_zero)
  let diff : R := toInt ha * x₁ ^ 2 + toInt hb * y₁ ^ 2 - 1
  have hdiff_lt : Valued.v (a * (x₁ : New.LocField v) ^ 2 + b * (y₁ : New.LocField v) ^ 2 - 1) < 1 := by
    have hmem : a * (x₁ : New.LocField v) ^ 2 + b * (y₁ : New.LocField v) ^ 2 - 1 ∈ R := by
      simpa [diff, toInt] using diff.property
    refine lt_of_le_of_ne (New.mem_LocInt.mp hmem) fun h1 ↦ (res_ne h1) ?_
    have hdiff_eq : toInt h1 = diff := Subtype.ext (by simp [diff, toInt])
    rw [hdiff_eq]
    simp only [diff, map_sub, map_add, map_mul, map_pow, map_one]
    change (IsLocalRing.residue R (toInt ha) : New.ResField v) *
      (IsLocalRing.residue R x₁ : New.ResField v) ^ 2 +
      (IsLocalRing.residue R (toInt hb) : New.ResField v) *
      (IsLocalRing.residue R y₁ : New.ResField v) ^ 2 - 1 = 0
    rw [hx₁, hy₁, hxy₀, sub_self]
  have hx1_val : Valued.v (x₁ : New.LocField v) = 1 := by
    refine le_antisymm (New.mem_LocInt.mp x₁.property) (not_lt.mp fun hlt ↦ hx0 ?_)
    rw [← hx₁]
    change IsLocalRing.residue R x₁ = 0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    rintro ⟨u, rfl⟩
    have hmul : Valued.v ((u : R) : New.LocField v) * Valued.v ((u.inv : R) : New.LocField v) = 1 := by
      rw [← map_mul]
      change Valued.v (((u : R) * u.inv : R) : New.LocField v) = 1
      rw [u.val_inv]; simp
    have hlt' : Valued.v ((u : R) : New.LocField v) * Valued.v ((u.inv : R) : New.LocField v) < 1 :=
      (mul_le_mul_of_nonneg_left (New.mem_LocInt.mp u.inv.property) zero_le).trans_lt (by simpa using hlt)
    exact hlt'.ne hmul
  let c : New.LocField v := (1 - b * (y₁ : New.LocField v) ^ 2) / a
  have hc_diff : Valued.v ((x₁ : New.LocField v) ^ 2 - c) < 1 := by
    have heq : (x₁ : New.LocField v) ^ 2 - c =
        (a * (x₁ : New.LocField v) ^ 2 + b * (y₁ : New.LocField v) ^ 2 - 1) / a := by
      dsimp [c]; field_simp [hA_ne]; ring
    rwa [heq, map_div₀, ha, div_one]
  obtain ⟨x, hx⟩ := hensel_lift_sq_locField v (by simpa only [map_ofNat] using h2) hx1_val hc_diff
  exact ⟨x, (y₁ : New.LocField v), by rw [hx]; dsimp [c]; field_simp [hA_ne]; ring⟩

/-- Every global quaternion algebra over `F` is ramified at only finitely many finite places. -/
theorem QuatAlg.finite_ramFinPlaces (D : QuatAlg F) : D.ramFinPlaces.Finite := by
  let S : Set (New.FinPlace F) :=
    {v | Valued.v ((New.principalIdele (Units.mk0 (2 : F) two_ne_zero)).val v) ≠ 1} ∪
    {v | Valued.v ((New.principalIdele (Units.mk0 D.a D.ha)).val v) ≠ 1} ∪
    {v | Valued.v ((New.principalIdele (Units.mk0 D.b D.hb)).val v) ≠ 1}
  have hS : S.Finite :=
    ((New.finite_setOf_valued_val_ne_one _).union (New.finite_setOf_valued_val_ne_one _)).union
      (New.finite_setOf_valued_val_ne_one _)
  refine hS.subset fun v hv ↦ by_contra fun hnot ↦ hv ((D.isSplitAtFinPlace_iff v).mpr ?_)
  exact exists_local_conic_of_val_eq_one v
    (not_not.mp fun h ↦ hnot (Or.inl (Or.inl h)))
    (not_not.mp fun h ↦ hnot (Or.inl (Or.inr h)))
    (not_not.mp fun h ↦ hnot (Or.inr h))

end Lib.HilbertGalois
