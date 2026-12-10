module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaQuadForm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Star.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.WLOG

/-!
# Odd-Prime Fourth-Power Gauss Sum Identity for Finite Quadratic Modules

Proves `odd_prime_pow_four_of_quadForm`: on any nondegenerate `FiniteQuadForm K` of odd prime
order `p`, `(∑ u : K, FK.q u) ^ 4 = (p : ℂ) ^ 2`. Also provides `zmultiplesFinEquiv`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Equivalence `Fin m ≃ AddSubgroup.zmultiples x` for an element of additive order `m > 0`. -/
def zmultiplesFinEquiv {Q : Type*} [AddCommGroup Q] (x : Q) {m : ℕ} (hm : 0 < m)
    (hx : addOrderOf x = m) : Fin m ≃ AddSubgroup.zmultiples x :=
  Equiv.ofBijective (fun i : Fin m ↦ ⟨i.1 • x, AddSubgroup.mem_zmultiples_iff.mpr ⟨i.1, by simp⟩⟩)
    ⟨fun i j hij ↦ by
      have heq : i.1 • x = j.1 • x := congrArg Subtype.val hij
      wlog hle : i.1 ≤ j.1 with H
      · exact (H x hm hx j i hij.symm heq.symm (Nat.le_of_not_le hle)).symm
      have h0 : (j.1 - i.1) • x = 0 := by
        rw [← Nat.sub_add_cancel hle, add_smul] at heq
        have hsub := congrArg (· - i.1 • x) heq
        simp only [sub_self, add_sub_cancel_right] at hsub; exact hsub.symm
      have hdvd0 : addOrderOf x ∣ j.1 - i.1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
      have hdvd : m ∣ j.1 - i.1 := by rwa [hx] at hdvd0
      exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega),
     fun u ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp u.2
      have hmx : m • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
      have hmz : (m : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hmx
      have hk' : (k % m).toNat • x = k • x := by
        have hnn : 0 ≤ k % m := Int.emod_nonneg k (by omega)
        have hnat : ((k % m).toNat : ℤ) = k % m := Int.toNat_of_nonneg hnn
        have hdiv : k = (k / m) * (m : ℤ) + k % m := by rw [Int.emod_def]; ring
        conv_rhs => rw [hdiv, add_zsmul, mul_zsmul, hmz, zsmul_zero, zero_add, ← hnat, natCast_zsmul]
      have hlt : (k % m).toNat < m := by have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hm); omega
      exact ⟨⟨_, hlt⟩, Subtype.ext (hk'.trans hk)⟩⟩

private def zmodNsmulEquiv {p : ℕ} [Fact p.Prime] {K : Type*} [AddCommGroup K] [Fintype K]
    (hcard : Fintype.card K = p) (x : K) (hx : addOrderOf x = p) : ZMod p ≃ K :=
  let hinj : Function.Injective (fun k : ZMod p ↦ k.val • x) := by
    intro k₁ k₂ heq; dsimp only at heq; wlog hle : k₁.val ≤ k₂.val with H
    · exact (H hcard x hx heq.symm (Nat.le_of_not_le hle)).symm
    have h0 : (k₂.val - k₁.val) • x = 0 := by
      rw [← Nat.sub_add_cancel hle, add_smul] at heq
      have hsub := congrArg (· - k₁.val • x) heq
      simp only [sub_self, add_sub_cancel_right] at hsub; exact hsub.symm
    have hdvd0 : addOrderOf x ∣ (k₂.val - k₁.val) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have hdvd : p ∣ (k₂.val - k₁.val) := by rwa [hx] at hdvd0
    exact ZMod.val_injective p (by
      have h0' := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt k₂))
      omega)
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩)

/-- Fourth-power Gauss sum identity for an anisotropic quadratic module of odd prime order `p`. -/
theorem odd_prime_pow_four_of_quadForm (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {K : Type*} [AddCommGroup K] [Fintype K] (FK : FiniteQuadForm K)
    (hcard : Fintype.card K = p) (x : K) (hx : addOrderOf x = p) (hb_ne : FK.b x x ≠ 1) :
    (∑ u : K, FK.q u) ^ 4 = (p : ℂ) ^ 2 := by
  let ζ : ℂ := FK.q x; have hxp : p • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
  have hζ2p : ζ ^ (2 * p) = 1 := by rw [pow_mul, FK.sq_q_eq_b, ← FK.b_nsmul_left, hxp, FK.b_zero_left]
  have hζp2 : ζ ^ (p * p) = 1 := by rw [← sq, ← FK.q_nsmul, hxp, FK.q_zero]
  have hζp : ζ ^ p = 1 := by
    have hp_odd : Nat.Coprime 2 p := (((Fact.out : Nat.Prime p).coprime_iff_not_dvd).mpr fun hd ↦
      hp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left (Fact.out : Nat.Prime p).ne_one)).symm
    have hg : (2 : ℤ) * Nat.gcdA 2 p + p * Nat.gcdB 2 p = 1 := by
      have h := Nat.gcd_eq_gcd_ab 2 p; rw [hp_odd] at h; exact h.symm
    have hp1 : (p : ℤ) = (2 * p : ℕ) * Nat.gcdA 2 p + (p * p : ℕ) * Nat.gcdB 2 p := by
      calc (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
        _ = (p : ℤ) * (2 * Nat.gcdA 2 p + p * Nat.gcdB 2 p) := by rw [hg]
        _ = _ := by push_cast; ring
    have h1 : ζ ^ ((2 * p : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hζ2p
    have h2 : ζ ^ ((p * p : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hζp2
    have hζ0 : ζ ≠ 0 := FK.q_ne_zero x
    have hpow : ζ ^ (p : ℤ) = 1 := by
      calc ζ ^ (p : ℤ) = ζ ^ (((2 * p : ℕ) : ℤ) * Nat.gcdA 2 p + ((p * p : ℕ) : ℤ) * Nat.gcdB 2 p) :=
            congrArg (ζ ^ ·) hp1
        _ = (ζ ^ ((2 * p : ℕ) : ℤ)) ^ Nat.gcdA 2 p * (ζ ^ ((p * p : ℕ) : ℤ)) ^ Nat.gcdB 2 p := by
            rw [zpow_add₀ hζ0, zpow_mul, zpow_mul]
        _ = 1 := by rw [h1, h2, one_zpow, one_zpow, mul_one]
    simpa [zpow_natCast] using hpow
  have hζ1 : ζ ≠ 1 := fun h1 ↦ hb_ne (by rw [← FK.sq_q_eq_b]; change ζ ^ 2 = 1; rw [h1, one_pow])
  have hζ_pow_mod (m : ℕ) : ζ ^ m = ζ ^ (m % p) := by
    conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hζp, one_pow, one_mul]
  have hζ_zmod (k : ZMod p) : FK.q (k.val • x) = ζ ^ (k ^ 2).val := by
    have hmod : (k ^ 2).val = k.val ^ 2 % p := by
      rw [← ZMod.val_natCast (n := p) (k.val ^ 2)]; simp
    rw [FK.q_nsmul, hζ_pow_mod (k.val ^ 2), hmod]
  let S : ℂ := ∑ u : K, FK.q u
  have hS_eq : S = ∑ k : ZMod p, ζ ^ (k ^ 2).val := by
    change ∑ u : K, FK.q u = _
    rw [← Equiv.sum_comp (zmodNsmulEquiv hcard x hx)]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [zmodNsmulEquiv]; exact hζ_zmod k
  have hS_norm : S * star S = p := by rw [← hcard]; exact FK.sum_mul_star_sum
  have hstar_S : star S = ∑ k : ZMod p, ζ ^ (-k ^ 2).val := by
    rw [hS_eq, star_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [unit_complex_star_eq_inv (by rw [← hζ_zmod]; exact FK.q_norm _)]
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    rw [← pow_add, hζ_pow_mod, ← ZMod.val_add (k ^ 2) (-k ^ 2), add_neg_cancel, ZMod.val_zero,
      pow_zero]
  by_cases hsq : ∃ c : ZMod p, c ^ 2 = -1
  · obtain ⟨c, hc⟩ := hsq
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have hS_self : star S = S := by
      rw [hstar_S, hS_eq]; refine Finset.sum_equiv (Equiv.mulLeft₀ c hc0) (fun _ ↦ by simp) fun k _ ↦ ?_
      change ζ ^ (-k ^ 2).val = ζ ^ ((c * k) ^ 2).val
      rw [show -k ^ 2 = (c * k) ^ 2 by rw [mul_pow, hc]; ring]
    have hS2 : S ^ 2 = (p : ℂ) := by rw [sq]; nth_rw 2 [← hS_self]; exact hS_norm
    rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, hS2]
  · have hp_ne0 : (2 : ZMod p) ≠ 0 := fun h2 ↦
      hp ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp
        (by simpa using h2)) |>.resolve_left (Fact.out : Nat.Prime p).ne_one)
    let sqSet : Finset (ZMod p)ˣ := Finset.univ.image fun c : (ZMod p)ˣ ↦ c ^ 2
    have hfib_card (v : (ZMod p)ˣ) (hv : v ∈ sqSet) :
        (Finset.univ.filter fun c : (ZMod p)ˣ ↦ c ^ 2 = v).card = 2 := by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
      have hne : c ≠ -c := fun h ↦ hp_ne0 ((mul_eq_zero.mp (by
        have hc := congrArg Units.val h; push_cast at hc; linear_combination hc)).resolve_right c.ne_zero)
      have hset : (Finset.univ.filter fun c' : (ZMod p)ˣ ↦ c' ^ 2 = c ^ 2) = {c, -c} := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_neg]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hset, Finset.card_pair hne]
    have hsq_card : 2 * sqSet.card = Fintype.card (ZMod p)ˣ := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun c : (ZMod p)ˣ ↦ c ^ 2)
        (s := Finset.univ) (t := sqSet) (fun c _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ c))
      rw [Finset.card_univ, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm] at hpart
      exact hpart.symm
    have hneg_disj : Disjoint sqSet (sqSet.image (-·)) := by
      rw [Finset.disjoint_left]; rintro v hv hneg
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u, hu, huc⟩ := Finset.mem_image.mp hneg
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hu
      apply hsq; refine ⟨(c₂ * c₁⁻¹).1, ?_⟩
      have heq : (c₂ * c₁⁻¹) ^ 2 = -1 := by
        have hc2 : c₂ ^ 2 = -c₁ ^ 2 := by rw [← huc, neg_neg]
        rw [mul_pow, inv_pow, hc2, neg_mul, mul_inv_cancel]
      exact congrArg Units.val heq
    have hmem_or_neg (u : (ZMod p)ˣ) : u ∈ sqSet ∨ -u ∈ sqSet := by
      have huniv : sqSet ∪ sqSet.image (-·) = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_union_of_disjoint hneg_disj,
          Finset.card_image_of_injective _ neg_injective, ← two_mul, hsq_card])
      have hu := huniv ▸ Finset.mem_univ u
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact Or.inl h1
      · obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp h2; exact Or.inr (by rw [← hvu, neg_neg]; exact hv)
    have hcount_sq (u : ZMod p) : (Finset.univ.filter fun k : ZMod p ↦ k ^ 2 = u).card +
        (Finset.univ.filter fun k : ZMod p ↦ -k ^ 2 = u).card = 2 := by
      rcases eq_or_ne u 0 with rfl | hu0
      · have h1 : (Finset.univ.filter fun k : ZMod p ↦ k ^ 2 = 0) = {0} := by ext k; simp
        have h2 : (Finset.univ.filter fun k : ZMod p ↦ -k ^ 2 = 0) = {0} := by ext k; simp
        rw [h1, h2, Finset.card_singleton]
      · let uu := Units.mk0 u hu0
        have h_card (v : (ZMod p)ˣ) : (Finset.univ.filter fun k : ZMod p ↦ k ^ 2 = v.1).card =
            if v ∈ sqSet then 2 else 0 := by
          split_ifs with hv
          · refine (Finset.card_bij (fun c hc ↦ c.1) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Units.ext h)
              fun k hk ↦ ?_).symm.trans (hfib_card v hv)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [← hc]; rfl
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk; exact v.ne_zero hk.symm
              exact ⟨Units.mk0 k hk0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ext hk⟩, rfl⟩
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _ hk; apply hv; exact Finset.mem_image.mpr
              ⟨Units.mk0 k (fun h0 ↦ by simp [h0] at hk; exact v.ne_zero hk.symm),
                Finset.mem_univ _, Units.ext hk⟩
        have hneg_eq : (Finset.univ.filter fun k : ZMod p ↦ -k ^ 2 = u) =
            Finset.univ.filter fun k : ZMod p ↦ k ^ 2 = (-uu).1 := by
          have hneg_val : (-uu).1 = -u := rfl
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hneg_val]
          exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
        rw [hneg_eq, show u = uu.1 from rfl, h_card uu, h_card (-uu)]
        rcases hmem_or_neg uu with h1 | h2
        · have h2 : (-uu) ∉ sqSet := fun h2 ↦ Finset.disjoint_left.mp hneg_disj h2
            (Finset.mem_image.mpr ⟨uu, h1, rfl⟩)
          simp [h1, h2]
        · have h1 : uu ∉ sqSet := fun h1 ↦ Finset.disjoint_left.mp hneg_disj h2
            (Finset.mem_image.mpr ⟨uu, h1, rfl⟩)
          simp [h1, h2]
    have hsum_add : S + star S = 0 := by
      rw [hstar_S, hS_eq,
        ← Finset.sum_fiberwise Finset.univ (fun k : ZMod p ↦ k ^ 2) (fun k ↦ ζ ^ (k ^ 2).val),
        ← Finset.sum_fiberwise Finset.univ (fun k : ZMod p ↦ -k ^ 2) (fun k ↦ ζ ^ (-k ^ 2).val),
        ← Finset.sum_add_distrib]
      have hterm (u : ZMod p) : (∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ^ 2 = u), ζ ^ (k ^ 2).val) +
          (∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ -k ^ 2 = u), ζ ^ (-k ^ 2).val) = 2 * ζ ^ u.val := by
        rw [Finset.sum_congr rfl fun _ hk ↦ congrArg (fun z : ZMod p ↦ ζ ^ z.val) (Finset.mem_filter.mp hk).2,
          Finset.sum_congr rfl fun _ hk ↦ congrArg (fun z : ZMod p ↦ ζ ^ z.val) (Finset.mem_filter.mp hk).2,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
        have hc := congrArg (Nat.cast (R := ℂ)) (hcount_sq u); push_cast at hc; rw [hc]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.mul_sum]
      have hgeom : (ζ - 1) * ∑ u : ZMod p, ζ ^ u.val = 0 := by
        rw [mul_comm, addChar_sum_eq (fun u : ZMod p ↦ ζ ^ u.val) (by simp)
          fun u₁ u₂ ↦ by
            rw [← pow_add]
            exact ((hζ_pow_mod (u₁.val + u₂.val)).trans (by rw [← ZMod.val_add u₁ u₂])).symm]
        split_ifs with ht
        · exfalso; exact hζ1 (by simpa [ZMod.val_one] using ht 1)
        · simp
      rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ1), mul_zero]
    have hS2 : S ^ 2 = -(p : ℂ) := by
      rw [sq, show S * S = -(S * star S) by rw [eq_neg_of_add_eq_zero_right hsum_add]; ring, hS_norm]
    rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, hS2, neg_sq]

end Lib.HilbertModularForms.Geometry.Engine
