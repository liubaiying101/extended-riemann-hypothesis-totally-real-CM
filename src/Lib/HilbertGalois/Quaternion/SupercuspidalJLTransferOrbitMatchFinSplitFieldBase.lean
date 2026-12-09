module

public import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Valuation and quadratic-adjoin helpers for `FinSplitField`

Provides `locInt_maxIdeal_mem_iff`, `withZero_pow_inj`, `valued_add_eq_left_of_lt`,
`ideal_pow_le_prime_of_pos`, and `quad_monic_deg_decom`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain NumberField Polynomial
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

lemma locInt_maxIdeal_mem_iff (v₀ : New.FinPlace F) (z : New.LocInt v₀) :
    z ∈ IsLocalRing.maximalIdeal (New.LocInt v₀) ↔ Valued.v (z : New.LocField v₀) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    refine lt_of_le_of_ne (New.mem_LocInt.mp z.2) fun hv ↦ hnu ?_
    have hz0 : (z : New.LocField v₀) ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
    have hzinv : (z : New.LocField v₀)⁻¹ ∈ New.LocInt v₀ := by
      rw [New.mem_LocInt, map_inv₀, hv, inv_one]
    exact ⟨⟨z, ⟨_, hzinv⟩, Subtype.ext (mul_inv_cancel₀ hz0), Subtype.ext (inv_mul_cancel₀ hz0)⟩, rfl⟩
  · rintro hlt ⟨u, hu⟩
    have h1 : Valued.v ((u : New.LocInt v₀) : New.LocField v₀) *
        Valued.v (((u⁻¹ : (New.LocInt v₀)ˣ) : New.LocInt v₀) : New.LocField v₀) = 1 := by
      rw [← map_mul, ← Subring.coe_mul]; simp
    have hle : Valued.v (((u⁻¹ : (New.LocInt v₀)ˣ) : New.LocInt v₀) : New.LocField v₀) ≤ 1 :=
      New.mem_LocInt.mp u⁻¹.1.2
    have hu1 : ((u : New.LocInt v₀) : New.LocField v₀) = (z : New.LocField v₀) :=
      congrArg Subtype.val hu
    rw [hu1] at h1
    exact ((mul_le_of_le_one_right zero_le hle).trans_lt hlt).ne h1

lemma withZero_pow_inj {n : ℕ} {a b : WithZero (Multiplicative ℤ)}
    (hn : 0 < n) (hab : a ^ n = b ^ n) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_pow hn.ne'] at hab
    rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exact absurd hab.symm (pow_ne_zero n hb)
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_pow hn.ne'] at hab
    exact absurd hab (pow_ne_zero n ha)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul] at hab
  have hl := WithZero.exp_injective hab
  simp only [nsmul_eq_mul] at hl
  have hl' : WithZero.log a = WithZero.log b :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') hl
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb, hl']

lemma valued_add_eq_left_of_lt (v₀ : New.FinPlace F) {a b : New.LocField v₀}
    (hlt : Valued.v b < Valued.v a) : Valued.v (a + b) = Valued.v a := by
  refine le_antisymm ((Valuation.map_add_le_max' _ _ _).trans (max_le le_rfl hlt.le)) ?_
  have htri : Valued.v a ≤ max (Valued.v (a + b)) (Valued.v (-b)) := by
    have h := Valuation.map_add_le_max' Valued.v (a + b) (-b)
    rwa [add_neg_cancel_right] at h
  have hneg : Valued.v (-b) = Valued.v b := Valuation.map_neg Valued.v b
  rw [hneg] at htri
  exact (le_max_iff.mp htri).resolve_right (not_le_of_gt hlt)

lemma ideal_pow_le_prime_of_pos {R : Type*} [CommRing R] {P J : Ideal R}
    (hJ : J.IsPrime) : ∀ {n : ℕ}, 0 < n → P ^ n ≤ J → P ≤ J
  | 0, hn, _ => absurd hn (lt_irrefl 0)
  | 1, _, hle => by simpa using hle
  | n + 2, _, hle => by
    rw [pow_succ] at hle
    rcases hJ.mul_le.mp hle with h1 | h2
    · exact ideal_pow_le_prime_of_pos hJ (Nat.succ_pos n) h1
    · exact h2

omit [NumberField F] in
lemma quad_monic_deg (t n : F) :
    (X ^ 2 - C t * X + C n : F[X]).Monic ∧ (X ^ 2 - C t * X + C n : F[X]).natDegree = 2 := by
  have hdeg : (C t * X - C n : F[X]).natDegree < (X ^ 2 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_sub_le _ _).trans_lt (max_lt
      (Nat.lt_of_le_of_lt (natDegree_C_mul_le t X) (by simp)) (by simp))
  have hdeg' : (C t * X - C n : F[X]).degree < (X ^ 2 : F[X]).degree :=
    Polynomial.degree_lt_degree hdeg
  have hrew : (X ^ 2 - C t * X + C n : F[X]) = X ^ 2 - (C t * X - C n) := by ring
  rw [hrew]
  exact ⟨(monic_X_pow 2).sub_of_left hdeg',
    (natDegree_sub_eq_left_of_natDegree_lt hdeg).trans (natDegree_X_pow 2)⟩

omit [NumberField F] in
lemma quad_adjoin_decom {t n : F} (y : AdjoinRoot (X ^ 2 - C t * X + C n : F[X])) :
    ∃ c d : F, y = algebraMap F _ c + algebraMap F _ d * AdjoinRoot.root _ := by
  obtain ⟨hp_monic, hp_deg⟩ := quad_monic_deg t n
  let p := (X ^ 2 - C t * X + C n : F[X])
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  have hmod : AdjoinRoot.mk p f = AdjoinRoot.mk p (f %ₘ p) := by
    have hd := Polynomial.modByMonic_add_div f p
    conv_lhs => rw [← hd]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [hmod]
  have hp_ne1 : p ≠ 1 := fun h1 ↦ by
    have := congrArg Polynomial.natDegree h1; simp [p, hp_deg] at this
  have hdeg_mod : (f %ₘ p).natDegree < 2 := by
    rw [← hp_deg]; exact Polynomial.natDegree_modByMonic_lt f hp_monic hp_ne1
  let c₀ := (f %ₘ p).coeff 0
  let c₁ := (f %ₘ p).coeff 1
  refine ⟨c₀, c₁, ?_⟩
  have hpoly : f %ₘ p = C c₀ + C c₁ * X := by
    ext k; rcases k with _ | _ | k
    · simp [c₀]
    · simp [c₁]
    · simp only [coeff_add, coeff_C_succ, coeff_C_mul_X, zero_add]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hpoly, map_add, map_mul]; rfl

end Lib.HilbertGalois.SJL
