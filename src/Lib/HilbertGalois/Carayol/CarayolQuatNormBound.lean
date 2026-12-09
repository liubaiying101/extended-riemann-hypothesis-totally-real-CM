module

public import Lib.HilbertGalois.Carayol.CarayolQuatLattice
import Lib.HilbertGalois.Carayol.CarayolProperCurve

/-!
# Anisotropy of the reduced norm on quaternion lattices of an indefinite Shimura-curve algebra

For `[F : ℚ] ≥ 2` and `D` split only at `τ₀` among the real places, the reduced norm has no
nonzero zero (`nrd_ne_zero_of_indefinite`). On a quaternion lattice `L` the values `nrd x` have
bounded denominators, so `∏_τ |τ (nrd x)| = |N_{F/ℚ}(nrd x)|` is bounded below by a positive
constant for `x ∈ L ∖ 0`.

* `exists_nrd_denom`: some positive integer `M` makes `M • nrd x` integral for all `x ∈ L`.
* `exists_prod_abs_nrd_ge`: `c ≤ ∏_τ |τ (nrd x)|` for `x ∈ L ∖ 0`, with `c > 0`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatNormBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem exists_pos_nat_mul_isIntegral (z : F) :
    ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : F) * z) := by
  obtain ⟨⟨m, hm⟩, hmz⟩ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) z).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors ℤ) z
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  change IsIntegral ℤ (m • z) at hmz
  rw [zsmul_eq_mul] at hmz
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm0, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast] at hmz
    exact hmz
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at hmz
    have hneg := hmz.neg
    rwa [neg_neg] at hneg

omit [NumberField.IsTotallyReal F] in
private theorem exists_pos_nat_mul_isIntegral_finset (S : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S, IsIntegral ℤ ((N : F) * z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨n₁, hn₁, ha⟩ := exists_pos_nat_mul_isIntegral a
    obtain ⟨n₂, hn₂, hS⟩ := ih
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · rw [Nat.cast_mul, mul_comm (n₁ : F) (n₂ : F), mul_assoc]
      exact (isIntegral_natCast n₂).mul ha
    · rw [Nat.cast_mul, mul_assoc]
      exact (isIntegral_natCast n₁).mul (hS z hzS)

/-- The reduced norm has bounded denominators on a finitely generated subgroup of `D`. -/
theorem exists_nrd_denom {D : QuatAlg F} {L : AddSubgroup D.Carrier} (hL : L.FG) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ L, IsIntegral ℤ ((M : F) * D.nrd x) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨s, hs⟩ := hL
  let S : Finset F :=
    {D.a, D.b} ∪ (s.image Subtype.val).biUnion fun g ↦ {g.re, g.imI, g.imJ, g.imK}
  obtain ⟨N, hN, hS⟩ := exists_pos_nat_mul_isIntegral_finset S
  have ha : IsIntegral ℤ ((N : F) * D.a) := hS D.a (by simp [S])
  have hb : IsIntegral ℤ ((N : F) * D.b) := hS D.b (by simp [S])
  have hL_coords : ∀ y : ↥L, IsIntegral ℤ ((N : F) * y.1.re) ∧ IsIntegral ℤ ((N : F) * y.1.imI) ∧
      IsIntegral ℤ ((N : F) * y.1.imJ) ∧ IsIntegral ℤ ((N : F) * y.1.imK) := by
    intro y
    have hy : y ∈ AddSubsemigroup.closure (s : Set ↥L) := by rw [hs]; trivial
    induction hy using AddSubsemigroup.closure_induction with
    | mem g hg =>
      refine ⟨hS g.1.re ?_, hS g.1.imI ?_, hS g.1.imJ ?_, hS g.1.imK ?_⟩ <;>
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g.1, Finset.mem_image_of_mem _ hg, by simp⟩)
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      change IsIntegral ℤ ((N : F) * (g₁.1.re + g₂.1.re)) ∧
        IsIntegral ℤ ((N : F) * (g₁.1.imI + g₂.1.imI)) ∧
        IsIntegral ℤ ((N : F) * (g₁.1.imJ + g₂.1.imJ)) ∧
        IsIntegral ℤ ((N : F) * (g₁.1.imK + g₂.1.imK))
      simp only [mul_add]
      exact ⟨ih₁.1.add ih₂.1, ih₁.2.1.add ih₂.2.1, ih₁.2.2.1.add ih₂.2.2.1, ih₁.2.2.2.add ih₂.2.2.2⟩
  refine ⟨N ^ 4, pow_pos hN 4, fun x hxL ↦ ?_⟩
  obtain ⟨hre, himI, himJ, himK⟩ := hL_coords ⟨x, hxL⟩
  have hN_int : IsIntegral ℤ (N : F) := isIntegral_natCast N
  have h_eq : ((N ^ 4 : ℕ) : F) * D.nrd x =
      (N : F) ^ 2 * ((N : F) * x.re) ^ 2 -
      (N : F) * ((N : F) * D.a) * ((N : F) * x.imI) ^ 2 -
      (N : F) * ((N : F) * D.b) * ((N : F) * x.imJ) ^ 2 +
      ((N : F) * D.a) * ((N : F) * D.b) * ((N : F) * x.imK) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]
    ring
  rw [h_eq]
  exact (((((hN_int.pow 2).mul (hre.pow 2)).sub ((hN_int.mul ha).mul (himI.pow 2))).sub
    ((hN_int.mul hb).mul (himJ.pow 2))).add ((ha.mul hb).mul (himK.pow 2)))

/-- The absolute norm of a nonzero algebraic integer of `F` is at least `1`. -/
theorem one_le_prod_abs_realEmb_of_isIntegral {z : F} (hz : IsIntegral ℤ z) (hz0 : z ≠ 0) :
    1 ≤ ∏ τ : InfinitePlace F, |realEmb τ z| := by
  have h_prod : ∏ τ : InfinitePlace F, |realEmb τ z| = |(Algebra.norm ℚ z : ℝ)| := by
    have hτ (τ : InfinitePlace F) :
        |realEmb τ z| = τ z ^ InfinitePlace.mult τ := by
      rw [NumberField.IsTotallyReal.mult_eq, pow_one, ← Real.norm_eq_abs]
      exact InfinitePlace.norm_embedding_of_isReal (NumberField.IsTotallyReal.isReal τ) z
    simp_rw [hτ]
    rw [InfinitePlace.prod_eq_abs_norm z, Rat.cast_abs]
  rw [h_prod]
  let a : 𝓞 F := ⟨z, hz⟩
  have ha : a ≠ 0 := mt (congrArg Subtype.val) hz0
  have h_int : (Algebra.norm ℤ a : ℚ) = Algebra.norm ℚ z := Algebra.coe_norm_int a
  rw [← h_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

/-- **Anisotropy on lattices.** For an indefinite Shimura-curve quaternion algebra with
`[F : ℚ] ≥ 2`, the product over the real places of `|τ (nrd x)|` is bounded below by a positive
constant on the nonzero elements of a quaternion lattice. -/
theorem exists_prod_abs_nrd_ge {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ L, x ≠ 0 → c ≤ ∏ τ : InfinitePlace F, |realEmb τ (D.nrd x)| := by
  obtain ⟨M, hM, h_int⟩ := exists_nrd_denom hL.1
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ Fintype.card (InfinitePlace F) :=
    pow_pos (Nat.cast_pos.mpr hM) _
  refine ⟨((M : ℝ) ^ Fintype.card (InfinitePlace F))⁻¹, inv_pos.mpr hM_pos, fun x hxL hx0 ↦ ?_⟩
  have hnrd : D.nrd x ≠ 0 := nrd_ne_zero_of_indefinite hF hindef hx0
  have hM_F : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h1 := one_le_prod_abs_realEmb_of_isIntegral (h_int x hxL) (mul_ne_zero hM_F hnrd)
  have h_eq : ∏ τ : InfinitePlace F, |realEmb τ ((M : F) * D.nrd x)| =
      (M : ℝ) ^ Fintype.card (InfinitePlace F) *
        ∏ τ : InfinitePlace F, |realEmb τ (D.nrd x)| := by
    have hτ (τ : InfinitePlace F) :
        |realEmb τ ((M : F) * D.nrd x)| = (M : ℝ) * |realEmb τ (D.nrd x)| := by
      rw [map_mul, map_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    simp_rw [hτ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [h_eq] at h1
  simpa using (inv_mul_le_iff₀ hM_pos).mpr h1

end QuatNormBound

end Lib.HilbertGalois.Carayol
