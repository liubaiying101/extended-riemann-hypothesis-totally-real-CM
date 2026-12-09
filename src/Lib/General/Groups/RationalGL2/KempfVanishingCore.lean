module

public import Lib.General.Groups.RationalGL2.BigCellTrivExplicit
public import Lib.General.Groups.RationalGL2.CharCechModel
public import Lib.General.Groups.RationalGL2.InductionCofree
import Lib.General.Groups.RationalGL2.BigCellCech
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Vanishing of `∇(a, b)` for `b < a` and Kempf vanishing for `GL₂`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

lemma isZero_of_equiv_subsingleton {V : GL2Mod R} {K : Type*}
    (e : (V : Type u) ≃ K) [Subsingleton K] : Limits.IsZero V := by
  let _ : Subsingleton V := e.subsingleton
  exact (Limits.IsZero.iff_id_eq_zero V).2 (by ext x; exact Subsingleton.elim _ _)

lemma aeval_T_one (p : Polynomial R) :
    Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) p =
      Polynomial.toLaurent p :=
  AlgHom.congr_fun (Polynomial.algHom_ext
    (f := Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R))
    (g := Polynomial.toLaurentAlg (R := R)) (by simp)) p

lemma aeval_T_neg_one (q : Polynomial R) :
    Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) q =
      LaurentPolynomial.invert (Polynomial.toLaurent q) :=
  AlgHom.congr_fun (Polynomial.algHom_ext
    (f := Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R))
    (g := LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := R)))
    (by simp)) q

lemma charCechModel_apply (a b : ℤ) (p q : Polynomial R) :
    charCechModel R a b (p, q) =
      Polynomial.toLaurent p -
        (((-1 : R) ^ a.natAbs) • LaurentPolynomial.T (b - a)) *
          LaurentPolynomial.invert (Polynomial.toLaurent q) := by
  change Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) p -
      (((-1 : R) ^ a.natAbs) • LaurentPolynomial.T (b - a)) *
        Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) q = _
  rw [aeval_T_one, aeval_T_neg_one]

private lemma trunc_T_mul_invert {c : R} {m : ℤ} (hm : m < 0) (q : Polynomial R) :
    LaurentPolynomial.trunc ((c • LaurentPolynomial.T m) *
      LaurentPolynomial.invert (Polynomial.toLaurent q)) = 0 := by
  refine Polynomial.induction_on' q (fun p q hp hq ↦ ?_) (fun n r ↦ ?_)
  · rw [map_add, map_add LaurentPolynomial.invert, mul_add, map_add, hp, hq, add_zero]
  · rw [Polynomial.toLaurent_C_mul_T, map_mul LaurentPolynomial.invert, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, LaurentPolynomial.smul_eq_C_mul, mul_assoc,
      LaurentPolynomial.T_mul, ← mul_assoc, ← mul_assoc, ← map_mul,
      mul_assoc _ (LaurentPolynomial.T (-↑n)), ← LaurentPolynomial.T_add,
      LaurentPolynomial.trunc_C_mul_T]
    simp only [ite_eq_right_iff]
    intro h; omega

lemma charCechModel_ker_eq_bot {a b : ℤ} (h : b < a) :
    LinearMap.ker (charCechModel R a b) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨p, q⟩ hpq
  rw [LinearMap.mem_ker, charCechModel_apply, sub_eq_zero] at hpq
  have hp0 : p = 0 := by
    have ht := congrArg LaurentPolynomial.trunc hpq
    rw [Polynomial.trunc_toLaurent, trunc_T_mul_invert R (by omega : b - a < 0)] at ht
    exact ht
  rw [hp0, map_zero] at hpq
  let c : R := (-1 : R) ^ a.natAbs
  have hc2 : c * c = 1 := by simp [c, ← mul_pow]
  have hinv : LaurentPolynomial.invert (Polynomial.toLaurent q) = 0 := by
    have hm := congrArg ((c • LaurentPolynomial.T (a - b)) * ·) hpq.symm
    rw [mul_zero, ← mul_assoc, smul_mul_smul_comm, hc2, one_smul, ← LaurentPolynomial.T_add,
      show a - b + (b - a) = 0 by omega, LaurentPolynomial.T_zero, one_mul] at hm
    exact hm
  have hq0 : q = 0 := by
    have htl := congrArg LaurentPolynomial.invert.symm hinv
    rw [AlgEquiv.symm_apply_apply, map_zero, Polynomial.toLaurent_eq_zero] at htl
    exact htl
  ext <;> simp [hp0, hq0]

lemma charCechModel_range_eq_top {a b : ℤ} (h : a - 1 ≤ b) :
    LinearMap.range (charCechModel R a b) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f ↦ ?_
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | C_mul_T n r =>
    by_cases hn : 0 ≤ n
    · refine ⟨(Polynomial.C r * Polynomial.X ^ n.toNat, 0), ?_⟩
      rw [charCechModel_apply, map_zero, map_zero, mul_zero, sub_zero,
        Polynomial.toLaurent_C_mul_X_pow, Int.toNat_of_nonneg hn]
    · let c : R := (-1 : R) ^ a.natAbs
      have hc2 : c * c = 1 := by simp [c, ← mul_pow]
      let k : ℕ := (b - a - n).toNat
      have hk : (k : ℤ) = b - a - n := Int.toNat_of_nonneg (by omega)
      refine ⟨(0, -(Polynomial.C (c * r) * Polynomial.X ^ k)), ?_⟩
      rw [charCechModel_apply, map_zero, zero_sub, map_neg, map_neg, mul_neg, neg_neg,
        Polynomial.toLaurent_C_mul_X_pow, map_mul LaurentPolynomial.invert, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, LaurentPolynomial.smul_eq_C_mul, mul_assoc,
        LaurentPolynomial.T_mul, ← mul_assoc, ← mul_assoc, ← map_mul,
        show c * (c * r) = r by rw [← mul_assoc, hc2, one_mul],
        mul_assoc, ← LaurentPolynomial.T_add, show -(k : ℤ) + (b - a) = n by omega]

/-- For `b < a`, the costandard module `∇(a, b)` vanishes. -/
theorem nablaWeight_isZero_of_gt {a b : ℤ} (h : b < a) :
    Limits.IsZero (nablaWeight R a b) := by
  obtain ⟨e⟩ := indBToGL2_equiv_cechKer R (charModule R a b)
  obtain ⟨e₀, e₁, he⟩ := cechDiff_char_equiv_model R a b
  let _ : Subsingleton (LinearMap.ker (cechDiff R (charModule R a b))) := ⟨by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    suffices h0 : ∀ z ∈ LinearMap.ker (cechDiff R (charModule R a b)), z = 0 from
      Subtype.ext (show x = y by rw [h0 x hx, h0 y hy])
    intro z hz
    have hcomp := LinearMap.congr_fun he z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomp
    have hker : e₀ z ∈ LinearMap.ker (charCechModel R a b) := by
      rw [LinearMap.mem_ker, ← hcomp, LinearMap.mem_ker.1 hz, map_zero]
    rw [charCechModel_ker_eq_bot R h, Submodule.mem_bot] at hker
    exact e₀.injective (hker.trans (map_zero e₀).symm)⟩
  exact isZero_of_equiv_subsingleton R e.toEquiv


lemma rightDerivedInd_one_char_isZero {a b : ℤ} (h : a - 1 ≤ b) :
    Limits.IsZero ((rightDerivedInd R 1).obj (charModule R a b)) := by
  obtain ⟨e⟩ := rightDerivedInd_one_equiv_cechCoker R (charModule R a b)
  obtain ⟨e₀, e₁, he⟩ := cechDiff_char_equiv_model R a b
  have hrange : LinearMap.range (cechDiff R (charModule R a b)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y ↦ ?_
    have hy : e₁ y ∈ LinearMap.range (charCechModel R a b) := by
      rw [charCechModel_range_eq_top R h]; trivial
    rcases hy with ⟨z, hz⟩
    have hcomp := LinearMap.congr_fun he (e₀.symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₀.apply_symm_apply] at hcomp
    exact ⟨e₀.symm z, e₁.injective (hcomp.trans hz)⟩
  let _ : Subsingleton (cech01 R (charModule R a b) ⧸
      LinearMap.range (cechDiff R (charModule R a b))) :=
    Submodule.Quotient.subsingleton_iff.2 hrange
  exact isZero_of_equiv_subsingleton R e.toEquiv

/-- **Kempf vanishing for `GL₂`** over any commutative ring `R`:
`Rⁱ Ind_B^{GL₂}(χ(a, b)) = 0` for all `i > 0` and dominant weights `a ≤ b`. -/
theorem kempf_vanishing_weight {a b : ℤ} (h : a ≤ b) {i : ℕ} (hi : 0 < i) :
    Limits.IsZero ((rightDerivedInd R i).obj (charModule R a b)) := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hgt
  · exact rightDerivedInd_one_char_isZero R (by omega)
  · exact rightDerivedInd_isZero_of_gt_one R (charModule R a b) hgt

/-- Kempf vanishing for `∇(n)`: `Rⁱ Ind_B^{GL₂}(χ(0, n)) = 0` for `i > 0`. -/
theorem kempf_vanishing_nabla (n : ℕ) {i : ℕ} (hi : 0 < i) :
    Limits.IsZero ((rightDerivedInd R i).obj (charModule R 0 (n : ℤ))) :=
  kempf_vanishing_weight R (Int.natCast_nonneg n) hi

/-- Boundary vanishing on `ℙ¹`: `R¹ Ind_B^{GL₂}(χ(b + 1, b)) = 0` (i.e. `H¹(ℙ¹, O(-1)) = 0`). -/
theorem rightDerivedInd_char_pred_isZero (b : ℤ) :
    Limits.IsZero ((rightDerivedInd R 1).obj (charModule R (b + 1) b)) :=
  rightDerivedInd_one_char_isZero R (by omega)


end RationalGL2
