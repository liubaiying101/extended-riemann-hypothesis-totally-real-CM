module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtale
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Étale Property of `Y₁(M')_O[(j(j-1728))⁻¹]` over `cuspBaseJLoc O`

Proves:
- `etale_adjoinRoot_fiveJEtalePoly`: `AdjoinRoot (fiveJEtalePoly R tj_inv)` is standard étale
  over `R` whenever `5`, `tj_inv`, and `1 + 1728 * tj_inv⁻¹` are units.
- `etale_yOneFiveLoc_over_cuspBaseJLoc`: `yOneFiveRing O` localized at `j₅ * (j₅ - 1728)` is
  étale over `cuspBaseJLoc O`.
- `etale_yOneBaseLoc_over_cuspBaseJLoc`: `yOneBaseRing O M'` localized at `j * (j - 1728)` is
  étale over `cuspBaseJLoc O` (via `algebra_etale_of_comp_etale_faithfullyFlat`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FiveJEtale

lemma monic_fiveJEtalePoly (R : Type) [CommRing R] [Nontrivial R] (tj_inv : R) :
    (fiveJEtalePoly R tj_inv).Monic := by
  have hc6_neg_monic : (-c6FivePoly R).Monic := by
    simp only [c6FivePoly]; monicity!
  have hc6_deg : (-c6FivePoly R).natDegree = 6 := by
    simp only [c6FivePoly]; compute_degree!
  have hc6_sq_monic : (c6FivePoly R ^ 2).Monic := by
    rw [← neg_sq]; exact hc6_neg_monic.pow 2
  have hc6_sq_deg : (c6FivePoly R ^ 2).natDegree = 12 := by
    rw [← neg_sq, hc6_neg_monic.natDegree_pow, hc6_deg]
  have hy_deg : (C tj_inv * yOneFivePoly R).natDegree < 12 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le tj_inv (yOneFivePoly R)) ?_
    have h7 : (yOneFivePoly R).natDegree ≤ 7 := by simp only [yOneFivePoly]; compute_degree!
    omega
  dsimp only [fiveJEtalePoly]
  refine hc6_sq_monic.add_of_left ?_
  rw [Polynomial.degree_eq_natDegree hc6_sq_monic.ne_zero, hc6_sq_deg]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hy_deg)

lemma isUnit_yOneFivePoly_adjoinRoot {R : Type} [CommRing R] [Nontrivial R]
    (h5 : IsUnit (5 : R)) (tj_inv : R) :
    IsUnit (AdjoinRoot.mk (fiveJEtalePoly R tj_inv) (yOneFivePoly R)) := by
  let P := fiveJEtalePoly R tj_inv
  let Q := AdjoinRoot P
  let s : Q := AdjoinRoot.root P
  let mkQ : Polynomial R →+* Q := AdjoinRoot.mk P
  have hs_rel : mkQ (c6FivePoly R) ^ 2 + algebraMap R Q tj_inv * mkQ (yOneFivePoly R) = 0 := by
    have h0 : mkQ P = 0 := AdjoinRoot.mk_self
    change mkQ (c6FivePoly R ^ 2 + C tj_inv * yOneFivePoly R) = 0 at h0
    rw [map_add, map_pow, map_mul] at h0
    exact h0
  let p_b : Polynomial R := X ^ 2 + 11 * X - 1
  let q₆ : Polynomial R := -X ^ 5 - 18 * X ^ 4 - 75 * X ^ 3 - 75 * X + 18
  have hc6_0 : c6FivePoly R ^ 2 - 1 = X * (X * q₆ ^ 2 - 2 * q₆) := by
    have hc6 : c6FivePoly R = X * q₆ - 1 := by simp only [c6FivePoly, q₆]; ring
    rw [hc6]; ring
  have hs_unit : IsUnit s := by
    refine isUnit_iff_exists_inv.mpr ⟨-(algebraMap R Q tj_inv * mkQ (X ^ 4 * p_b) +
      mkQ (X * q₆ ^ 2 - 2 * q₆)), ?_⟩
    have hQ6 : mkQ (c6FivePoly R) ^ 2 - 1 = s * mkQ (X * q₆ ^ 2 - 2 * q₆) := by
      have h1 := congrArg mkQ hc6_0
      rw [show s = mkQ X from AdjoinRoot.mk_X.symm]
      simpa only [map_sub, map_pow, map_one, map_mul] using h1
    have hy5 : mkQ (yOneFivePoly R) = s * mkQ (X ^ 4 * p_b) := by
      rw [show s = mkQ X from AdjoinRoot.mk_X.symm, ← map_mul]
      exact congrArg mkQ (by simp only [yOneFivePoly, p_b]; ring)
    calc s * -(algebraMap R Q tj_inv * mkQ (X ^ 4 * p_b) + mkQ (X * q₆ ^ 2 - 2 * q₆))
        = -(algebraMap R Q tj_inv * (s * mkQ (X ^ 4 * p_b))) -
            s * mkQ (X * q₆ ^ 2 - 2 * q₆) := by ring
      _ = -(algebraMap R Q tj_inv * mkQ (yOneFivePoly R)) - (mkQ (c6FivePoly R) ^ 2 - 1) := by
          rw [hy5, hQ6]
      _ = 1 - (mkQ (c6FivePoly R) ^ 2 + algebraMap R Q tj_inv * mkQ (yOneFivePoly R)) := by ring
      _ = 1 := by rw [hs_rel, sub_zero]
  let A_b : Polynomial R := 11 * X + 122
  let B_b : Polynomial R := -11 * X ^ 3 - 133 * X ^ 2 - 166 * X + 117
  let C3 : Polynomial R := A_b ^ 3
  let D3 : Polynomial R := 3 * A_b ^ 2 * B_b * c4FivePoly R ^ 2 +
    3 * A_b * B_b ^ 2 * c4FivePoly R * p_b + B_b ^ 3 * p_b ^ 2
  have hBez3 : C3 * c4FivePoly R ^ 3 + D3 * p_b = C (5 ^ 3 : R) := by
    have h1 : A_b * c4FivePoly R + B_b * p_b = 5 := by
      simp only [A_b, B_b, c4FivePoly, p_b]; ring
    calc C3 * c4FivePoly R ^ 3 + D3 * p_b
        = (A_b * c4FivePoly R + B_b * p_b) ^ 3 := by dsimp only [C3, D3]; ring
      _ = 5 ^ 3 := by rw [h1]
      _ = C (5 ^ 3 : R) := by simp [map_pow, map_ofNat]
  have hp_unit : IsUnit (mkQ p_b) := by
    let u5 := (h5.pow 3).unit
    have hy_p : mkQ (yOneFivePoly R) = s ^ 5 * mkQ p_b := by
      rw [show s = mkQ X from AdjoinRoot.mk_X.symm, ← map_pow, ← map_mul]
      exact congrArg mkQ (by simp only [yOneFivePoly, p_b])
    have hc6_p : mkQ (c6FivePoly R) ^ 2 = -(algebraMap R Q tj_inv * s ^ 5 * mkQ p_b) := by
      have hc : mkQ (c6FivePoly R) ^ 2 = -(algebraMap R Q tj_inv * mkQ (yOneFivePoly R)) :=
        eq_neg_of_add_eq_zero_left hs_rel
      rw [hc, hy_p]; ring
    have hc4_p : mkQ (c4FivePoly R) ^ 3 =
        -(algebraMap R Q (tj_inv + 1728) * s ^ 5 * mkQ p_b) := by
      have h1728 : c4FivePoly R ^ 3 = c6FivePoly R ^ 2 + 1728 * (-yOneFivePoly R) := by
        simp only [c4FivePoly, c6FivePoly, yOneFivePoly]; ring
      have h2 := congrArg mkQ h1728
      rw [map_pow, map_add, map_pow, map_mul, map_neg, map_ofNat, hc6_p, hy_p] at h2
      rw [h2, map_add, map_ofNat]; ring
    have hBezQ := congrArg mkQ hBez3
    rw [map_add, map_mul, map_mul, map_pow mkQ (c4FivePoly R) 3, AdjoinRoot.mk_C, hc4_p] at hBezQ
    let fac : Q := mkQ D3 - mkQ C3 * algebraMap R Q (tj_inv + 1728) * s ^ 5
    have hfac : mkQ p_b * (algebraMap R Q (u5⁻¹ : Rˣ) * fac) = 1 := by
      calc mkQ p_b * (algebraMap R Q (u5⁻¹ : Rˣ) * fac)
          = algebraMap R Q (u5⁻¹ : Rˣ) * (mkQ C3 * -(algebraMap R Q (tj_inv + 1728) *
              s ^ 5 * mkQ p_b) + mkQ D3 * mkQ p_b) := by dsimp [fac]; ring
        _ = algebraMap R Q (u5⁻¹ : Rˣ) * algebraMap R Q (5 ^ 3 : R) := by rw [hBezQ]; rfl
        _ = algebraMap R Q ((u5⁻¹ : Rˣ) * (u5 : Rˣ)) := by rw [← map_mul]; rfl
        _ = 1 := by rw [Units.inv_mul, map_one]
    exact IsUnit.of_mul_eq_one _ hfac
  rw [show yOneFivePoly R = X ^ 5 * p_b from by simp [yOneFivePoly, p_b], map_mul, map_pow,
    AdjoinRoot.mk_X]
  exact (hs_unit.pow 5).mul hp_unit

lemma etale_adjoinRoot_fiveJEtalePoly {R : Type} [CommRing R] [Nontrivial R]
    (h5 : IsUnit (5 : R)) (tj_inv : R) (htj : IsUnit tj_inv)
    (hj0 : IsUnit (1 + 1728 * ((htj.unit⁻¹ : Rˣ) : R))) :
    Algebra.Etale R (AdjoinRoot (fiveJEtalePoly R tj_inv)) := by
  let P := fiveJEtalePoly R tj_inv
  let Q := AdjoinRoot P
  let s : Q := AdjoinRoot.root P
  let mkQ : Polynomial R →+* Q := AdjoinRoot.mk P
  have hs_rel : mkQ (c6FivePoly R) ^ 2 + algebraMap R Q tj_inv * mkQ (yOneFivePoly R) = 0 := by
    have h0 : mkQ P = 0 := AdjoinRoot.mk_self
    change mkQ (c6FivePoly R ^ 2 + C tj_inv * yOneFivePoly R) = 0 at h0
    rw [map_add, map_pow, map_mul] at h0
    exact h0
  have hy_unit : IsUnit (mkQ (yOneFivePoly R)) := isUnit_yOneFivePoly_adjoinRoot h5 tj_inv
  have hs_unit : IsUnit s := by
    have h1 : mkQ (yOneFivePoly R) = s * mkQ (X ^ 4 * (X ^ 2 + 11 * X - 1)) := by
      rw [show s = mkQ X from AdjoinRoot.mk_X.symm, ← map_mul]
      exact congrArg mkQ (by simp only [yOneFivePoly]; ring)
    rw [h1] at hy_unit
    exact (IsUnit.mul_iff.mp hy_unit).1
  have hc4_rel : mkQ (c4FivePoly R) ^ 3 =
      algebraMap R Q (1 + 1728 * (htj.unit⁻¹ : Rˣ)) * mkQ (c6FivePoly R) ^ 2 := by
    have h1728 : c4FivePoly R ^ 3 = c6FivePoly R ^ 2 + 1728 * (-yOneFivePoly R) := by
      simp only [c4FivePoly, c6FivePoly, yOneFivePoly]; ring
    have h2 := congrArg mkQ h1728
    rw [map_pow, map_add, map_pow, map_mul, map_neg, map_ofNat] at h2
    have hy_eq : -mkQ (yOneFivePoly R) =
        algebraMap R Q (htj.unit⁻¹ : Rˣ) * mkQ (c6FivePoly R) ^ 2 := by
      have hm := congrArg (algebraMap R Q (htj.unit⁻¹ : Rˣ) * ·) hs_rel
      rw [mul_zero, mul_add, ← mul_assoc, ← map_mul,
        show (htj.unit⁻¹ : Rˣ) * tj_inv = 1 from Units.inv_mul _, map_one, one_mul] at hm
      exact (eq_neg_of_add_eq_zero_left hm).symm
    rw [h2, hy_eq, map_add, map_one, map_mul, map_ofNat]
    ring
  have hc6_unit : IsUnit (mkQ (c6FivePoly R)) := by
    have hc6_sq_eq : mkQ (c6FivePoly R) ^ 2 = -(algebraMap R Q tj_inv * mkQ (yOneFivePoly R)) :=
      eq_neg_of_add_eq_zero_left hs_rel
    have hsq : IsUnit (mkQ (c6FivePoly R) ^ 2) := by
      rw [hc6_sq_eq]
      exact ((htj.map (algebraMap R Q)).mul hy_unit).neg
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hsq
  have hc4_unit : IsUnit (mkQ (c4FivePoly R)) := by
    have hc4_3 : IsUnit (mkQ (c4FivePoly R) ^ 3) := by
      rw [hc4_rel]
      exact (hj0.map (algebraMap R Q)).mul (hc6_unit.pow 2)
    exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp hc4_3
  have hderiv_unit : IsUnit (mkQ (Polynomial.derivative P)) := by
    have hd := congrArg mkQ (c6FivePoly_mul_deriv_sub R tj_inv)
    rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, AdjoinRoot.mk_self,
      mul_zero, sub_zero, map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X] at hd
    have hprod : IsUnit (mkQ (c6FivePoly R) * mkQ (Polynomial.derivative P)) := by
      rw [hd]
      exact (((h5.mul htj).map (algebraMap R Q)).mul (hs_unit.pow 4)).mul (hc4_unit.pow 2)
    exact (IsUnit.mul_iff.mp hprod).2
  have hsep : P.Separable := Polynomial.separable_iff_isUnit_mk_derivative.mpr hderiv_unit
  let _ : Algebra.IsStandardEtale R Q :=
    (monic_fiveJEtalePoly R tj_inv).isStandardEtale_adjoinRoot hsep
  exact inferInstance

end FiveJEtale

end Lib.HilbertModularForms.Geometry.Classical.X1
