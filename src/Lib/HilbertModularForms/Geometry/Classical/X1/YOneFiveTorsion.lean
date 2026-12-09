module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.TateNormalForm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Five-Torsion Equation on the Tate Normal Form

Proves the discriminant identity `Δ(1 + b, b) = -b⁵(b² + 11b - 1)` and the `5`-torsion
criterion for `(0, 0)` on `tateNormalForm a b`: `a = 1 + b` implies `5 • (0, 0) = 0` over any
commutative ring, and is equivalent to it over any field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory WeierstrassCurve TauCeti
  TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj Polynomial

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Defining polynomial `t⁵(t² + 11t - 1)` inverted in the coordinate ring of `Y₁(5)`. -/
def yOneFivePoly (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ 5 * (Polynomial.X ^ 2 + 11 * Polynomial.X - 1)

/-- Coordinate ring `R[t, (t⁵(t² + 11t - 1))⁻¹]` of `Y₁(5)_R`. -/
abbrev yOneFiveRing (R : Type*) [CommRing R] : Type _ :=
  Localization.Away (yOneFivePoly R)

/-- The parameter `t` in `yOneFiveRing R`. -/
def yOneFiveParam (R : Type*) [CommRing R] : yOneFiveRing R :=
  algebraMap R[X] (yOneFiveRing R) Polynomial.X

lemma yOneFiveDelta_eq {R : Type*} [CommRing R] (b : R) :
    (tateNormalForm (1 + b) b).Δ = -(b ^ 5 * (b ^ 2 + 11 * b - 1)) := by
  rw [tateNormalForm_Δ]; ring

lemma isUnit_yOneFiveParam (R : Type*) [CommRing R] : IsUnit (yOneFiveParam R) := by
  have hu : IsUnit (algebraMap R[X] (yOneFiveRing R) (yOneFivePoly R)) :=
    IsLocalization.Away.algebraMap_isUnit (yOneFivePoly R)
  dsimp [yOneFivePoly] at hu
  rw [map_mul, map_pow] at hu
  exact (isUnit_pow_iff (by norm_num : 5 ≠ 0)).mp (isUnit_of_mul_isUnit_left hu)

instance isElliptic_yOneFiveCurve (R : Type*) [CommRing R] :
    (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).IsElliptic := by
  refine ⟨?_⟩
  rw [yOneFiveDelta_eq]
  refine IsUnit.neg ?_
  have hu := IsLocalization.Away.algebraMap_isUnit (S := yOneFiveRing R) (yOneFivePoly R)
  dsimp [yOneFivePoly] at hu
  simpa [yOneFiveParam, map_ofNat] using hu

/-- The coordinate `t` as a unit of `yOneFiveRing R`. -/
def yOneFiveCoord (R : Type*) [CommRing R] : (yOneFiveRing R)ˣ :=
  (isUnit_yOneFiveParam R).unit

lemma ringHom_ext_yOneFiveRing {R S : Type*} [CommRing R] [CommRing S]
    {f g : yOneFiveRing R →+* S} (hR : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (ht : f (yOneFiveParam R) = g (yOneFiveParam R)) : f = g := by
  apply IsLocalization.ringHom_ext (.powers (yOneFivePoly R))
  ext1
  · ext r; exact hR r
  · simpa [yOneFiveParam] using ht

/-- Point of `W.toEllipticCurveGeom` coming from an affine point of `W`. -/
def geomPointOfAffine {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    {x y : R} (h : W.toAffine.Equation x y) :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
  Over.homMk (W.projModelAffinePoint h ≫ W.toEllipticCurveGeomIso.inv) (by
    change (W.projModelAffinePoint h ≫ W.toEllipticCurveGeomIso.inv) ≫
      W.toEllipticCurveGeom.structureMap = 𝟙 (Spec (.of R))
    rw [Category.assoc,
      (Iso.inv_comp_eq W.toEllipticCurveGeomIso).mpr W.toEllipticCurveGeomIso_hom_projModelOver.symm,
      W.projModelAffinePoint_projModelOver])

lemma geomPointOfAffine_zpow_left {R : Type} [CommRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] {x y : R} (h : W.toAffine.Equation x y) (n : ℤ) :
    (geomPointOfAffine W h ^ n).left =
      W.projModelAffinePoint h ≫ W.projModelMulBy n ≫ W.toEllipticCurveGeomIso.inv := by
  rw [← EllipticCurveGeom.comp_mulBy W.toEllipticCurveGeom (geomPointOfAffine W h) n,
    Over.comp_left, projModelMulBy_eq]
  simp [geomPointOfAffine, Category.assoc]

lemma geomPointOfAffine_pow_five_eq_one_iff {R : Type} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] {x y : R} (h : W.toAffine.Equation x y) :
    W.projModelAffinePoint h ≫ W.projModelMulBy 5 = W.projModelZero ↔
      W.projModelAffinePoint h ≫ W.projModelMulBy 4 =
        W.projModelAffinePoint h ≫ W.projModelMulBy (-1) := by
  let P := geomPointOfAffine W h
  have h5 : (P ^ (5 : ℤ) = 1) ↔ (P ^ (4 : ℤ) = P ^ (-1 : ℤ)) := by
    rw [show (5 : ℤ) = 4 + 1 from rfl, zpow_add, mul_eq_one_iff_eq_inv, zpow_one, zpow_neg_one]
  have hL : (P ^ (5 : ℤ) = 1) ↔ W.projModelAffinePoint h ≫ W.projModelMulBy 5 = W.projModelZero := by
    constructor
    · intro hP
      have h1 := congrArg Over.Hom.left hP
      rw [geomPointOfAffine_zpow_left] at h1
      have h0 : (1 : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap).left =
          W.projModelZero ≫ W.toEllipticCurveGeomIso.inv := by
        change W.toEllipticCurveGeom.zero = W.projModelZero ≫ W.toEllipticCurveGeomIso.inv
        rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h0, ← Category.assoc, cancel_mono W.toEllipticCurveGeomIso.inv] at h1
      exact h1
    · intro hP; ext1
      rw [geomPointOfAffine_zpow_left, ← Category.assoc, hP]
      change W.projModelZero ≫ W.toEllipticCurveGeomIso.inv = W.toEllipticCurveGeom.zero
      rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hR : (P ^ (4 : ℤ) = P ^ (-1 : ℤ)) ↔
      W.projModelAffinePoint h ≫ W.projModelMulBy 4 =
        W.projModelAffinePoint h ≫ W.projModelMulBy (-1) := by
    constructor
    · intro hP
      have h1 := congrArg Over.Hom.left hP
      rw [geomPointOfAffine_zpow_left, geomPointOfAffine_zpow_left, ← Category.assoc,
        ← Category.assoc, cancel_mono W.toEllipticCurveGeomIso.inv] at h1
      exact h1
    · intro hP; ext1
      rw [geomPointOfAffine_zpow_left, geomPointOfAffine_zpow_left, ← Category.assoc,
        ← Category.assoc, hP]
  exact hL.symm.trans (h5.trans hR)

lemma tateNormalForm_projModelMulBy_five_eq_projModelZero_of_eq {R : Type} [CommRing R]
    {b : R} [(tateNormalForm (1 + b) b).IsElliptic] :
    (tateNormalForm (1 + b) b).projModelAffinePoint (equation_tateNormalForm_zero (1 + b) b) ≫
      (tateNormalForm (1 + b) b).projModelMulBy 5 =
      (tateNormalForm (1 + b) b).projModelZero := by
  rw [geomPointOfAffine_pow_five_eq_one_iff]
  have hb : IsUnit b := isUnit_of_isUnit_tateNormalForm_Δ (tateNormalForm (1 + b) b).isUnit_Δ
  have hm4 : (tateNormalForm (1 + b) b).projModelMulBy 4 =
      (tateNormalForm (1 + b) b).projModelMulBy 2 ≫
        (tateNormalForm (1 + b) b).projModelMulBy 2 := by
    simpa using (tateNormalForm (1 + b) b).projModelMulBy_mul 2 2
  have hm1 : (tateNormalForm (1 + b) b).projModelMulBy (-1) =
      (tateNormalForm (1 + b) b).projModelNeg := by simp [projModelMulBy_eq]
  rw [hm4, ← Category.assoc, tateNormalForm_projModelMulBy_two_zero, hm1,
    projModelAffinePoint_projModelNeg]
  have hψ₂ : IsUnit ((tateNormalForm (1 + b) b).ψ₂.evalEval (-b) (b * ((1 + b) - 1))) := by
    rw [evalEval_ψ₂_tateNormalForm_neg_mul_sub_one, add_sub_cancel_left]; exact hb.mul hb
  have hneg : (tateNormalForm (1 + b) b).toAffine.Equation 0
      ((tateNormalForm (1 + b) b).toAffine.negY 0 0) :=
    ((tateNormalForm (1 + b) b).toAffine.equation_neg 0 0).mpr (equation_tateNormalForm_zero _ _)
  rw [projModelAffinePoint_projModelMulBy_two_eq_iff _ hψ₂ hneg,
    Projective.dblXYZ_some (equation_tateNormalForm_neg_mul_sub_one (1 + b) b)]
  ext i; fin_cases i <;> simp [Affine.negY, ψ₂, Affine.evalEval_polynomialY,
    Affine.evalEval_polynomialX, eval_Ψ₃, b₂, b₄, b₆, b₈, tateNormalForm_a₁,
    tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄, tateNormalForm_a₆] <;> ring

lemma tateNormalForm_projModelMulBy_five_eq_projModelZero_iff {K : Type} [Field K]
    {a b : K} [(tateNormalForm a b).IsElliptic] :
    (tateNormalForm a b).projModelAffinePoint (equation_tateNormalForm_zero a b) ≫
      (tateNormalForm a b).projModelMulBy 5 =
      (tateNormalForm a b).projModelZero ↔ a = 1 + b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact tateNormalForm_projModelMulBy_five_eq_projModelZero_of_eq⟩
  rw [geomPointOfAffine_pow_five_eq_one_iff] at h
  have hb : b ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ (tateNormalForm a b).isUnit_Δ).ne_zero
  have hm4 : (tateNormalForm a b).projModelMulBy 4 =
      (tateNormalForm a b).projModelMulBy 2 ≫ (tateNormalForm a b).projModelMulBy 2 := by
    simpa using (tateNormalForm a b).projModelMulBy_mul 2 2
  have hm1 : (tateNormalForm a b).projModelMulBy (-1) = (tateNormalForm a b).projModelNeg := by
    simp [projModelMulBy_eq]
  rw [hm1, projModelAffinePoint_projModelNeg] at h
  have hneg : (tateNormalForm a b).toAffine.Equation 0 ((tateNormalForm a b).toAffine.negY 0 0) :=
    ((tateNormalForm a b).toAffine.equation_neg 0 0).mpr (equation_tateNormalForm_zero _ _)
  by_cases ha1 : a = 1
  · exfalso
    have h4z : (tateNormalForm a b).projModelAffinePoint (equation_tateNormalForm_zero a b) ≫
        (tateNormalForm a b).projModelMulBy 4 = (tateNormalForm a b).projModelZero :=
      tateNormalForm_projModelMulBy_four_eq_projModelZero_iff.mpr ha1
    rw [h4z] at h
    rcases isEmpty_or_nonempty (Spec (.of K)) with hE | ⟨⟨s⟩⟩
    · exact hE.false default
    · have hne : (tateNormalForm a b).projModelAffinePoint hneg s ≠
          (tateNormalForm a b).projModelZero s :=
        ((tateNormalForm a b).ne_projModelZero_iff_mem_basicOpen
          (projModelAffinePoint_projModelOver _) s).mpr
          ((tateNormalForm a b).projModelAffinePoint_mem_basicOpen _ s)
      exact hne (congrArg (· s) h.symm)
  · have hψ₂ : IsUnit ((tateNormalForm a b).ψ₂.evalEval (-b) (b * (a - 1))) := by
      rw [evalEval_ψ₂_tateNormalForm_neg_mul_sub_one]
      exact (mul_ne_zero hb (sub_ne_zero.mpr ha1)).isUnit
    rw [hm4, ← Category.assoc, tateNormalForm_projModelMulBy_two_zero,
      projModelAffinePoint_projModelMulBy_two_eq_iff _ hψ₂ hneg,
      Projective.dblXYZ_some (equation_tateNormalForm_neg_mul_sub_one a b)] at h
    have h0 := congrArg (· 0) h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      evalEval_ψ₂_tateNormalForm_neg_mul_sub_one, Affine.evalEval_polynomialX, eval_Ψ₃,
      Affine.negY, b₂, b₄, b₆, b₈, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃,
      tateNormalForm_a₄, tateNormalForm_a₆] at h0
    have hpoly : b ^ 4 * (a - 1) * (1 + b - a) = 0 := by linear_combination h0
    have h1ba : 1 + b - a = 0 := by
      rcases mul_eq_zero.mp hpoly with hba | h1ba
      · rcases mul_eq_zero.mp hba with hb4 | ha1'
        · exact absurd hb4 (pow_ne_zero 4 hb)
        · exact absurd (sub_eq_zero.mp ha1') ha1
      · exact h1ba
    exact (sub_eq_zero.mp h1ba).symm

private lemma tateNormalForm_projModelAffinePoint_mulBy_five_eq_zero_iff {K : Type} [Field K]
    {W : WeierstrassCurve K} [W.IsElliptic] {a b : K} (hW : W = tateNormalForm a b)
    (h₀ : W.toAffine.Equation 0 0) :
    W.projModelAffinePoint h₀ ≫ W.projModelMulBy 5 = W.projModelZero ↔ a = 1 + b := by
  subst hW
  exact tateNormalForm_projModelMulBy_five_eq_projModelZero_iff

lemma specMap_comp_pointHom_pow_five_eq_zero_iff {K : Type} [Field K]
    (φ : ULift.{0} UniversalTate.Ring →+* K) :
    Spec.map (CommRingCat.ofHom φ) ≫ (UniversalTate.pointHom.{0} ^ 5).left =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero ↔
      φ UniversalTate.curveULift.a₁ = 1 + φ UniversalTate.curveULift.a₃ := by
  rw [UniversalTate.pointHom_pow_left, Nat.cast_ofNat, UniversalTate.curveGeom_zero_eq]
  simp only [← Category.assoc, cancel_mono (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).inv]
  rw [UniversalTate.point_def,
    ← UniversalTate.curveULift.projModelAffinePoint_projModelBaseChange φ,
    Category.assoc, ← UniversalTate.curveULift.projModelMulBy_projModelBaseChange φ 5,
    ← Category.assoc, ← UniversalTate.curveULift.projModelZero_projModelBaseChange φ,
    UniversalTate.curveULift.comp_projModelBaseChange_eq_iff φ (by simp)]
  have hpt : (UniversalTate.curveULift.map φ).projModelAffinePoint
        (UniversalTate.equation_curveULift_zero.map φ) =
      (UniversalTate.curveULift.map φ).projModelAffinePoint
        (by simp : (UniversalTate.curveULift.map φ).toAffine.Equation 0 0) :=
    (projModelAffinePoint_inj _).mpr ⟨map_zero φ, map_zero φ⟩
  rw [hpt]
  exact tateNormalForm_projModelAffinePoint_mulBy_five_eq_zero_iff
    (UniversalTate.map_curveULift φ) _

end Lib.HilbertModularForms.Geometry.Classical.X1
