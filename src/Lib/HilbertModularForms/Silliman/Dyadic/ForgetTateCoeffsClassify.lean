module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Mathlib.Tactic.Lemma

/-!
# Field points of `Y₁(N)` classifying a pointed Weierstrass curve

For an elliptic Weierstrass curve `W` over a field `F` and a point `Q` of exact order `N ≥ 4`, any
classifying pair `(f, g)` of the pointed elliptic curve `(toEllipticCurveGeom W, Q)` into the
universal Tate normal form over `Y₁(N)` has `f = yOnePointsEquiv.symm (tateNormalFormCoeffs ⟨W, Q⟩)`
(`yOne_eq_yOnePointsEquiv_symm_of_classifies`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section Classify

/-- The base change morphism from `toEllipticCurveGeom V` to the universal Tate normal form, for
`V = curveULift.map φ`. -/
def tateBaseChangeHom {F : Type} [Field F] (φ : ULift.{0} UniversalTate.Ring →+* F)
    (V : WeierstrassCurve F) [V.IsElliptic] (hV : UniversalTate.curveULift.map φ = V) :
    (toEllipticCurveGeom V).carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
  (toEllipticCurveGeomIso V).hom ≫ eqToHom (congrArg projModel hV.symm) ≫
    UniversalTate.curveULift.projModelBaseChange φ ≫
    (toEllipticCurveGeomIso UniversalTate.curveULift).inv

lemma tateBaseChangeHom_spec {F : Type} [Field F] (φ : ULift.{0} UniversalTate.Ring →+* F)
    (V : WeierstrassCurve F) [V.IsElliptic] (hV : UniversalTate.curveULift.map φ = V)
    (h : V.toAffine.Equation 0 0) :
    IsPullback (tateBaseChangeHom φ V hV) (toEllipticCurveGeom V).structureMap
        UniversalTate.curveGeom.{0}.structureMap (Spec.map (CommRingCat.ofHom φ)) ∧
      (toEllipticCurveGeom V).zero ≫ tateBaseChangeHom φ V hV =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero ∧
      (V.projModelAffinePoint h ≫ (toEllipticCurveGeomIso V).inv) ≫ tateBaseChangeHom φ V hV =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.pointHom.{0}.left := by
  subst hV
  simp only [tateBaseChangeHom, eqToHom_refl, Category.id_comp]
  refine ⟨isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange _ φ,
    zero_toEllipticCurveGeomIso_hom_projModelBaseChange _ φ, ?_⟩
  have h' : (UniversalTate.curveULift.map φ).projModelAffinePoint h =
      (UniversalTate.curveULift.map φ).projModelAffinePoint
        (UniversalTate.equation_curveULift_zero.map φ) :=
    (projModelAffinePoint_inj h).mpr ⟨(map_zero φ).symm, (map_zero φ).symm⟩
  rw [UniversalTate.pointHom_left, h', Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, projModelAffinePoint_projModelBaseChange, Category.assoc,
    UniversalTate.point_def]

/-- **Field points of `Y₁(N)` read off Tate normal form coefficients.** A classifying pair `(f, g)`
of `(toEllipticCurveGeom W, Q)` into `Y₁(N)` has `f` the point with coordinates
`tateNormalFormCoeffs ⟨W, Q⟩`. -/
theorem yOne_eq_yOnePointsEquiv_symm_of_classifies {F : Type} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (Q : W.toAffine.Point)
    (hQ : (⟨W, Q⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N)
    (f : Spec (.of F) ⟶ UniversalTate.yOne.{0} N)
    (g : (toEllipticCurveGeom W).carrier ⟶ UniversalTate.curveGeom.{0}.carrier)
    (hg : IsPullback g (toEllipticCurveGeom W).structureMap UniversalTate.curveGeom.{0}.structureMap
      (f ≫ UniversalTate.yOneι N))
    (h0 : (toEllipticCurveGeom W).zero ≫ g =
      (f ≫ UniversalTate.yOneι N) ≫ UniversalTate.curveGeom.{0}.zero)
    (hP : (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q)).left ≫ g =
      (f ≫ UniversalTate.yOneι N) ≫ UniversalTate.pointHom.{0}.left) :
    f = (UniversalTate.yOnePointsEquiv F N).symm
      ⟨(⟨W, Q⟩ : PointedWeierstrassCurve F).tateNormalFormCoeffs,
        PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN hQ⟩ := by
  have hord := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hQ).2
  obtain ⟨hb, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨W, Q⟩
    (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (hord ▸ by omega))
    (nsmul_ne_zero_of_lt_addOrderOf (by decide) (hord ▸ by omega))
  obtain ⟨hPN, hPk⟩ := (EllipticCurveGeom.exists_yOne_iff hN).mp ⟨f, g, hg, h0, hP⟩
  set p : PointedWeierstrassCurve.tateNormalFormExactOrder F N :=
    ⟨_, PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN hQ⟩ with hp
  rcases Q with _ | ⟨x, y, hxy⟩
  · rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl, addOrderOf_zero] at hord
    omega
  rw [PointedWeierstrassCurve.tateNormalForm_def,
    PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff] at hC
  obtain ⟨hCW, hx, hy⟩ := hC
  simp only [mul_zero, zero_add] at hx hy
  let φ := UniversalTate.liftULift
    (PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder p.property)
  have hpt : (UniversalTate.yOnePointsEquiv F N).symm p ≫ UniversalTate.yOneι N =
      Spec.map (CommRingCat.ofHom φ) := UniversalTate.yOnePointsEquiv_symm_comp_yOneι p
  have hφW : UniversalTate.curveULift.map φ = C • W := by
    rw [hCW]; exact UniversalTate.map_liftULift _
  have h00 : (C • W).toAffine.Equation 0 0 := by
    rw [hCW]; exact equation_tateNormalForm_zero _ _
  obtain ⟨hT, hT0, hTP⟩ := tateBaseChangeHom_spec φ (C • W) hφW h00
  let s1 : (toEllipticCurveGeom W).carrier ⟶ (toEllipticCurveGeom (C • W)).carrier :=
    (toEllipticCurveGeomIso W).hom ≫ (W.projModelVariableChangeIso C).inv ≫
      (toEllipticCurveGeomIso (C • W)).inv
  have hinv : (W.projModelVariableChangeIso C).inv ≫ (C • W).projModelOver = W.projModelOver := by
    rw [Iso.inv_comp_eq, projModelVariableChangeIso_hom_projModelOver]
  have hsq : IsPullback s1 (toEllipticCurveGeom W).structureMap
      (toEllipticCurveGeom (C • W)).structureMap (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp only [s1, Category.assoc, Category.comp_id, ← toEllipticCurveGeomIso_hom_projModelOver,
      Iso.inv_hom_id_assoc, hinv]
  have hs0 : (toEllipticCurveGeom W).zero ≫ s1 = (toEllipticCurveGeom (C • W)).zero := by
    have h1 : W.projModelZero ≫ (W.projModelVariableChangeIso C).inv = (C • W).projModelZero := by
      rw [Iso.comp_inv_eq, projModelZero_projModelVariableChangeIso_hom]
    simp only [s1, zero_toEllipticCurveGeomIso_hom_assoc, reassoc_of% h1, Iso.comp_inv_eq,
      zero_toEllipticCurveGeomIso_hom]
  have hsP : (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y hxy))).left ≫ s1 =
      (C • W).projModelAffinePoint h00 ≫ (toEllipticCurveGeomIso (C • W)).inv := by
    have h1 : W.projModelAffinePoint hxy.1 ≫ (W.projModelVariableChangeIso C).inv =
        (C • W).projModelAffinePoint h00 := by
      rw [Iso.comp_inv_eq, projModelAffinePoint_projModelVariableChangeIso_hom,
        projModelAffinePoint_inj]
      simp [hx, hy]
    rw [toEllipticCurveGeomPointsMulEquiv_symm_apply_left, toAdd_ofAdd,
      projModelPointsEquiv_symm_some_eq]
    simp only [s1, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h1]
  have huniq := (EllipticCurveGeom.existsUnique_yOne hN hPN hPk).unique
    (y₁ := (f, g)) (y₂ := ((UniversalTate.yOnePointsEquiv F N).symm p,
      s1 ≫ tateBaseChangeHom φ (C • W) hφW)) ⟨hg, h0, hP⟩ ?_
  · exact congrArg Prod.fst huniq
  refine ⟨?_, ?_, ?_⟩
  · have h := hsq.paste_horiz hT
    rw [Category.id_comp] at h
    simpa only [hpt] using h
  · simp only [hpt, ← Category.assoc, hs0, hT0]
  · simp only [hpt, ← Category.assoc, hsP, hTP]

end Classify

end Lib.HilbertModularForms.Geometry.Classical.X1
