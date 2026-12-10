module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ForgetDyadic
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneBaseExt
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Lib.HilbertModularForms.Geometry.Classical.X1.YOnePullbackHelpers
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneRingExt
import Lib.HilbertModularForms.Silliman.Dyadic.ForgetTateCoeffsClassify
import Mathlib.Tactic.Lemma

/-!
# Field points of `Y₁(N)` over `K₀` and Tate normal form coefficients

For a field `K₀` of characteristic zero, `N ≥ 4` and a ring homomorphism
`g : yOneBaseRing K₀ N →+* F` to a field, write `a, c` for the `g`-images of the universal Tate
coefficients `A, B`. This file proves:
- `yOneTateCoeffs_mem_exactOrder`: `(a, c) ∈ tateNormalFormExactOrder F N`;
- `yOneTate_jUniv`: `g (jUniv K₀ N) = (tateNormalForm a c).j`;
- `yOneForgetDyadic_tateCoeffs`: the composite of `g` with the dyadic forgetful map
  `yOneForgetDyadicRingHom` (`P ↦ P ^ 2^b`) sends `A, B` to
  `tateNormalFormCoeffs ⟨tateNormalForm a c, 2 ^ b • (0, 0)⟩`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section TateCoeffs

lemma ΓSpecIso_inv_appTop_hom_eq_preimage {R : CommRingCat.{0}} {F : Type} [Field F]
    (ψ : Spec (.of F) ⟶ Spec R) :
    (Scheme.ΓSpecIso R).inv ≫ ψ.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom = Spec.preimage ψ := by
  conv_lhs => rw [← Spec.map_preimage ψ]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The composite `Y₁(N)_{K₀} ≅ Spec K₀ × Y₁(N) ⟶ Y₁(N) ⟶ Spec ℤ[A, B][Δ⁻¹]`. -/
abbrev yOneTateBase (K₀ : Type) [CommRing K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    (EllObj.yOne (Spec (.of K₀)) N).base ⟶ Spec (.of (ULift.{0} UniversalTate.Ring)) :=
  ((yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫ prod.snd) ≫ UniversalTate.yOneι N

lemma yOneTateHom_eq_appTop (K₀ : Type) [CommRing K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    (Q : UniversalTate.Ring) :
    yOneTateHom K₀ hN4 Q = (yOneTateBase K₀ hN4).appTop.hom
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv.hom (ULift.up Q)) := by
  have hspec : tateULiftIso.hom =
      Spec.map (CommRingCat.ofHom tateRingEquivULift.symm.toRingHom) := rfl
  have hinner : CommRingCat.Hom.hom tateULiftIso.hom.appTop
      ((Scheme.ΓSpecIso (.of TateRing)).inv (tateRingEquiv Q)) =
      (Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ⟨Q⟩ := by
    rw [hspec, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    rfl
  dsimp only [yOneTateHom, yOneTateBase, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [Category.assoc, ← Category.assoc (Limits.prod.snd), Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]
  erw [hinner]
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]

lemma yOneTateHom_point_apply (K₀ : Type) [CommRing K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    {F : Type} [Field F] (x : Spec (.of F) ⟶ (EllObj.yOne (Spec (.of K₀)) N).base)
    (Q : UniversalTate.Ring) :
    (x.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom (yOneTateHom K₀ hN4 Q) =
      (Spec.preimage (x ≫ yOneTateBase K₀ hN4)).hom (ULift.up Q) := by
  rw [yOneTateHom_eq_appTop, ← ΓSpecIso_inv_appTop_hom_eq_preimage, Scheme.Hom.comp_appTop]
  rfl

lemma exists_point_yOneBase (K₀ : Type) [Field K₀] [CharZero K₀] {N : ℕ} [NeZero N]
    {F : Type} [Field F] (g : yOneBaseRing K₀ N →+* F) :
    ∃ x : Spec (.of F) ⟶ (EllObj.yOne (Spec (.of K₀)) N).base,
      (x.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom = g := by
  let Y := (EllObj.yOne (Spec (.of K₀)) N).base
  have _ : IsAffine Y :=
    EllObj.isAffine_yOne_base _ _ (natCast_residueField_ne_zero_of_field K₀ N)
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ Y.isoSpec.inv, ?_⟩
  have hinv : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
    have h1 : Y.isoSpec.inv.appTop ≫ Y.isoSpec.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at h1
    exact (Iso.comp_hom_eq_id _).mp h1
  rw [Scheme.Hom.comp_appTop, hinv, Category.assoc, ΓSpecIso_inv_appTop_hom_eq_preimage,
    Spec.preimage_map]
  rfl

lemma curveULift_a₁_eq : UniversalTate.curveULift.{0}.a₁ =
    ULift.up (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (.X 0)) := by
  rw [UniversalTate.curveULift_a₁, UniversalTate.curve_a₁]

lemma curveULift_a₃_eq : UniversalTate.curveULift.{0}.a₃ =
    ULift.up (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (.X 1)) := by
  rw [UniversalTate.curveULift_a₃, UniversalTate.curve_a₃]

lemma yOneTateCoeffs_point_mem (K₀ : Type) [CommRing K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    {F : Type} [Field F] [DecidableEq F]
    (x : Spec (.of F) ⟶ (EllObj.yOne (Spec (.of K₀)) N).base) :
    ((Spec.preimage (x ≫ yOneTateBase K₀ hN4)).hom UniversalTate.curveULift.a₁,
      (Spec.preimage (x ≫ yOneTateBase K₀ hN4)).hom UniversalTate.curveULift.a₃) ∈
      PointedWeierstrassCurve.tateNormalFormExactOrder F N := by
  have h := (UniversalTate.yOnePointsEquiv F N
    (x ≫ (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫ prod.snd)).property
  rw [UniversalTate.coe_yOnePointsEquiv_apply] at h
  simpa only [yOneTateBase, Category.assoc] using h

/-- The `g`-images of the universal Tate coefficients form a Tate normal form of exact order `N`. -/
theorem yOneTateCoeffs_mem_exactOrder (K₀ : Type) [Field K₀] [CharZero K₀] {N : ℕ} [NeZero N]
    (hN4 : 4 ≤ N) {F : Type} [Field F] [DecidableEq F] (g : yOneBaseRing K₀ N →+* F) :
    (g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))),
      g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1)))) ∈
      PointedWeierstrassCurve.tateNormalFormExactOrder F N := by
  obtain ⟨x, rfl⟩ := exists_point_yOneBase K₀ g
  rw [yOneTateHom_point_apply, yOneTateHom_point_apply, ← curveULift_a₁_eq, ← curveULift_a₃_eq]
  exact yOneTateCoeffs_point_mem K₀ hN4 x

lemma point_appTop_yOneTateBase_apply (K₀ : Type) [CommRing K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    {F : Type} [Field F] (x : Spec (.of F) ⟶ (EllObj.yOne (Spec (.of K₀)) N).base)
    (u : ULift.{0} UniversalTate.Ring) :
    (x.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom ((yOneTateBase K₀ hN4).appTop.hom
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv.hom u)) =
      (Spec.preimage (x ≫ yOneTateBase K₀ hN4)).hom u := by
  rw [← ΓSpecIso_inv_appTop_hom_eq_preimage, Scheme.Hom.comp_appTop]
  rfl

/-- `g` sends `jUniv K₀ N` to the `j`-invariant of the Tate normal form with the `g`-images of the
universal coefficients. -/
theorem yOneTate_jUniv (K₀ : Type) [Field K₀] [CharZero K₀] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N)
    {F : Type} [Field F] (g : yOneBaseRing K₀ N →+* F)
    [(WeierstrassCurve.tateNormalForm
      (g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))))
      (g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))))).IsElliptic] :
    g (jUniv K₀ N) = (WeierstrassCurve.tateNormalForm
      (g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))))
      (g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))))).j := by
  have jeq : ∀ {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic], W₁ = W₂ →
      W₁.j = W₂.j := by
    intro W₁ W₂ _ _ h
    subst h
    rfl
  obtain ⟨x, rfl⟩ := exists_point_yOneBase K₀ g
  obtain ⟨gK, hgK, h0K, _⟩ := yOneBase_pullback_universalTate (Spec (.of K₀)) hN4
  have hj : (yOneTateBase K₀ hN4).appTop.hom UniversalTate.curveGeom.{0}.j = jUniv K₀ N :=
    EllipticCurveGeom.appTop_j_of_isPullback hgK h0K
  have hW : UniversalTate.curveULift.map (Spec.preimage (x ≫ yOneTateBase K₀ hN4)).hom =
      WeierstrassCurve.tateNormalForm
        ((x.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom
          (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))))
        ((x.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom
          (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1)))) := by
    rw [UniversalTate.map_curveULift, yOneTateHom_point_apply, yOneTateHom_point_apply,
      ← curveULift_a₁_eq, ← curveULift_a₃_eq]
  rw [← hj, WeierstrassCurve.j_toEllipticCurveGeom, point_appTop_yOneTateBase_apply,
    ← WeierstrassCurve.map_j]
  exact jeq hW

end TateCoeffs

section Forget

/-- **Forget-map compatibility with Tate normal form coefficients.** For
`g : yOneBaseRing K₀ (2 ^ b * M') →+* F` with `a, c` the `g`-images of the universal Tate
coefficients, the composite of `g` with the dyadic forgetful map (`P ↦ P ^ 2^b`) sends the universal
Tate coefficients of level `M'` to the Tate normal form coefficients of
`(tateNormalForm a c, 2 ^ b • (0, 0))`. -/
theorem yOneForgetDyadic_tateCoeffs (K₀ : Type) [Field K₀] [CharZero K₀] {b M' : ℕ} [NeZero M']
    [NeZero (2 ^ b * M')] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hN4 : 4 ≤ 2 ^ b * M')
    {F : Type} [Field F] [DecidableEq F] (g : yOneBaseRing K₀ (2 ^ b * M') →+* F) :
    let a := g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0)))
    let c := g (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1)))
    ∃ hc : c ≠ 0,
      (g (yOneForgetDyadicRingHom K₀ hb hM'4
          (yOneTateHom K₀ hM'4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0)))),
        g (yOneForgetDyadicRingHom K₀ hb hM'4
          (yOneTateHom K₀ hM'4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))))) =
      PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨WeierstrassCurve.tateNormalForm a c,
          (2 ^ b) • (WeierstrassCurve.Affine.Point.some 0 0
            (WeierstrassCurve.nonsingular_tateNormalForm_zero a hc))⟩ := by
  intro a c
  obtain ⟨x, hx⟩ := exists_point_yOneBase K₀ g
  let φ := (Spec.preimage (x ≫ yOneTateBase K₀ hN4)).hom
  have hφx : Spec.map (CommRingCat.ofHom φ) = x ≫ yOneTateBase K₀ hN4 := by
    simp only [φ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have ha : a = φ UniversalTate.curveULift.a₁ := by
    change g _ = _
    rw [← hx, yOneTateHom_point_apply, curveULift_a₁_eq]
  have hc' : c = φ UniversalTate.curveULift.a₃ := by
    change g _ = _
    rw [← hx, yOneTateHom_point_apply, curveULift_a₃_eq]
  have hmem : (a, c) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F (2 ^ b * M') := by
    rw [ha, hc']; exact yOneTateCoeffs_point_mem K₀ hN4 x
  obtain ⟨hc, hex⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp hmem
  refine ⟨hc, ?_⟩
  rw [PointedWeierstrassCurve.tateNormalForm_def] at hex
  obtain ⟨hell, hordN⟩ := (PointedWeierstrassCurve.mem_exactOrder_iff _).mp hex
  let W := WeierstrassCurve.tateNormalForm a c
  have _ : W.IsElliptic := hell
  have h00 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero a hc
  have hW : UniversalTate.curveULift.map φ = W := by
    rw [UniversalTate.map_curveULift, ← ha, ← hc']
  obtain ⟨hgE, h0E, hPE⟩ := tateBaseChangeHom_spec φ W hW h00.1
  obtain ⟨gN, hgN, h0N, hPN⟩ := yOneBase_pullback_universalTate (Spec (.of K₀)) hN4
  obtain ⟨gM, hgM, h0M, hPM⟩ := yOneBase_pullback_universalTate (Spec (.of K₀)) hM'4
  -- `E` is the pullback of the universal curve over `Y₁(N)` along `x`
  rw [hφx] at hgE h0E hPE
  let h := hgN.lift (tateBaseChangeHom φ W hW) ((toEllipticCurveGeom W).structureMap ≫ x)
    (by rw [hgE.w, Category.assoc])
  have hE : IsPullback h (toEllipticCurveGeom W).structureMap
      (EllObj.yOne (Spec (.of K₀)) (2 ^ b * M')).curve.structureMap x :=
    IsPullback.of_right' hgE hgN
  have hhg : h ≫ gN = tateBaseChangeHom φ W hW := hgN.lift_fst _ _ _
  have hhs : h ≫ (EllObj.yOne (Spec (.of K₀)) (2 ^ b * M')).curve.structureMap =
      (toEllipticCurveGeom W).structureMap ≫ x := hgN.lift_snd _ _ _
  have h0E' : (toEllipticCurveGeom W).zero ≫ h =
      x ≫ (EllObj.yOne (Spec (.of K₀)) (2 ^ b * M')).curve.zero := by
    refine hgN.hom_ext ?_ ?_
    · rw [Category.assoc, hhg, h0E]
      simp only [yOneTateBase, Category.assoc, h0N]
    · simp [hhs]
  let P0 : W.toAffine.Point := .some 0 0 h00
  have hP0 : W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P0) =
      EllipticCurveGeom.pointsPullback hE h0E' EllObj.yOnePoint := by
    rw [EllipticCurveGeom.eq_pointsPullback_iff]
    refine hgN.hom_ext ?_ ?_
    · rw [Category.assoc, hhg, Category.assoc, hPN,
        toEllipticCurveGeomPointsMulEquiv_symm_apply_left, toAdd_ofAdd,
        projModelPointsEquiv_symm_some_eq, hPE, Category.assoc]
    · rw [Category.assoc, hhs, ← Category.assoc, EllipticCurveGeom.left_comp_structureMap,
        Category.assoc, EllipticCurveGeom.left_comp_structureMap]
      simp
  let k := yOneForgetDyadicObj (Spec (.of K₀)) hb hM'4
  have hkspec : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι (Spec (.of K₀)) M').isPullback
      (k ≫ EllObj.yOneι (Spec (.of K₀)) M').zero_total (EllObj.universalTatePoint (Spec (.of K₀))) =
      EllObj.yOnePoint ^ (2 ^ b) :=
    (Classical.choose_spec (EllObj.existsUnique_hom_yOne hM'4
      (isOfNaiveExactOrder_pow_dyadic (Spec (.of K₀)) hb hM'4))).1
  have hk2 : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
      (EllObj.yOnePoint (B := Spec (.of K₀)) (N := M')) = EllObj.yOnePoint ^ (2 ^ b) := by
    rw [← yOnePoint_def_eq hM'4, ← hkspec]
    exact (EllipticCurveGeom.pointsPullback_comp (EllObj.yOneι (Spec (.of K₀)) M').isPullback
      (EllObj.yOneι (Spec (.of K₀)) M').zero_total k.isPullback k.zero_total
      (EllObj.universalTatePoint (Spec (.of K₀)))).symm
  have hkleft : (EllObj.yOnePoint (B := Spec (.of K₀)) (N := 2 ^ b * M') ^ (2 ^ b)).left ≫ k.total =
      k.base ≫ (EllObj.yOnePoint (B := Spec (.of K₀)) (N := M')).left := by
    rw [← hk2]; exact EllipticCurveGeom.pointsPullback_left_comp _ _ _
  let Q : W.toAffine.Point := (2 ^ b) • P0
  have hQ : W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q) =
      EllipticCurveGeom.pointsPullback hE h0E' (EllObj.yOnePoint ^ (2 ^ b)) := by
    rw [ofAdd_nsmul, map_pow, map_pow, hP0]
  have hQleft : (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q)).left ≫ h =
      x ≫ (EllObj.yOnePoint (B := Spec (.of K₀)) (N := 2 ^ b * M') ^ (2 ^ b)).left := by
    rw [hQ]; exact EllipticCurveGeom.pointsPullback_left_comp _ _ _
  have hQord : (⟨W, Q⟩ : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F M' := by
    refine (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨hell, ?_⟩
    change addOrderOf ((2 ^ b) • P0) = M'
    have hP0ord : addOrderOf P0 = 2 ^ b * M' := hordN
    rw [addOrderOf_nsmul_of_dvd (pow_ne_zero b two_ne_zero) (hP0ord ▸ dvd_mul_right _ _), hP0ord,
      Nat.mul_div_cancel_left _ (pow_pos two_pos b)]
  -- the classifying pair of `(E, 2^b • P0)` through the forgetful map
  let f1 := x ≫ k.base ≫ (yOneBaseIsoProd (Spec (.of K₀)) hM'4).inv ≫ prod.snd
  have hf1 := yOne_eq_yOnePointsEquiv_symm_of_classifies W hM'4 Q hQord f1 (h ≫ k.total ≫ gM)
    (by simpa only [f1, Category.assoc] using hE.paste_horiz (k.isPullback.paste_horiz hgM))
    (by simp only [f1, Category.assoc, reassoc_of% h0E', k.zero_total_assoc, h0M])
    (by simp only [f1, Category.assoc, reassoc_of% hQleft, reassoc_of% hkleft, hPM])
  have hcoe := congrArg (fun f ↦ (UniversalTate.yOnePointsEquiv F M' f : F × F)) hf1
  simp only [Equiv.apply_symm_apply, UniversalTate.coe_yOnePointsEquiv_apply] at hcoe
  rw [← hcoe]
  have hg : ∀ y, g (yOneForgetDyadicRingHom K₀ hb hM'4 y) =
      ((x ≫ k.base).appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom y := by
    intro y
    rw [← hx, Scheme.Hom.comp_appTop]
    rfl
  rw [hg, hg, yOneTateHom_point_apply, yOneTateHom_point_apply, ← curveULift_a₁_eq,
    ← curveULift_a₃_eq]
  simp only [f1, yOneTateBase, Category.assoc]

end Forget

end Lib.HilbertModularForms.Geometry.Classical.X1
