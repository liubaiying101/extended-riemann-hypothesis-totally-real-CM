module

public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneFiveTorsion
public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
public import Lib.HilbertModularForms.Geometry.Classical.X1.YOnePullbackHelpers
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import Mathlib.Tactic.Lemma

/-!
# Canonical Affine Isomorphism `Y₁(5)_R ≅ Spec R[t, (t⁵(t² + 11t - 1))⁻¹]`

Constructs the explicit elliptic family `yOneFiveEllObj R` over `Spec (yOneFiveRing R)`,
proves `(0, 0)` has naive exact order `5` (`isOfNaiveExactOrder_yOneFivePoint`), and
establishes the isomorphism `yOneFiveIso : (EllObj.yOne (Spec (.of R)) 5).base ≅ Spec (.of (yOneFiveRing R))`
over `Spec (.of R)` whenever `R` is an integral domain of characteristic `0` with `5 ∈ Rˣ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- The explicit Tate curve `Y² + (1 + t)XY + tY = X³ + tX²` over `Spec (yOneFiveRing R)` as an `EllObj` over `Spec R`. -/
abbrev yOneFiveEllObj (R : Type) [CommRing R] : EllObj (Spec (.of R)) where
  base := Spec (.of (yOneFiveRing R))
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap R (yOneFiveRing R)))
  curve := (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).toEllipticCurveGeom

/-- The section `(0, 0)` on `yOneFiveEllObj R`. -/
def yOneFivePoint (R : Type) [CommRing R] :
    𝟙_ (Over (yOneFiveEllObj R).base) ⟶ Over.mk (yOneFiveEllObj R).curve.structureMap :=
  geomPointOfAffine (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R))
    (equation_tateNormalForm_zero _ _)

private lemma geomPointOfAffine_ne_zero {R : Type} [CommRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] {x y : R} (h : W.toAffine.Equation x y) (s : Spec (.of R)) :
    (geomPointOfAffine W h).left s ≠ W.toEllipticCurveGeom.zero s := by
  intro heq
  have h1 := congrArg W.toEllipticCurveGeomIso.hom heq
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at h1
  change (W.projModelAffinePoint h ≫ W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeomIso.hom) s =
    (W.toEllipticCurveGeom.zero ≫ W.toEllipticCurveGeomIso.hom) s at h1
  rw [Iso.inv_hom_id, Category.comp_id, W.zero_toEllipticCurveGeomIso_hom] at h1
  exact ((W.ne_projModelZero_iff_mem_basicOpen (W.projModelAffinePoint_projModelOver h) s).mpr
    (W.projModelAffinePoint_mem_basicOpen h s)) h1

private lemma isOfNaiveExactOrder_tateNormalForm_five (R : Type) [CommRing R] :
    (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).toEllipticCurveGeom.IsOfNaiveExactOrder
      (geomPointOfAffine (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R))
        (equation_tateNormalForm_zero _ _)) 5 := by
  let W := tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)
  let P : 𝟙_ (Over (Spec (.of (yOneFiveRing R)))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
    geomPointOfAffine W (equation_tateNormalForm_zero _ _)
  have h5 : P ^ (5 : ℕ) = 1 := by
    ext1; rw [← zpow_natCast]; dsimp only [P]
    rw [geomPointOfAffine_zpow_left W (equation_tateNormalForm_zero _ _) (↑(5 : ℕ)), ← Category.assoc]
    change (W.projModelAffinePoint (equation_tateNormalForm_zero _ _) ≫
        (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).projModelMulBy 5) ≫
      W.toEllipticCurveGeomIso.inv = W.toEllipticCurveGeom.zero
    rw [tateNormalForm_projModelMulBy_five_eq_projModelZero_of_eq]
    change W.projModelZero ≫ W.toEllipticCurveGeomIso.inv = W.toEllipticCurveGeom.zero
    rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mpr ⟨h5, fun k hk0 hk5 ↦ ?_⟩
  refine (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mpr fun s hs ↦ ?_
  have hk_ne : ∀ {x y : yOneFiveRing R} (hxy : W.toAffine.Equation x y),
      P ^ k = geomPointOfAffine W hxy → False := fun hxy hpk ↦
    geomPointOfAffine_ne_zero W hxy s (hpk ▸ hs)
  have hneg0 : W.toAffine.Equation 0 (W.toAffine.negY 0 0) :=
    (W.toAffine.equation_neg 0 0).mpr (equation_tateNormalForm_zero _ _)
  have h2eq : W.toAffine.Equation (-yOneFiveParam R)
      (yOneFiveParam R * ((1 + yOneFiveParam R) - 1)) := equation_tateNormalForm_neg_mul_sub_one _ _
  have hneg2 : W.toAffine.Equation (-yOneFiveParam R)
      (W.toAffine.negY (-yOneFiveParam R) (yOneFiveParam R * ((1 + yOneFiveParam R) - 1))) :=
    (W.toAffine.equation_neg _ _).mpr h2eq
  have hP2 : P ^ (2 : ℕ) = geomPointOfAffine W h2eq := by
    ext1; rw [← zpow_natCast]; dsimp only [P]
    rw [geomPointOfAffine_zpow_left W (equation_tateNormalForm_zero _ _) (↑(2 : ℕ)), ← Category.assoc]
    change (W.projModelAffinePoint (equation_tateNormalForm_zero _ _) ≫
        (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).projModelMulBy 2) ≫
      W.toEllipticCurveGeomIso.inv = (geomPointOfAffine W h2eq).left
    rw [tateNormalForm_projModelMulBy_two_zero]; rfl
  have hneg_step : ∀ {x y : yOneFiveRing R} (hxy : W.toAffine.Equation x y)
      (hxy' : W.toAffine.Equation x (W.toAffine.negY x y)),
      (geomPointOfAffine W hxy)⁻¹ = geomPointOfAffine W hxy' := fun hxy hxy' ↦ by
    ext1; rw [← zpow_neg_one, geomPointOfAffine_zpow_left W hxy (-1), ← Category.assoc]
    have hm1 : W.projModelMulBy (-1) = W.projModelNeg := by simp [projModelMulBy_eq]
    rw [hm1, W.projModelAffinePoint_projModelNeg]; rfl
  interval_cases k
  · exact hk_ne (equation_tateNormalForm_zero _ _) (pow_one _)
  · exact hk_ne h2eq hP2
  · refine hk_ne hneg2 ?_
    have hp3 : P ^ (3 : ℕ) = (P ^ (2 : ℕ))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_add, show (3 : ℕ) + 2 = 5 from rfl, h5]
    rw [hp3, hP2]; exact hneg_step h2eq hneg2
  · refine hk_ne hneg0 ?_
    have hp4 : P ^ (4 : ℕ) = P⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ, h5]
    rw [hp4]; exact hneg_step (equation_tateNormalForm_zero _ _) hneg0

/-- `(0, 0)` has naive exact order `5` on `yOneFiveEllObj R` over any commutative ring `R`. -/
lemma isOfNaiveExactOrder_yOneFivePoint (R : Type) [CommRing R] :
    (yOneFiveEllObj R).curve.IsOfNaiveExactOrder (yOneFivePoint R) 5 :=
  isOfNaiveExactOrder_tateNormalForm_five R

private lemma projModel_eqToIso_spec {R : Type} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) {x₁ y₁ x₂ y₂ : R} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h1 : W₁.toAffine.Equation x₁ y₁) (h2 : W₂.toAffine.Equation x₂ y₂) :
    (eqToIso (congrArg WeierstrassCurve.projModel h)).hom ≫ W₂.projModelOver = W₁.projModelOver ∧
      W₁.projModelZero ≫ (eqToIso (congrArg WeierstrassCurve.projModel h)).hom = W₂.projModelZero ∧
      W₁.projModelAffinePoint h1 ≫ (eqToIso (congrArg WeierstrassCurve.projModel h)).hom =
        W₂.projModelAffinePoint h2 := by subst h hx hy; simp

lemma yOneFiveEllObj_universalTate_pair (R : Type) [CommRing R] :
    ∃ g : (yOneFiveEllObj R).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier,
      IsPullback g (yOneFiveEllObj R).curve.structureMap UniversalTate.curveGeom.{0}.structureMap
        (Spec.map (CommRingCat.ofHom (UniversalTate.liftULift.{0}
          (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).isUnit_Δ))) ∧
      (yOneFiveEllObj R).curve.zero ≫ g =
        Spec.map (CommRingCat.ofHom (UniversalTate.liftULift.{0}
          (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).isUnit_Δ)) ≫
          UniversalTate.curveGeom.{0}.zero ∧
      (yOneFivePoint R).left ≫ g =
        Spec.map (CommRingCat.ofHom (UniversalTate.liftULift.{0}
          (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).isUnit_Δ)) ≫
          UniversalTate.pointHom.{0}.left := by
  let W := tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)
  let φ := UniversalTate.liftULift.{0} W.isUnit_Δ
  have hmap : UniversalTate.curveULift.{0}.map φ = W := UniversalTate.map_liftULift W.isUnit_Δ
  let eW := eqToIso (congrArg WeierstrassCurve.projModel hmap.symm)
  obtain ⟨heW_over, heW_zero, heW_pt⟩ := projModel_eqToIso_spec hmap.symm (map_zero φ).symm
    (map_zero φ).symm (equation_tateNormalForm_zero _ _) (UniversalTate.equation_curveULift_zero.map φ)
  let g : W.toEllipticCurveGeom.carrier ⟶ UniversalTate.curveGeom.{0}.carrier :=
    W.toEllipticCurveGeomIso.hom ≫ eW.hom ≫ UniversalTate.curveULift.{0}.projModelBaseChange φ ≫
      (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).inv
  have hg_pb : IsPullback g W.toEllipticCurveGeom.structureMap UniversalTate.curveGeom.{0}.structureMap
      (Spec.map (CommRingCat.ofHom φ)) := by
    refine IsPullback.of_iso (UniversalTate.curveULift.{0}.isPullback_projModelBaseChange φ)
      (eW.symm ≪≫ (toEllipticCurveGeomIso W).symm)
      ((toEllipticCurveGeomIso UniversalTate.curveULift.{0}).symm) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · dsimp only [g]; simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    · simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc, Category.comp_id]
      rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc, ← heW_over,
        Iso.inv_hom_id_assoc]
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, UniversalTate.curveGeom]
      rw [← toEllipticCurveGeomIso_hom_projModelOver UniversalTate.curveULift.{0}, Iso.inv_hom_id_assoc]
    · simp
  have hg_0 : W.toEllipticCurveGeom.zero ≫ g =
      Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero := by
    dsimp only [g]; simp only [← Category.assoc]
    rw [W.zero_toEllipticCurveGeomIso_hom, heW_zero, UniversalTate.curveULift.{0}.projModelZero_projModelBaseChange φ,
      Category.assoc, ← UniversalTate.curveULift.{0}.zero_toEllipticCurveGeomIso_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hg_pt : (geomPointOfAffine W (equation_tateNormalForm_zero _ _)).left ≫ g =
      Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.pointHom.{0}.left := by
    have hpt1 : (geomPointOfAffine W (equation_tateNormalForm_zero _ _)).left ≫ W.toEllipticCurveGeomIso.hom =
        W.projModelAffinePoint (equation_tateNormalForm_zero _ _) := by
      change (W.projModelAffinePoint _ ≫ W.toEllipticCurveGeomIso.inv) ≫ _ = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp only [g]; simp only [← Category.assoc]
    rw [hpt1, heW_pt,
      UniversalTate.curveULift.{0}.projModelAffinePoint_projModelBaseChange φ
        UniversalTate.equation_curveULift_zero,
      Category.assoc, ← UniversalTate.point_def, ← UniversalTate.pointHom_left]
  exact ⟨g, hg_pb, hg_0, hg_pt⟩

lemma yOne_tate_pair (B : Scheme.{0}) :
    ∃ ug : ((EllObj.yOne B 5).base ⟶ UniversalTate.yOne 5) ×
        ((EllObj.yOne B 5).curve.carrier ⟶ UniversalTate.curveGeom.{0}.carrier),
      IsPullback ug.2 (EllObj.yOne B 5).curve.structureMap UniversalTate.curveGeom.{0}.structureMap
        (ug.1 ≫ UniversalTate.yOneι 5) ∧
      (EllObj.yOne B 5).curve.zero ≫ ug.2 =
        (ug.1 ≫ UniversalTate.yOneι 5) ≫ UniversalTate.curveGeom.{0}.zero ∧
      (EllObj.yOnePoint (B := B) (N := 5)).left ≫ ug.2 =
        (ug.1 ≫ UniversalTate.yOneι 5) ≫ UniversalTate.pointHom.{0}.left := by
  have hord := EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := 5))
  obtain ⟨⟨u₅, g₅⟩, hspec, -⟩ := (EllObj.yOne B 5).curve.existsUnique_yOne (by omega) hord.1
    fun k hk0 hk5 ↦ (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hord.2 k hk0 hk5)
  exact ⟨⟨u₅, g₅⟩, hspec⟩

/-- Canonical isomorphism `Y₁(5)_R ≅ Spec R[t, (t⁵(t² + 11t - 1))⁻¹]` over `Spec R` for any
integral domain `R` of characteristic `0` with `5 ∈ Rˣ`. -/
def yOneFiveOverIso (R : Type) [CommRing R] [IsDomain R] [CharZero R] (h5 : IsUnit (5 : R)) :
    Over.mk (EllObj.yOne (Spec (.of R)) 5).structureMap ≅
      Over.mk (yOneFiveEllObj R).structureMap := by
  let B := Spec (.of R)
  let X₅ := EllObj.yOne B 5
  let S₅ := yOneFiveEllObj R
  have h5res : ∀ b : B, ((5 : ℕ) : B.residueField b) ≠ 0 := spec_residueField_ne_zero_of_isUnit h5
  have : IsAffine X₅.base := EllObj.isAffine_yOne_base B 5 h5res
  have : IsIntegral X₅.base := isIntegral_yOne_domain_charZero R (by omega) h5
  let A₅ := Γ(X₅.base, ⊤)
  let K₅ := FractionRing A₅
  let e₅ : X₅.base ≅ Spec A₅ := X₅.base.isoSpec
  let u₅ := (yOne_tate_pair B).choose.1; let g₅ := (yOne_tate_pair B).choose.2
  have hg₅ := (yOne_tate_pair B).choose_spec
  have hg₅_pb := hg₅.1; have hg₅_0 := hg₅.2.1; have hg₅_pt := hg₅.2.2
  let πUT : X₅.base ⟶ Spec (.of (ULift.{0} UniversalTate.Ring)) := u₅ ≫ UniversalTate.yOneι 5
  let φUT : CommRingCat.of (ULift.{0} UniversalTate.Ring) ⟶ A₅ :=
    Classical.choose (Spec.map_surjective (e₅.inv ≫ πUT))
  have hφUT : Spec.map φUT = e₅.inv ≫ πUT :=
    Classical.choose_spec (Spec.map_surjective (e₅.inv ≫ πUT))
  have ha1_eq : φUT.hom UniversalTate.curveULift.a₁ = 1 + φUT.hom UniversalTate.curveULift.a₃ := by
    let φK : ULift.{0} UniversalTate.Ring →+* K₅ := (algebraMap (↥A₅) K₅).comp φUT.hom
    have hK_eq : Spec.map (CommRingCat.ofHom φK) ≫ (UniversalTate.pointHom.{0} ^ 5).left =
        Spec.map (CommRingCat.ofHom φK) ≫ UniversalTate.curveGeom.{0}.zero := by
      have hfac : Spec.map (CommRingCat.ofHom φK) =
          Spec.map (CommRingCat.ofHom (algebraMap (↥A₅) K₅)) ≫ e₅.inv ≫ πUT := by
        rw [show CommRingCat.ofHom φK = φUT ≫ CommRingCat.ofHom (algebraMap (↥A₅) K₅) from rfl,
          Spec.map_comp, hφUT]
      have hpow5 : (EllObj.yOnePoint (B := B) (N := 5) ^ 5).left = X₅.curve.zero :=
        congrArg Over.Hom.left (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := 5)).pow_eq_one
      have h5mul : (EllObj.yOnePoint (B := B) (N := 5) ^ 5).left ≫ g₅ =
          πUT ≫ (UniversalTate.pointHom.{0} ^ 5).left := by
        dsimp only [πUT]
        rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left, Category.assoc,
          EllipticCurveGeom.mulBy_left_comp_of_isPullback hg₅_pb hg₅_0 (↑(5 : ℕ)), ← Category.assoc,
          hg₅_pt, Category.assoc, ← Over.comp_left, EllipticCurveGeom.comp_mulBy, zpow_natCast]
      calc Spec.map (CommRingCat.ofHom φK) ≫ (UniversalTate.pointHom.{0} ^ 5).left
          = (Spec.map (CommRingCat.ofHom (algebraMap (↥A₅) K₅)) ≫ e₅.inv) ≫
              (πUT ≫ (UniversalTate.pointHom.{0} ^ 5).left) := by rw [hfac]; simp only [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom (algebraMap (↥A₅) K₅)) ≫ e₅.inv) ≫
              ((EllObj.yOnePoint (B := B) (N := 5) ^ 5).left ≫ g₅) := by rw [h5mul]
        _ = (Spec.map (CommRingCat.ofHom (algebraMap (↥A₅) K₅)) ≫ e₅.inv) ≫
              (X₅.curve.zero ≫ g₅) := by rw [hpow5]
        _ = Spec.map (CommRingCat.ofHom φK) ≫ UniversalTate.curveGeom.{0}.zero := by
              rw [hg₅_0, hfac]; simp only [Category.assoc]; rfl
    exact IsFractionRing.injective (↥A₅) K₅ <| by
      simpa [φK] using (specMap_comp_pointHom_pow_five_eq_zero_iff φK).mp hK_eq
  let b₅ : ↥A₅ := φUT.hom UniversalTate.curveULift.a₃
  have hb₅_unit : IsUnit (b₅ ^ 5 * (b₅ ^ 2 + 11 * b₅ - 1)) := by
    have hu := (UniversalTate.curveULift.{0}.isUnit_Δ).map φUT.hom
    have hΔ : φUT.hom (UniversalTate.curveULift.{0}.Δ) = (tateNormalForm (1 + b₅) b₅).Δ := by
      rw [← WeierstrassCurve.map_Δ, UniversalTate.map_curveULift, ha1_eq]
    rw [hΔ, yOneFiveDelta_eq] at hu
    exact neg_neg (b₅ ^ 5 * (b₅ ^ 2 + 11 * b₅ - 1)) ▸ hu.neg
  let φR : CommRingCat.of R ⟶ A₅ := Classical.choose (Spec.map_surjective (e₅.inv ≫ X₅.structureMap))
  have hφR : Spec.map φR = e₅.inv ≫ X₅.structureMap :=
    Classical.choose_spec (Spec.map_surjective (e₅.inv ≫ X₅.structureMap))
  let ψ_poly : Polynomial R →+* ↥A₅ := Polynomial.eval₂RingHom φR.hom b₅
  have hpoly_unit : IsUnit (ψ_poly (yOneFivePoly R)) := by
    dsimp [ψ_poly, yOneFivePoly]
    simpa [map_mul, map_pow, map_add, map_sub, map_ofNat, map_one] using hb₅_unit
  let ψ_to : yOneFiveRing R →+* ↥A₅ := IsLocalization.Away.lift (yOneFivePoly R) hpoly_unit
  have hψ_to_R : ∀ r : R, ψ_to (algebraMap R _ r) = φR.hom r := fun r ↦ by
    change ψ_to (algebraMap (Polynomial R) _ (Polynomial.C r)) = _
    rw [IsLocalization.Away.lift_eq]; simp [ψ_poly]
  have hψ_to_t : ψ_to (yOneFiveParam R) = b₅ := by
    change ψ_to (algebraMap (Polynomial R) _ Polynomial.X) = _
    rw [IsLocalization.Away.lift_eq]; simp [ψ_poly]
  let toSpec : X₅.base ⟶ Spec (.of (yOneFiveRing R)) := e₅.hom ≫ Spec.map (CommRingCat.ofHom ψ_to)
  let k_S₅ : S₅ ⟶ X₅ := (EllObj.existsUnique_hom_yOne (B := B) (N := 5) (by omega)
    (isOfNaiveExactOrder_yOneFivePoint R)).choose
  have hk_S₅_raw := (EllObj.existsUnique_hom_yOne (B := B) (N := 5) (by omega)
    (isOfNaiveExactOrder_yOneFivePoint R)).choose_spec.1
  dsimp only at hk_S₅_raw
  have hk_S₅ : EllipticCurveGeom.pointsPullback k_S₅.isPullback k_S₅.zero_total
      (EllObj.yOnePoint (B := B) (N := 5)) = yOneFivePoint R := by
    rw [← yOnePoint_def_eq (by omega),
      ← EllipticCurveGeom.pointsPullback_comp (EllObj.yOneι B 5).isPullback
        (EllObj.yOneι B 5).zero_total k_S₅.isPullback k_S₅.zero_total _]
    exact hk_S₅_raw
  let fromSpec : Spec (.of (yOneFiveRing R)) ⟶ X₅.base := k_S₅.base
  let φ_lift := UniversalTate.liftULift.{0}
    (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).isUnit_Δ
  have hfrom_UT : fromSpec ≫ πUT = Spec.map (CommRingCat.ofHom φ_lift) := by
    obtain ⟨g_UT, hgUT_pb, hgUT_0, hgUT_pt⟩ := yOneFiveEllObj_universalTate_pair R
    have hcomp_pb : IsPullback (k_S₅.total ≫ g₅) S₅.curve.structureMap
        UniversalTate.curveGeom.{0}.structureMap (fromSpec ≫ πUT) := k_S₅.isPullback.paste_horiz hg₅_pb
    have hcomp_0 : S₅.curve.zero ≫ (k_S₅.total ≫ g₅) =
        (fromSpec ≫ πUT) ≫ UniversalTate.curveGeom.{0}.zero := by
      rw [← Category.assoc, k_S₅.zero_total, Category.assoc, hg₅_0, ← Category.assoc]
    have hcomp_pt : (yOneFivePoint R).left ≫ (k_S₅.total ≫ g₅) =
        (fromSpec ≫ πUT) ≫ UniversalTate.pointHom.{0}.left := by
      rw [← Category.assoc, ← hk_S₅, EllipticCurveGeom.pointsPullback_left_comp k_S₅.isPullback k_S₅.zero_total _,
        Category.assoc, hg₅_pt, ← Category.assoc]
    have hord := EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp (isOfNaiveExactOrder_yOneFivePoint R)
    have hmul_ne (k : ℕ) (hk0 : 0 < k) (hk5 : k < 5) (s : S₅.base) :
        ((yOneFivePoint R).left ≫ (S₅.curve.mulBy k).left) s ≠ S₅.curve.zero s := by
      simpa only [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left] using
        (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hord.2 k hk0 hk5) s
    have h1 : ∀ s : S₅.base, (yOneFivePoint R).left s ≠ S₅.curve.zero s := fun s ↦ by
      simpa using (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (hord.2 1 (by omega) (by omega)) s
    have huniq_eq : (fromSpec ≫ πUT, k_S₅.total ≫ g₅) =
        (Spec.map (CommRingCat.ofHom φ_lift), g_UT) :=
      (S₅.curve.existsUnique_tateNormalForm_curveGeom
        (EllipticCurveGeom.left_comp_structureMap (yOneFivePoint R)) h1
        (hmul_ne 2 (by omega) (by omega)) (hmul_ne 3 (by omega) (by omega))).unique
        ⟨hcomp_pb, hcomp_0, hcomp_pt⟩ ⟨hgUT_pb, hgUT_0, hgUT_pt⟩
    exact congrArg Prod.fst huniq_eq
  have hft : fromSpec ≫ toSpec = 𝟙 (Spec (.of (yOneFiveRing R))) := by
    obtain ⟨φ_from, hφ_from⟩ := Spec.map_surjective (fromSpec ≫ e₅.hom)
    have hlink : fromSpec ≫ toSpec = Spec.map (CommRingCat.ofHom (φ_from.hom.comp ψ_to)) := by
      rw [show CommRingCat.ofHom (φ_from.hom.comp ψ_to) = CommRingCat.ofHom ψ_to ≫ φ_from from rfl,
        Spec.map_comp, hφ_from]; exact (Category.assoc _ _ _).symm
    have hSpec : Spec.map (CommRingCat.ofHom (φ_from.hom.comp ψ_to)) = 𝟙 (Spec (.of (yOneFiveRing R))) := by
      rw [show 𝟙 (Spec (.of (yOneFiveRing R))) = Spec.map (CommRingCat.ofHom (RingHom.id (yOneFiveRing R))) from by simp]
      congr 1; apply CommRingCat.hom_ext; apply ringHom_ext_yOneFiveRing
      · intro r
        have hstr : Spec.map (CommRingCat.ofHom (φ_from.hom.comp φR.hom)) =
            Spec.map (CommRingCat.ofHom (algebraMap R (yOneFiveRing R))) := by
          have hcomp : Spec.map (CommRingCat.ofHom (φ_from.hom.comp φR.hom)) =
              (fromSpec ≫ e₅.hom) ≫ e₅.inv ≫ X₅.structureMap := by
            rw [show CommRingCat.ofHom (φ_from.hom.comp φR.hom) = φR ≫ φ_from from rfl, Spec.map_comp, hφ_from, hφR]
          rw [Category.assoc, Iso.hom_inv_id_assoc] at hcomp; exact hcomp.trans k_S₅.base_structureMap
        simpa [RingHom.comp_apply, hψ_to_R] using
          RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hstr)) r
      · have hut : Spec.map (CommRingCat.ofHom (φ_from.hom.comp φUT.hom)) = Spec.map (CommRingCat.ofHom φ_lift) := by
          have hcomp : Spec.map (CommRingCat.ofHom (φ_from.hom.comp φUT.hom)) =
              (fromSpec ≫ e₅.hom) ≫ e₅.inv ≫ πUT := by
            rw [show CommRingCat.ofHom (φ_from.hom.comp φUT.hom) = φUT ≫ φ_from from rfl, Spec.map_comp, hφ_from, hφUT]
          rw [Category.assoc, Iso.hom_inv_id_assoc] at hcomp; exact hcomp.trans hfrom_UT
        simpa [RingHom.comp_apply, hψ_to_t, b₅, φ_lift] using
          RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hut)) UniversalTate.curveULift.a₃
    exact hlink.trans hSpec
  have htoR : toSpec ≫ (yOneFiveEllObj R).structureMap = X₅.structureMap := by
    have hS := congrArg (e₅.hom ≫ ·) (show Spec.map (CommRingCat.ofHom ψ_to) ≫
        (yOneFiveEllObj R).structureMap = Spec.map φR by
      dsimp only [yOneFiveEllObj]; rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (by ext r; exact hψ_to_R r)))
    rw [hφR, Iso.hom_inv_id_assoc] at hS; exact (Category.assoc _ _ _).trans hS
  have htf : toSpec ≫ fromSpec = 𝟙 X₅.base := by
    obtain ⟨g_UT, hgUT_pb, hgUT_0, hgUT_pt⟩ := yOneFiveEllObj_universalTate_pair R
    have hψφ : ψ_to.comp φ_lift = φUT.hom := by
      have hmap := UniversalTate.map_liftULift (tateNormalForm (1 + yOneFiveParam R) (yOneFiveParam R)).isUnit_Δ
      have hφ₁ : φ_lift UniversalTate.curveULift.a₁ = 1 + yOneFiveParam R := by
        simpa only [WeierstrassCurve.map_a₁, tateNormalForm_a₁] using congrArg WeierstrassCurve.a₁ hmap
      have hφ₃ : φ_lift UniversalTate.curveULift.a₃ = yOneFiveParam R := by
        simpa only [WeierstrassCurve.map_a₃, tateNormalForm_a₃] using congrArg WeierstrassCurve.a₃ hmap
      apply UniversalTate.ringHom_ext_uLift
      · rw [RingHom.comp_apply, hφ₁, map_add, map_one, hψ_to_t]; exact ha1_eq.symm
      · rw [RingHom.comp_apply, hφ₃, hψ_to_t]
    have htoUT : toSpec ≫ Spec.map (CommRingCat.ofHom φ_lift) = πUT := by
      have hS := congrArg (e₅.hom ≫ ·) (show Spec.map (CommRingCat.ofHom ψ_to) ≫
          Spec.map (CommRingCat.ofHom φ_lift) = Spec.map φUT by
        rw [← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext hψφ))
      rw [hφUT, Iso.hom_inv_id_assoc] at hS; exact (Category.assoc _ _ _).trans hS
    let g_to : X₅.curve.carrier ⟶ S₅.curve.carrier := hgUT_pb.lift g₅ (X₅.curve.structureMap ≫ toSpec)
      (by rw [hg₅_pb.w, Category.assoc]; exact congrArg (X₅.curve.structureMap ≫ ·) htoUT.symm)
    have hgto_pb : IsPullback g_to X₅.curve.structureMap S₅.curve.structureMap toSpec := by
      refine IsPullback.of_right ?_ (hgUT_pb.lift_snd _ _ _) hgUT_pb
      dsimp only [g_to]; rw [hgUT_pb.lift_fst, htoUT]; exact hg₅_pb
    have hgto_0 : X₅.curve.zero ≫ g_to = toSpec ≫ S₅.curve.zero := by
      refine hgUT_pb.hom_ext ?_ ?_
      · dsimp only [g_to]
        rw [Category.assoc, hgUT_pb.lift_fst, hg₅_0, show u₅ ≫ UniversalTate.yOneι 5 = πUT from rfl,
          ← htoUT, Category.assoc, Category.assoc]
        exact (congrArg (toSpec ≫ ·) hgUT_0).symm
      · dsimp only [g_to, S₅]
        rw [Category.assoc, hgUT_pb.lift_snd, X₅.curve.zero_comp_assoc,
          Category.assoc, (yOneFiveEllObj R).curve.zero_comp, Category.comp_id]
    have hgto_pt : EllipticCurveGeom.pointsPullback hgto_pb hgto_0 (yOneFivePoint R) = EllObj.yOnePoint := by
      refine (EllipticCurveGeom.eq_pointsPullback_iff hgto_pb hgto_0).mpr ?_ |>.symm
      refine hgUT_pb.hom_ext ?_ ?_
      · dsimp only [g_to]
        rw [Category.assoc, hgUT_pb.lift_fst, hg₅_pt, show u₅ ≫ UniversalTate.yOneι 5 = πUT from rfl,
          ← htoUT, Category.assoc, Category.assoc]
        exact (congrArg (toSpec ≫ ·) hgUT_pt).symm
      · dsimp only [g_to, S₅]
        rw [Category.assoc, hgUT_pb.lift_snd,
          EllipticCurveGeom.left_comp_structureMap_assoc (T := X₅.base) EllObj.yOnePoint toSpec,
          Category.assoc,
          EllipticCurveGeom.left_comp_structureMap (T := Spec (.of (yOneFiveRing R))) (yOneFivePoint R)]
        simp
    let k_to : X₅ ⟶ S₅ := ⟨toSpec, htoR, g_to, hgto_pb, hgto_0⟩
    have hkid : k_to ≫ k_S₅ = 𝟙 X₅ := by
      refine (EllObj.existsUnique_hom_yOne (B := B) (N := 5) (by omega)
        EllObj.isOfNaiveExactOrder_yOnePoint).unique ?_ (by rw [Category.id_comp]; exact yOnePoint_def_eq (by omega))
      rw [show (k_to ≫ k_S₅) ≫ EllObj.yOneι B 5 = k_to ≫ k_S₅ ≫ EllObj.yOneι B 5 from Category.assoc _ _ _,
        EllipticCurveGeom.pointsPullback_comp (k_S₅ ≫ EllObj.yOneι B 5).isPullback
          (k_S₅ ≫ EllObj.yOneι B 5).zero_total k_to.isPullback k_to.zero_total _, hk_S₅_raw]
      exact hgto_pt
    exact congrArg EllObj.Hom.base hkid
  exact Over.isoMk ⟨toSpec, fromSpec, htf, hft⟩ htoR

/-- Underlying base scheme isomorphism `Y₁(5)_R ≅ Spec R[t, (t⁵(t² + 11t - 1))⁻¹]`. -/
def yOneFiveIso (R : Type) [CommRing R] [IsDomain R] [CharZero R] (h5 : IsUnit (5 : R)) :
    (EllObj.yOne (Spec (.of R)) 5).base ≅ Spec (.of (yOneFiveRing R)) :=
  (Over.forget (Spec (.of R))).mapIso (yOneFiveOverIso R h5)

@[reassoc (attr := simp)] lemma yOneFiveIso_hom_comp_structureMap (R : Type) [CommRing R]
    [IsDomain R] [CharZero R] (h5 : IsUnit (5 : R)) : (yOneFiveIso R h5).hom ≫
    (yOneFiveEllObj R).structureMap = (EllObj.yOne (Spec (.of R)) 5).structureMap :=
  Over.w (yOneFiveOverIso R h5).hom

@[reassoc (attr := simp)] lemma yOneFiveIso_inv_comp_structureMap (R : Type) [CommRing R]
    [IsDomain R] [CharZero R] (h5 : IsUnit (5 : R)) : (yOneFiveIso R h5).inv ≫
    (EllObj.yOne (Spec (.of R)) 5).structureMap = (yOneFiveEllObj R).structureMap :=
  Over.w (yOneFiveOverIso R h5).inv

end Lib.HilbertModularForms.Geometry.Classical.X1
