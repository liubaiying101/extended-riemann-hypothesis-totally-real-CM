module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Naive

/-!
# Pullback and Base-Change Helpers for `EllObj`

Small reusable helpers for pulling back torsion points on `EllObj` and
constructing the base-change isomorphism `X ≅ Y.baseChangeFunctor.obj (Over.mk k.base)`
from a morphism `k : X ⟶ Y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti
  TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma isOfNaiveExactOrder_pointsPullback_self {S S' : Scheme.{0}}
    {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
    {f : S' ⟶ S} {g : E'.carrier ⟶ E.carrier}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    {N : ℕ} [NeZero N]
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : E.IsOfNaiveExactOrder P N) :
    E'.IsOfNaiveExactOrder (EllipticCurveGeom.pointsPullback hg h0 P) N := by
  have h1 := EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hP
  have hpow : (EllipticCurveGeom.pointsPullback hg h0 P) ^ N = 1 := by
    rw [← (EllipticCurveGeom.pointsPullback hg h0).map_pow, h1.1, map_one]
  refine EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mpr ⟨hpow, fun k hk0 hkN ↦ ?_⟩
  refine (EllipticCurveGeom.isEmpty_equalizer_one_iff _).mpr fun s hs ↦ ?_
  have hzero : (EllipticCurveGeom.pointsPullback hg h0 (P ^ k)).left s = E'.zero s := by
    rwa [(EllipticCurveGeom.pointsPullback hg h0).map_pow]
  have heq : (P ^ k).left (f s) = E.zero (f s) := by
    have hL := congrArg (· s) (EllipticCurveGeom.pointsPullback_left_comp hg h0 (P ^ k))
    have hZ := congrArg (· s) h0
    simp only [Scheme.Hom.comp_apply] at hL hZ
    rw [← hL, hzero, hZ]
  exact ((EllipticCurveGeom.isEmpty_equalizer_one_iff _).mp (h1.2 k hk0 hkN)) (f s) heq

lemma isOfExactOrder_to_naive {S : Scheme.{0}} {E : EllipticCurveGeom S} {N : ℕ}
    [NeZero N] (hN : ∀ s : S, ((N : ℕ) : S.residueField s) ≠ 0)
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hP : E.IsOfExactOrder P N) :
    E.IsOfNaiveExactOrder P N := by
  let φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap) :=
    (zmodMonoidHomEquiv N _).symm ⟨P, hP.pow_eq_one⟩
  have hφ1 : φ (.ofAdd 1) = P := zmodMonoidHomEquiv_symm_apply_ofAdd_one _
  have hfi : E.IsFiberwiseInjective φ :=
    EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective (hφ1.symm ▸ hP) hN
  exact hφ1 ▸ EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp hfi

lemma ellObj_iso_baseChange_of_hom {B : Scheme.{0}} {X Y : EllObj B} (k : X ⟶ Y) :
    ∃ e : X ≅ Y.baseChangeFunctor.obj (Over.mk k.base),
      e.hom ≫ Y.baseChangeFunctorHom (Over.mk k.base) = k ∧ e.hom.base = 𝟙 X.base := by
  let Y' : EllObj B := Y.baseChangeFunctor.obj (Over.mk k.base)
  let hY' : Y' ⟶ Y := Y.baseChangeFunctorHom (Over.mk k.base)
  have hY'b : Y'.base = X.base := EllObj.baseChangeFunctor_obj_base Y (Over.mk k.base)
  let eB : Y'.base ≅ X.base := eqToIso hY'b
  have heB_hom : eB.hom ≫ k.base = k.base := by
    have h_eq : eB.hom = (𝟙 X.base : Y'.base ⟶ X.base) := rfl
    rw [h_eq]; exact Category.id_comp _
  have hY'base : hY'.base = eB.hom ≫ k.base := by
    rw [heB_hom]
    exact EllObj.baseChangeFunctorHom_base (X := Y) (Over.mk k.base)
  have hY'pb : IsPullback hY'.total Y'.curve.structureMap Y.curve.structureMap (eB.hom ≫ k.base) := by
    simpa only [← hY'base] using hY'.isPullback
  have hY'pb_k : IsPullback hY'.total (Y'.curve.structureMap ≫ eB.hom) Y.curve.structureMap k.base := by
    refine IsPullback.of_iso hY'pb (Iso.refl _) (Iso.refl _) eB (Iso.refl _) ?_ ?_ ?_ ?_ <;>
      simp
  let isoC : X.curve.carrier ≅ Y'.curve.carrier :=
    IsPullback.isoIsPullback _ _ k.isPullback hY'pb_k
  have htot : isoC.hom ≫ hY'.total = k.total :=
    IsPullback.isoIsPullback_hom_fst _ _ k.isPullback hY'pb_k
  have hstr' : isoC.hom ≫ Y'.curve.structureMap ≫ eB.hom = X.curve.structureMap :=
    IsPullback.isoIsPullback_hom_snd _ _ k.isPullback hY'pb_k
  have hstr : isoC.hom ≫ Y'.curve.structureMap = X.curve.structureMap ≫ eB.inv := by
    rw [Iso.eq_comp_inv]
    simpa [Category.assoc] using hstr'
  have hinv_str : isoC.inv ≫ X.curve.structureMap = Y'.curve.structureMap ≫ eB.hom := by
    rw [Iso.inv_comp_eq]
    simpa [Category.assoc] using hstr'.symm
  have hpb : IsPullback isoC.hom X.curve.structureMap Y'.curve.structureMap eB.inv := by
    refine IsPullback.of_isLimit' ⟨hstr⟩ ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ isoC.inv) ?_ ?_ ?_
    · intro s; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · intro s
      rw [Category.assoc, hinv_str, ← Category.assoc, s.condition, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    · intro s m hm1 _
      rw [← Category.comp_id m, ← Iso.hom_inv_id isoC, ← Category.assoc, hm1]
  have hzero : X.curve.zero ≫ isoC.hom = eB.inv ≫ Y'.curve.zero := by
    refine hY'pb_k.hom_ext ?_ ?_
    · rw [Category.assoc, htot, k.zero_total, Category.assoc]
      have h2 := hY'.zero_total
      rw [hY'base, Category.assoc] at h2
      rw [h2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · simp only [Category.assoc, hstr', X.curve.zero_comp]
      rw [Y'.curve.zero_comp_assoc, Iso.inv_hom_id]
  have hY'str : eB.inv ≫ Y'.structureMap = X.structureMap := by
    have h2 := hY'.base_structureMap
    rw [hY'base, Category.assoc] at h2
    rw [← h2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, k.base_structureMap]
  let hom : X ⟶ Y' := ⟨eB.inv, hY'str, isoC.hom, hpb, hzero⟩
  have hinv_pb : IsPullback isoC.inv Y'.curve.structureMap X.curve.structureMap eB.hom := by
    refine IsPullback.of_isLimit' ⟨hinv_str⟩ ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ isoC.hom) ?_ ?_ ?_
    · intro s; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · intro s
      rw [Category.assoc, hstr, ← Category.assoc, s.condition, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · intro s m hm1 _
      rw [← Category.comp_id m, ← Iso.inv_hom_id isoC, ← Category.assoc, hm1]
  have hinv_zero : Y'.curve.zero ≫ isoC.inv = eB.hom ≫ X.curve.zero := by
    rw [← cancel_mono isoC.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hzero, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hXstr : eB.hom ≫ X.structureMap = Y'.structureMap := by
    rw [← hY'str, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let inv : Y' ⟶ X := ⟨eB.hom, hXstr, isoC.inv, hinv_pb, hinv_zero⟩
  refine ⟨⟨hom, inv, EllObj.hom_ext (by simp [hom, inv]), EllObj.hom_ext (by simp [hom, inv])⟩,
    EllObj.hom_ext htot, rfl⟩

def baseChangeOverIso {B : Scheme.{0}} (X : EllObj B) (T : Over X.base) :
    Over.mk (X.baseChangeFunctorHom T).base ≅ T :=
  Over.isoMk (eqToIso (EllObj.baseChangeFunctor_obj_base X T)) (by
    have h1 := EllObj.baseChangeFunctorHom_base (X := X) T
    simp only [Over.mk_hom, eqToIso.hom]
    rw [h1]
    exact Category.id_comp T.hom)

lemma baseChangeFunctor_map_comp_hom {B : Scheme.{0}} (X : EllObj B)
    {T₁ T₂ : Over X.base} (g : T₁ ⟶ T₂) :
    X.baseChangeFunctor.map g ≫ X.baseChangeFunctorHom T₂ = X.baseChangeFunctorHom T₁ := by
  apply EllObj.hom_ext
  simp [EllObj.baseChangeFunctorHom_total]
  rfl

lemma pointsPullback_eq_of_hom_eq {B : Scheme.{0}} {X Y : EllObj B} {f₁ f₂ : X ⟶ Y}
    (h : f₁ = f₂) (P : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap) :
    EllipticCurveGeom.pointsPullback f₁.isPullback f₁.zero_total P =
      EllipticCurveGeom.pointsPullback f₂.isPullback f₂.zero_total P := by
  cases h; rfl

lemma baseChangePointsEquiv_pullback_map {B : Scheme.{0}} (X : EllObj B)
    {T₁ T₂ : Over X.base} (g : T₁ ⟶ T₂)
    (R : 𝟙_ (Over (X.baseChangeFunctor.obj T₂).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T₂).curve.structureMap) :
    X.baseChangePointsEquiv T₁
      (EllipticCurveGeom.pointsPullback
        (X.baseChangeFunctor.map g).isPullback
        (X.baseChangeFunctor.map g).zero_total R) =
      g ≫ X.baseChangePointsEquiv T₂ R := by
  have hnat : (X.baseChangeFunctor.map g).total ≫ (X.baseChangeFunctorHom T₂).total =
      (X.baseChangeFunctorHom T₁).total :=
    congrArg EllObj.Hom.total (baseChangeFunctor_map_comp_hom X g)
  have hgb : (X.baseChangeFunctor.map g).base = Over.Hom.left g :=
    EllObj.baseChangeFunctor_map_base X g
  have hL := EllipticCurveGeom.pointsPullback_left_comp
    (X.baseChangeFunctor.map g).isPullback (X.baseChangeFunctor.map g).zero_total R
  ext1
  simp only [Over.comp_left, EllObj.baseChangePointsEquiv_apply_left]
  rw [← hnat, ← Category.assoc, hL, Category.assoc]
  congr 1

lemma residueField_five_ne_zero {B : Scheme.{0}} {M' : ℕ} (h5M : 5 ∣ M')
    (hM' : ∀ b : B, ((M' : ℕ) : B.residueField b) ≠ 0) (b : B) :
    ((5 : ℕ) : B.residueField b) ≠ 0 := by
  intro h5
  apply hM' b
  rcases h5M with ⟨m, rfl⟩
  rw [Nat.cast_mul, h5, zero_mul]

lemma residueField_nat_ne_zero_of_hom {S B : Scheme.{0}} (f : S ⟶ B) {N : ℕ}
    (hN : ∀ b : B, ((N : ℕ) : B.residueField b) ≠ 0) (s : S) :
    ((N : ℕ) : S.residueField s) ≠ 0 := by
  have h1 := hN (f s)
  rw [← map_natCast (f.residueFieldMap s).hom N]
  exact (map_ne_zero_iff _ (f.residueFieldMap s).hom.injective).mpr h1

lemma yOnePoint_def_eq {B : Scheme.{0}} {N : ℕ} [NeZero N] (h4 : 4 ≤ N) :
    EllipticCurveGeom.pointsPullback (EllObj.yOneι B N).isPullback
      (EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) =
      EllObj.yOnePoint (B := B) (N := N) := by
  have h1 := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv (B := B) h4
    (𝟙 (EllObj.yOne B N))
  have h2 := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id (B := B) h4
  rw [h2] at h1
  exact (pointsPullback_eq_of_hom_eq (Category.id_comp _) _).symm.trans h1.symm

end Lib.HilbertModularForms.Geometry.Classical.X1
