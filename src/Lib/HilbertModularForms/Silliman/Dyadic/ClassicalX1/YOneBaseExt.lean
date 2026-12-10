module

public import Lib.HilbertModularForms.Geometry.Classical.X1.AnalyticAlgebraicYOne
public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneBaseIso
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.YOneRingExt
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

def yOneTateHom (R : Type) [CommRing R] {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    WeierstrassCurve.UniversalTate.Ring →+* yOneBaseRing R N :=
  ((CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of R)) hN4).inv.appTop).comp
    ((CommRingCat.Hom.hom (Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop).comp
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of TateRing)).inv))).comp
    tateRingEquiv.toRingHom

lemma yOneBaseRing_ringHom_ext {K₀ : Type} [Field K₀] [CharZero K₀] {N : ℕ} [NeZero N]
    (hN4 : 4 ≤ N) {F : Type} [CommRing F] {φ₁ φ₂ : yOneBaseRing K₀ N →+* F}
    (hK : ∀ r : K₀, φ₁ (baseToYOneRingHom K₀ N r) = φ₂ (baseToYOneRingHom K₀ N r))
    (hA : φ₁ (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))) =
      φ₂ (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0))))
    (hB : φ₁ (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1))) =
      φ₂ (yOneTateHom K₀ hN4 (algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1)))) :
    φ₁ = φ₂ := by
  have htate : φ₁.comp (yOneTateHom K₀ hN4) = φ₂.comp (yOneTateHom K₀ hN4) :=
    WeierstrassCurve.UniversalTate.Ring.ringHom_ext hA hB
  let ιProd : Spec (.of K₀) ⨯ UniversalTate.yOne N ⟶
      Spec (.of K₀) ⨯ Spec (.of (ULift.{0, 0} WeierstrassCurve.UniversalTate.Ring)) :=
    Limits.prod.map (𝟙 (Spec (.of K₀))) (UniversalTate.yOneι N)
  have hNK := natCast_residueField_ne_zero_of_field K₀ N
  have _ : IsClosedImmersion ιProd := isClosedImmersion_prod_map_yOneι (Spec (.of K₀)) hN4 hNK
  have _ : IsAffine (EllObj.yOne (Spec (.of K₀)) N).base := EllObj.isAffine_yOne_base _ _ hNK
  have _ : IsAffine (Spec (.of K₀) ⨯ UniversalTate.yOne N) :=
    IsAffine.of_isIso (yOneBaseIsoProd (Spec (.of K₀)) hN4).hom
  let isoT : Spec (.of K₀) ⨯ Spec (.of (ULift.{0, 0} WeierstrassCurve.UniversalTate.Ring)) ≅
      Spec (.of (K₀ ⊗[ℤ] TateRing)) :=
    Limits.prod.mapIso (Iso.refl _) tateULiftIso ≪≫ prodSpecIso K₀ TateRing
  have _ : IsAffine (Spec (.of K₀) ⨯ Spec (.of (ULift.{0, 0} WeierstrassCurve.UniversalTate.Ring))) :=
    IsAffine.of_isIso isoT.hom
  have hsurj : Function.Surjective (CommRingCat.Hom.hom ιProd.appTop) :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine ιProd).2
  let eProd := CommRingCat.Hom.hom (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop
  have hcomp_surj : Function.Surjective (eProd.comp (CommRingCat.Hom.hom ιProd.appTop)) :=
    (schemeIso_appTop_surjective (yOneBaseIsoProd (Spec (.of K₀)) hN4).symm).comp hsurj
  let incL := CommRingCat.ofHom (algebraMap K₀ (K₀ ⊗[ℤ] TateRing))
  let incR := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := K₀) (B := TateRing)).toRingHom
  have h_fst_tate : isoT.hom ≫ Spec.map incL = Limits.prod.fst := by
    dsimp [isoT]; rw [Category.assoc]
    have hp1 : (prodSpecIso K₀ TateRing).hom ≫ Spec.map incL = Limits.prod.fst := by
      dsimp [prodSpecIso]; rw [Category.assoc]
      have hpb_fst : (pullbackSpecIso ℤ K₀ TateRing).hom ≫ Spec.map incL = Limits.pullback.fst _ _ := by
        rw [← Iso.eq_inv_comp]; dsimp [pullbackSpecIso]; rw [Limits.limit.isoLimitCone_inv_π]; rfl
      rw [hpb_fst]; simp
    rw [hp1]; simp
  have h_snd_tate : isoT.hom ≫ Spec.map incR = Limits.prod.snd ≫ tateULiftIso.hom := by
    dsimp [isoT]; rw [Category.assoc]
    have hp2 : (prodSpecIso K₀ TateRing).hom ≫ Spec.map incR = Limits.prod.snd := by
      dsimp [prodSpecIso]; rw [Category.assoc]
      have hpb_snd : (pullbackSpecIso ℤ K₀ TateRing).hom ≫ Spec.map incR = Limits.pullback.snd _ _ := by
        rw [← Iso.eq_inv_comp]; dsimp [pullbackSpecIso]; rw [Limits.limit.isoLimitCone_inv_π]; rfl
      rw [hpb_snd]; simp
    rw [hp2]; simp
  let isoΓ_hom := CommRingCat.Hom.hom ((Scheme.ΓSpecIso _).inv ≫ isoT.hom.appTop)
  have hisoΓ_surj : Function.Surjective isoΓ_hom := fun c ↦ by
    obtain ⟨d, hd⟩ := schemeIso_appTop_surjective isoT c
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2 d
    exact ⟨a, by simp [isoΓ_hom, ha, hd]⟩
  ext y
  obtain ⟨z, rfl⟩ := hcomp_surj y
  obtain ⟨t, rfl⟩ := hisoΓ_surj z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    change φ₁ (eProd (ιProd.appTop (isoΓ_hom (x + y)))) =
      φ₂ (eProd (ιProd.appTop (isoΓ_hom (x + y))))
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul r x =>
    have htmul : r ⊗ₜ[ℤ] x = (r ⊗ₜ[ℤ] (1 : TateRing)) * ((1 : K₀) ⊗ₜ[ℤ] x) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [htmul, map_mul, map_mul, map_mul, map_mul]
    congr 1
    · have h1 : isoΓ_hom (r ⊗ₜ[ℤ] 1) =
          CommRingCat.Hom.hom (Limits.prod.fst : Spec (.of K₀) ⨯
            Spec (.of (ULift.{0, 0} WeierstrassCurve.UniversalTate.Ring)) ⟶ Spec (.of K₀)).appTop
            ((Scheme.ΓSpecIso (.of K₀)).inv r) := by
        change CommRingCat.Hom.hom ((Scheme.ΓSpecIso _).inv ≫ isoT.hom.appTop) (incL r) = _
        rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_inv_naturality_assoc incL,
          ← Scheme.Hom.comp_appTop, h_fst_tate]
        rfl
      rw [h1]
      have hstr : (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫
          (Limits.prod.fst : Spec (.of K₀) ⨯ UniversalTate.yOne N ⟶ Spec (.of K₀)) =
          (EllObj.yOne (Spec (.of K₀)) N).structureMap :=
        ((yOneObjIsoProd (Spec (.of K₀)) hN4).inv).base_structureMap
      have hleft : eProd (CommRingCat.Hom.hom ιProd.appTop
          (CommRingCat.Hom.hom (Limits.prod.fst : Spec (.of K₀) ⨯
            Spec (.of (ULift.{0, 0} WeierstrassCurve.UniversalTate.Ring)) ⟶ Spec (.of K₀)).appTop
            ((Scheme.ΓSpecIso (.of K₀)).inv r))) =
          baseToYOneRingHom K₀ N r := by
        have hc : ((yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫ ιProd) ≫
            (Limits.prod.fst : Spec (.of K₀) ⨯
              Spec (.of (ULift.{0, 0} WeierstrassCurve.UniversalTate.Ring)) ⟶ Spec (.of K₀)) =
            (EllObj.yOne (Spec (.of K₀)) N).structureMap := by
          simp [ιProd, hstr]
        dsimp [eProd, baseToYOneRingHom]
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hc]
      change φ₁ (eProd _) = φ₂ (eProd _)
      rw [hleft, hK r]
    · have h1 : isoΓ_hom ((1 : K₀) ⊗ₜ[ℤ] x) =
          CommRingCat.Hom.hom (Limits.prod.snd ≫ tateULiftIso.hom).appTop
            ((Scheme.ΓSpecIso (.of TateRing)).inv x) := by
        change CommRingCat.Hom.hom ((Scheme.ΓSpecIso _).inv ≫ isoT.hom.appTop) (incR x) = _
        rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_inv_naturality_assoc incR,
          ← Scheme.Hom.comp_appTop, h_snd_tate]
        rfl
      rw [h1]
      have hc : ((yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫ ιProd) ≫
          (Limits.prod.snd ≫ tateULiftIso.hom) =
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv ≫
            Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom := by
        simp [ιProd]
      have happ_eq : (Limits.prod.snd ≫ tateULiftIso.hom).appTop ≫ ιProd.appTop ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop =
          (Limits.prod.snd ≫ UniversalTate.yOneι N ≫ tateULiftIso.hom).appTop ≫
          (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop := by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hc, Scheme.Hom.comp_appTop]
      have hright : eProd (CommRingCat.Hom.hom ιProd.appTop
          (CommRingCat.Hom.hom (Limits.prod.snd ≫ tateULiftIso.hom).appTop
            ((Scheme.ΓSpecIso (.of TateRing)).inv x))) =
          yOneTateHom K₀ hN4 (tateRingEquiv.symm x) := by
        change CommRingCat.Hom.hom ((Limits.prod.snd ≫ tateULiftIso.hom).appTop ≫
            ιProd.appTop ≫ (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop)
            ((Scheme.ΓSpecIso (.of TateRing)).inv x) =
          CommRingCat.Hom.hom ((Limits.prod.snd ≫ UniversalTate.yOneι N ≫
              tateULiftIso.hom).appTop ≫ (yOneBaseIsoProd (Spec (.of K₀)) hN4).inv.appTop)
            ((Scheme.ΓSpecIso (.of TateRing)).inv (tateRingEquiv (tateRingEquiv.symm x)))
        rw [tateRingEquiv.apply_symm_apply, happ_eq]
      change φ₁ (eProd _) = φ₂ (eProd _)
      rw [hright]
      exact RingHom.congr_fun htate (tateRingEquiv.symm x)

end Lib.HilbertModularForms.Geometry.Classical.X1
