module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ForgetDyadic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

lemma includeRight_tensor_injective (K₀ ℂ' R : Type*) [Field K₀] [CommRing ℂ'] [Nontrivial ℂ']
    [Algebra K₀ ℂ'] [CommRing R] [Algebra K₀ R] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := K₀) (A := ℂ') (B := R)) := by
  have h1 : (1 : ℂ') ≠ 0 := one_ne_zero
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K₀ {(1 : ℂ')})
  let e : K₀ ≃ₗ[K₀] Submodule.span K₀ {(1 : ℂ')} :=
    LinearEquiv.toSpanNonzeroSingleton K₀ ℂ' 1 h1
  let pr := Submodule.projectionOnto (Submodule.span K₀ {(1 : ℂ')}) W hW
  let φ : ℂ' →ₗ[K₀] K₀ := e.symm.toLinearMap.comp pr
  have hφ1 : φ (1 : ℂ') = 1 := by
    have hmem : (1 : ℂ') ∈ Submodule.span K₀ {(1 : ℂ')} := Submodule.mem_span_singleton_self 1
    have hp := Submodule.projectionOnto_apply_left hW ⟨1, hmem⟩
    have he1 : e 1 = ⟨1, hmem⟩ := by ext; simp [e]
    change e.symm (pr ((⟨1, hmem⟩ : Submodule.span K₀ {(1 : ℂ')}) : ℂ')) = 1
    rw [hp, ← he1]
    exact e.symm_apply_apply 1
  intro r₁ r₂ hr
  have h := congr_arg ((TensorProduct.lid K₀ R).toLinearMap.comp (TensorProduct.map φ LinearMap.id)) hr
  simpa [φ, hφ1] using h

private lemma isPullback_prod_map_spec {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (Y : Scheme) :
    IsPullback
      (Limits.prod.fst : Spec (.of S) ⨯ Y ⟶ Spec (.of S))
      (Limits.prod.map (Spec.map (CommRingCat.ofHom φ)) (𝟙 Y))
      (Spec.map (CommRingCat.ofHom φ))
      (Limits.prod.fst : Spec (.of R) ⨯ Y ⟶ Spec (.of R)) := by
  refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ (by simp)) ?_
  refine Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ Limits.prod.lift s.fst (s.snd ≫ Limits.prod.snd))
    (fun s ↦ by simp)
    (fun s ↦ by
      apply Limits.prod.hom_ext
      · simpa using Limits.PullbackCone.condition s
      · simp)
    (fun s m hm₁ hm₂ ↦ by
      apply Limits.prod.hom_ext
      · simpa using hm₁
      · simpa using congrArg (· ≫ Limits.prod.snd) hm₂)

lemma natCast_residueField_ne_zero_of_field (F : Type) [Field F] [CharZero F]
    (N : ℕ) [NeZero N] (b : Spec (.of F)) :
    (N : (Spec (.of F)).residueField b) ≠ 0 := by
  let ψ : F →+* (Spec (.of F)).residueField b :=
    CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of F)).inv ≫
      ((Spec (.of F)).fromSpecResidueField b).appTop ≫ (Scheme.ΓSpecIso _).hom)
  have hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← map_natCast ψ N]
  exact ψ.injective.ne_iff' (map_zero ψ) |>.mpr hN

private lemma schemeIso_appTop_injective {X Y : Scheme} (e : X ≅ Y) :
    Function.Injective (CommRingCat.Hom.hom e.hom.appTop) := by
  intro a b hab
  have h' := congrArg (CommRingCat.Hom.hom e.inv.appTop) hab
  simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id] at h'
  simpa using h'

lemma schemeIso_appTop_surjective {X Y : Scheme} (e : X ≅ Y) :
    Function.Surjective (CommRingCat.Hom.hom e.hom.appTop) := by
  intro c
  refine ⟨CommRingCat.Hom.hom e.inv.appTop c, ?_⟩
  simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

lemma baseChangeYOneRingHom_injective {K₀ : Type} [Field K₀] [CharZero K₀]
    (ιK : K₀ →+* ℂ) {N : ℕ} [NeZero N] (hN4 : 4 ≤ N) :
    Function.Injective (baseChangeYOneRingHom ιK hN4) := by
  let _ : Algebra K₀ ℂ := ιK.toAlgebra
  have hNK := natCast_residueField_ne_zero_of_field K₀ N
  have hNC := natCast_residueField_ne_zero_of_field ℂ N
  have _ : IsAffine (EllObj.yOne (Spec (.of K₀)) N).base := EllObj.isAffine_yOne_base _ _ hNK
  have _ : IsAffine (EllObj.yOne (Spec (.of ℂ)) N).base := EllObj.isAffine_yOne_base _ _ hNC
  let eK := yOneBaseIsoProd (Spec (.of K₀)) hN4
  let eℂ := yOneBaseIsoProd (Spec (.of ℂ)) hN4
  let f₀ : (EllObj.yOne (Spec (.of ℂ)) N).base ⟶ (EllObj.yOne (Spec (.of K₀)) N).base :=
    eℂ.inv ≫ Limits.prod.map (Spec.map (CommRingCat.ofHom ιK)) (𝟙 _) ≫ eK.hom
  let bK : K₀ →+* yOneBaseRing K₀ N :=
    CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of K₀)).inv ≫
      (Limits.prod.fst : Spec (.of K₀) ⨯ UniversalTate.yOne N ⟶ Spec (.of K₀)).appTop ≫
      eK.inv.appTop)
  let _ : Algebra K₀ (yOneBaseRing K₀ N) := bK.toAlgebra
  have hpb0 := isPullback_prod_map_spec ιK (UniversalTate.yOne N)
  let gℂ : (EllObj.yOne (Spec (.of ℂ)) N).base ⟶ Spec (.of ℂ) := eℂ.inv ≫ Limits.prod.fst
  let gK : (EllObj.yOne (Spec (.of K₀)) N).base ⟶ Spec (.of K₀) := eK.inv ≫ Limits.prod.fst
  have hpb : IsPullback gℂ f₀ (Spec.map (CommRingCat.ofHom ιK)) gK :=
    IsPullback.of_iso hpb0 eℂ (Iso.refl _) eK (Iso.refl _)
      (by simp [gℂ]) (by simp [f₀]) (by simp) (by simp [gK])
  let X_K := (EllObj.yOne (Spec (.of K₀)) N).base
  have hgK : gK = X_K.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom bK) := by
    have hcomp : CommRingCat.ofHom bK = (Scheme.ΓSpecIso (.of K₀)).inv ≫ gK.appTop := by
      apply CommRingCat.hom_ext; ext x; rfl
    rw [hcomp]
    simp only [Scheme.isoSpec, asIso_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← SpecMap_ΓSpecIso_hom]
    simp
  have hpb' : IsPullback gℂ (f₀ ≫ X_K.isoSpec.hom) (Spec.map (CommRingCat.ofHom ιK))
      (Spec.map (CommRingCat.ofHom bK)) :=
    IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) X_K.isoSpec (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa using hgK)
  let iso := hpb'.isoPullback ≪≫ pullbackSpecIso K₀ ℂ (yOneBaseRing K₀ N)
  let incHom := CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K₀)
    (A := ℂ) (B := yOneBaseRing K₀ N)).toRingHom
  have hiso : f₀ ≫ X_K.isoSpec.hom = iso.hom ≫ Spec.map incHom := by
    have hpb_snd : (pullbackSpecIso K₀ ℂ (yOneBaseRing K₀ N)).hom ≫ Spec.map incHom =
        Limits.pullback.snd _ _ := by
      rw [← Iso.eq_inv_comp]; dsimp [pullbackSpecIso]; rw [Limits.limit.isoLimitCone_inv_π]
      dsimp [CommRingCat.pushoutCocone]; congr 1
    exact hpb'.isoPullback_hom_snd.symm.trans
      ((congrArg (hpb'.isoPullback.hom ≫ ·) hpb_snd.symm).trans (Category.assoc _ _ _).symm)
  have happ : CommRingCat.Hom.hom f₀.appTop = baseChangeYOneRingHom ιK hN4 := rfl
  rw [← happ]
  have hinj_inc := includeRight_tensor_injective K₀ ℂ (yOneBaseRing K₀ N)
  have hinj_spec : Function.Injective (CommRingCat.Hom.hom (Spec.map incHom).appTop) := by
    intro a b hab
    have hnat := Scheme.ΓSpecIso_inv_naturality incHom
    have ha := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2 a
    have hb := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2 b
    rw [← ha.choose_spec, ← hb.choose_spec] at hab ⊢
    change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map incHom).appTop) ha.choose =
      ((Scheme.ΓSpecIso _).inv ≫ (Spec.map incHom).appTop) hb.choose at hab
    rw [← hnat] at hab
    change (Scheme.ΓSpecIso _).inv (incHom ha.choose) =
      (Scheme.ΓSpecIso _).inv (incHom hb.choose) at hab
    rw [hinj_inc ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1 hab)]
  have hinj_comp : Function.Injective (CommRingCat.Hom.hom ((f₀ ≫ X_K.isoSpec.hom).appTop)) := by
    rw [hiso, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp]
    exact (schemeIso_appTop_injective iso).comp hinj_spec
  intro a b hab
  have hpre (x : yOneBaseRing K₀ N) : CommRingCat.Hom.hom X_K.isoSpec.hom.appTop
      (CommRingCat.Hom.hom X_K.isoSpec.inv.appTop x) = x := by
    simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
  have hinv_eq : CommRingCat.Hom.hom X_K.isoSpec.inv.appTop a =
      CommRingCat.Hom.hom X_K.isoSpec.inv.appTop b := by
    apply hinj_comp
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      hpre]
    exact hab
  rw [← hpre a, ← hpre b, hinv_eq]

end Lib.HilbertModularForms.Geometry.Classical.X1
