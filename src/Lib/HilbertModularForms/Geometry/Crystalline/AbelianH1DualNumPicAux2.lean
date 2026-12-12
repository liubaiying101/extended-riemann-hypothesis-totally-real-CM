module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux1
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Dual Number Deformation Picard Kernel Helpers (2/6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section Geometry

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

lemma appLE_scale_comp_dualNumberToSections (c : K) (U : X.Opens)
    (hU_le : dualNumberDeformationProj K X ⁻¹ᵁ U ≤
      dualNumberDeformationScale K X c ⁻¹ᵁ (dualNumberDeformationProj K X ⁻¹ᵁ U)) :
    ((dualNumberDeformationScale K X c).appLE (dualNumberDeformationProj K X ⁻¹ᵁ U)
        (dualNumberDeformationProj K X ⁻¹ᵁ U) hU_le).hom.comp (dualNumberToSections K X U) =
      (dualNumberToSections K X U).comp (dualNumberScale Γ(X, U)
        (((X.baseRingToStructurePresheaf K).app (op U)).hom c)).toRingHom := by
  let _ := dualNumberOver K X
  refine dualNumber_ringHom_ext (fun a ↦ ?_) ?_
  · simp only [RingHom.comp_apply, dualNumberToSections_inl, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, dualNumberScale_inl]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
      ← Scheme.Hom.appLE_eq_app (dualNumberDeformationProj K X) (U := U),
      Scheme.Hom.appLE_comp_appLE]
    exact ConcreteCategory.congr_hom
      (Scheme.Hom.congr_appLE _ (dualNumberDeformationScale_proj K X c) U _ _ le_rfl) a
  · simp only [RingHom.comp_apply, dualNumberToSections_eps, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, dualNumberScale_eps]
    have happ := app_baseRing_of_comp_specMap (dualNumberDeformationScale K X c)
      (dualNumberScale K c).toRingHom (dualNumberDeformationScale_over K X c)
      (dualNumberDeformationProj K X ⁻¹ᵁ U) ε
    change ((dualNumberDeformationScheme K X).presheaf.map (homOfLE hU_le).op).hom
      (((dualNumberDeformationScale K X c).app _).hom _) = _
    rw [happ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dualNumberScale_eps]
    have hnat := ConcreteCategory.congr_hom
      (((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε]).naturality
        (homOfLE hU_le).op) (c • ε)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, CommRingCat.hom_comp,
      CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] at hnat
    change ((dualNumberDeformationScheme K X).presheaf.map (homOfLE hU_le).op).hom
      (((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app _).hom (c • ε)) = _
    rw [← hnat, show (c • ε : K[ε]) = algebraMap K K[ε] c * ε from by
        rw [Algebra.smul_def, algebraMap_eq_inl, inl_mul_eq_smul],
      show (((X.baseRingToStructurePresheaf K).app (op U)).hom c • ε : (Γ(X, U))[ε]) =
        inl (((X.baseRingToStructurePresheaf K).app (op U)).hom c) * ε from by
          rw [← inr_eq_smul_eps]; ext <;> simp,
      map_mul, map_mul, dualNumberToSections_inl, dualNumberToSections_eps]
    congr 1
    have H := IsPullback.of_hasPullback (Over.mk (X ↘ Spec (.of K))).hom
      (Spec.map (CommRingCat.ofHom (algebraMap K K[ε])))
    exact (app_baseRing_of_comp_specMap (dualNumberDeformationProj K X)
      (algebraMap K K[ε]) H.w U c).symm

lemma bijective_dualNumberToSections {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (dualNumberToSections K X U) := by
  let _ := dualNumberOver K X; let π := dualNumberDeformationProj K X
  have H := IsPullback.of_hasPullback (Over.mk (X ↘ Spec (.of K))).hom
    (Spec.map (CommRingCat.ofHom (algebraMap K K[ε])))
  let _ : Algebra K Γ(X, U) := ((X.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let _ : Algebra K[ε] Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) :=
    ((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app (op (π ⁻¹ᵁ U))).hom.toAlgebra
  let _ : Algebra Γ(X, U) Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  let _ : Algebra K Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) :=
    ((π.app U).hom.comp (algebraMap K Γ(X, U))).toAlgebra
  have : IsScalarTower K Γ(X, U) Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower K K[ε] Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app π U H.toCommSq
  have : Algebra.IsPushout K K[ε] Γ(X, U) Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hU
  let e : (Γ(X, U))[ε] ≃ₐ[K] Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U) :=
    (dualNumberAlgebraTensorAlgEquiv K K Γ(X, U)).symm.trans ((Algebra.TensorProduct.comm K Γ(X, U) K[ε]).trans
      ((Algebra.IsPushout.equiv K K[ε] Γ(X, U) Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U)).restrictScalars K))
  suffices h : dualNumberToSections K X U = e.toRingHom by rw [h]; exact e.bijective
  refine dualNumber_ringHom_ext (fun a ↦ ?_) ?_
  · rw [dualNumberToSections_inl]
    have ha : (dualNumberAlgebraTensorAlgEquiv K K Γ(X, U)).symm (inl a) = a ⊗ₜ 1 :=
      (dualNumberAlgebraTensorAlgEquiv K K Γ(X, U)).injective (by simp [dualNumberAlgebraTensorAlgEquiv_tmul_one])
    change (algebraMap Γ(X, U) Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U)) a =
      Algebra.IsPushout.equiv K K[ε] Γ(X, U) _ (Algebra.TensorProduct.comm K Γ(X, U) K[ε]
        ((dualNumberAlgebraTensorAlgEquiv K K Γ(X, U)).symm (inl a)))
    rw [ha, Algebra.TensorProduct.comm_tmul, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  · rw [dualNumberToSections_eps]
    change (algebraMap K[ε] Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U)) ε =
      Algebra.IsPushout.equiv K K[ε] Γ(X, U) _ (Algebra.TensorProduct.comm K Γ(X, U) K[ε]
        ((dualNumberAlgebraTensorAlgEquiv K K Γ(X, U)).symm ε))
    rw [dualNumberAlgebraTensorAlgEquiv_symm_eps, Algebra.TensorProduct.comm_tmul,
      Algebra.IsPushout.equiv_tmul, map_one, mul_one]

end Geometry

section CechFrames

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

lemma isIso_homOfLE_of_eq {Z : Scheme.{u}} {U V : Z.Opens} (h : U = V) :
    IsIso (homOfLE h.le) := ⟨⟨homOfLE h.ge, rfl, rfl⟩⟩

def frameSection {Z : Scheme.{u}} (M : Z.Modules) {V : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) : Γ(M, V) :=
  letI : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  (inv (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op))
    ((M.restrictAppIso V.ι ⊤).hom (u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))))

lemma restrictAppIso_inv_frameSection {Z : Scheme.{u}} (M : Z.Modules) {V : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) :
    letI : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
    (M.restrictAppIso V.ι ⊤).inv
        (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u)) =
      u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤)) := by
  have : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  dsimp only [frameSection]
  rw [← ConcreteCategory.comp_apply (inv (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op))
      (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op), IsIso.inv_hom_id]
  exact Iso.hom_inv_id_apply (M.restrictAppIso V.ι ⊤) _

def unitSmulIso {Z : Scheme.{u}} (V : Z.Opens) (r : Γ(Z, V)ˣ) :
    SheafOfModules.unit V.toScheme.ringCatSheaf ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
  letI : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  let f (a : Γ(Z, V)) : Γ(V.toScheme, ⊤) :=
    (V.ι.appIso ⊤).hom (Z.presheaf.map (homOfLE (V.ι_image_le ⊤)).op a)
  let ψ : 𝟙_ V.toScheme.Modules ≅ 𝟙_ V.toScheme.Modules :=
    { hom := Scheme.Modules.globalSectionsSmul (𝟙_ V.toScheme.Modules) (f r)
      inv := Scheme.Modules.globalSectionsSmul (𝟙_ V.toScheme.Modules) (f (r⁻¹ : Γ(Z, V)ˣ))
      hom_inv_id := by
        have h1 : f (r⁻¹ : Γ(Z, V)ˣ) * f r = 1 := by simp only [f, ← map_mul, Units.inv_mul, map_one]
        have ha (x : Γ(V.toScheme, ⊤)) : Scheme.Modules.globalSectionsSmul (𝟙_ V.toScheme.Modules) x =
            (Scheme.Modules.globalSectionsAction (𝟙_ V.toScheme.Modules) x).asHom :=
          (congrArg CategoryTheory.End.asHom
            (Scheme.Modules.globalSectionsAction_apply (M := 𝟙_ V.toScheme.Modules) x)).symm
        rw [ha, ha]
        exact congrArg CategoryTheory.End.asHom
          ((map_mul (Scheme.Modules.globalSectionsAction (𝟙_ V.toScheme.Modules))
            (f (r⁻¹ : Γ(Z, V)ˣ)) (f r)).symm.trans (by rw [h1, map_one]; rfl))
      inv_hom_id := by
        have h1 : f r * f (r⁻¹ : Γ(Z, V)ˣ) = 1 := by simp only [f, ← map_mul, Units.mul_inv, map_one]
        have ha (x : Γ(V.toScheme, ⊤)) : Scheme.Modules.globalSectionsSmul (𝟙_ V.toScheme.Modules) x =
            (Scheme.Modules.globalSectionsAction (𝟙_ V.toScheme.Modules) x).asHom :=
          (congrArg CategoryTheory.End.asHom
            (Scheme.Modules.globalSectionsAction_apply (M := 𝟙_ V.toScheme.Modules) x)).symm
        rw [ha, ha]
        exact congrArg CategoryTheory.End.asHom
          ((map_mul (Scheme.Modules.globalSectionsAction (𝟙_ V.toScheme.Modules))
            (f r) (f (r⁻¹ : Γ(Z, V)ˣ))).symm.trans (by rw [h1, map_one]; rfl)) }
  ψ

lemma frameSection_unitSmulIso {Z : Scheme.{u}} (M : Z.Modules) {V : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) (r : Γ(Z, V)ˣ) :
    frameSection M (unitSmulIso V r ≪≫ u) = (r : Γ(Z, V)) • frameSection M u := by
  have : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  let f (a : Γ(Z, V)) : Γ(V.toScheme, ⊤) :=
    (V.ι.appIso ⊤).hom (Z.presheaf.map (homOfLE (V.ι_image_le ⊤)).op a)
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op)).injective
  apply (ConcreteCategory.bijective_of_isIso (M.restrictAppIso V.ι ⊤).inv).injective
  rw [M.map_smul, Scheme.Modules.smul_restrictAppIso_inv_apply, restrictAppIso_inv_frameSection,
    restrictAppIso_inv_frameSection]
  let φ : (𝟙_ V.toScheme.Modules) ⟶ (M.restrict V.ι : V.toScheme.Modules) := u.hom
  have hψ1 : (unitSmulIso V r).hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤)) =
      (f r) • (1 : Γ(V.toScheme, ⊤)) := by
    have h1 : V.toScheme.presheaf.map (TopologicalSpace.Opens.leTop ⊤).op (f r) = f r := by
      rw [Subsingleton.elim (TopologicalSpace.Opens.leTop ⊤) (𝟙 ⊤)]
      simp; rfl
    have hs := ConcreteCategory.congr_hom
      (Scheme.Modules.globalSectionsSmul_app (𝟙_ V.toScheme.Modules) (f r) ⊤)
      ((1 : Γ(V.toScheme, ⊤)) : Γ(𝟙_ V.toScheme.Modules, ⊤))
    rw [h1] at hs
    exact hs.trans (Scheme.Modules.smul_apply _ _)
  have hL : (unitSmulIso V r ≪≫ u).hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤)) =
      (f r) • (u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) := by
    change φ.app ⊤ ((unitSmulIso V r).hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) = _
    rw [hψ1]
    exact φ.app_smul (U := ⊤) _ _
  erw [hL]
  rfl

lemma bijective_smul_frameSection {Z : Scheme.{u}} (M : Z.Modules) {V W : Z.Opens}
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) (i : W ⟶ V) :
    Function.Bijective fun r : Γ(Z, W) ↦ r • M.presheaf.map i.op (frameSection M u) := by
  let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ W
  let φ : (𝟙_ V.toScheme.Modules) ⟶ (M.restrict V.ι : V.toScheme.Modules) := u.hom
  have : IsIso φ := u.isIso_hom
  have hW'_eq : V.ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr i.le]
  have : IsIso (homOfLE hW'_eq.le) := isIso_homOfLE_of_eq hW'_eq
  have : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  have hu_one : (M.restrictAppIso V.ι W').inv
      (M.presheaf.map (homOfLE hW'_eq.le).op (M.presheaf.map i.op (frameSection M u))) =
      φ.app W' (1 : Γ(V.toScheme, W')) := by
    have hnat : (M.restrictAppIso V.ι W').inv
          (M.presheaf.map (V.ι.opensFunctor.map (homOfLE (le_top : W' ≤ ⊤))).op
            (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u))) =
        (M.restrict V.ι).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
          ((M.restrictAppIso V.ι ⊤).inv
            (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u))) := rfl
    have hmap : M.presheaf.map (homOfLE hW'_eq.le).op (M.presheaf.map i.op (frameSection M u)) =
        M.presheaf.map (V.ι.opensFunctor.map (homOfLE (le_top : W' ≤ ⊤))).op
          (M.presheaf.map (homOfLE (V.ι_image_le ⊤)).op (frameSection M u)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hmap, hnat, restrictAppIso_inv_frameSection]
    have hnat_u := (φ.mapPresheaf.naturality_apply (homOfLE (le_top : W' ≤ ⊤)).op
      (1 : Γ(V.toScheme, ⊤))).symm
    change (M.restrict V.ι).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
        (φ.app ⊤ (1 : Γ(V.toScheme, ⊤))) =
      φ.app W' ((V.toScheme.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op) 1) at hnat_u
    rwa [map_one] at hnat_u
  have hbij_u : Function.Bijective fun r : Γ(V.toScheme, W') ↦
      r • φ.app W' (1 : Γ(V.toScheme, W')) := by
    have hfun : (fun r : Γ(V.toScheme, W') ↦ r • φ.app W' (1 : Γ(V.toScheme, W'))) =
        φ.app W' := funext fun r ↦ by
      have hs := φ.app_smul (U := W') r (1 : Γ(V.toScheme, W'))
      erw [smul_eq_mul, mul_one] at hs; exact hs.symm
    rw [hfun]
    exact ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor W').map φ)
  have hcomp : (fun r : Γ(V.toScheme, W') ↦ r • u.hom.val.app (op W') (1 : Γ(V.toScheme, W'))) ∘
        (V.ι.appIso W').hom ∘ (Z.presheaf.map (homOfLE hW'_eq.le).op).hom =
      (M.restrictAppIso V.ι W').inv ∘ M.presheaf.map (homOfLE hW'_eq.le).op ∘
        fun r : Γ(Z, W) ↦ r • M.presheaf.map i.op (frameSection M u) := funext fun r ↦ by
    dsimp only [Function.comp_apply]
    rw [M.map_smul, Scheme.Modules.smul_restrictAppIso_inv_apply, hu_one]
    rfl
  have hlhs : Function.Bijective ((M.restrictAppIso V.ι W').inv ∘
      M.presheaf.map (homOfLE hW'_eq.le).op ∘
      fun r : Γ(Z, W) ↦ r • M.presheaf.map i.op (frameSection M u)) := by
    rw [← hcomp]
    exact hbij_u.comp ((ConcreteCategory.bijective_of_isIso (V.ι.appIso W').hom).comp
      (ConcreteCategory.bijective_of_isIso _))
  exact Function.Bijective.of_comp_left
    (Function.Bijective.of_comp_left hlhs (ConcreteCategory.bijective_of_isIso _).injective)
    (ConcreteCategory.bijective_of_isIso _).injective

def pullbackUnitIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) (M : Z.Modules)
    {V : Z.Opens} {W : Y.Opens} (hW : W ≤ g ⁻¹ᵁ V)
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) :
    SheafOfModules.unit W.toScheme.ringCatSheaf ≅ ((Scheme.Modules.pullback g).obj M).restrict W.ι :=
  (Scheme.Modules.pullbackObjUnitIso (g.resLE V W hW)).symm ≪≫
    (Scheme.Modules.pullback (g.resLE V W hW)).mapIso u ≪≫
    ((Scheme.Modules.restrictPullbackIso g V W hW).app M).symm

lemma pullbackSectionsLE_frameSection {Y Z : Scheme.{u}} (g : Y ⟶ Z) (M : Z.Modules)
    {V : Z.Opens} {W : Y.Opens} (hW : W ≤ g ⁻¹ᵁ V)
    (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) :
    g.pullbackSectionsLE M V W hW (frameSection M u) =
      frameSection ((Scheme.Modules.pullback g).obj M) (pullbackUnitIso g M hW u) := by
  let N := (Scheme.Modules.pullback g).obj M
  have : IsIso (homOfLE (W.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : W.ι ''ᵁ ⊤ = W)
  have : IsIso (homOfLE (V.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : V.ι ''ᵁ ⊤ = V)
  apply (ConcreteCategory.bijective_of_isIso (N.presheaf.map (homOfLE (W.ι_image_le ⊤)).op)).injective
  apply (ConcreteCategory.bijective_of_isIso (N.restrictAppIso W.ι ⊤).inv).injective
  rw [restrictAppIso_inv_frameSection]
  apply (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.sectionsFunctor (⊤ : W.toScheme.Opens)).map
      ((Scheme.Modules.restrictPullbackIso g V W hW).app M).hom)).injective
  have hrhs : ((Scheme.Modules.sectionsFunctor (⊤ : W.toScheme.Opens)).map
        ((Scheme.Modules.restrictPullbackIso g V W hW).app M).hom)
        ((pullbackUnitIso g M hW u).hom.val.app (op ⊤) (1 : Γ(W.toScheme, ⊤))) =
      (g.resLE V W hW).pullbackSectionsLE (M.restrict V.ι) ⊤ ⊤ (by simp)
        (u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤))) := by
    have hid := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤)
        (((Scheme.Modules.restrictPullbackIso g V W hW).app M).inv_hom_id))
      (((Scheme.Modules.pullback (g.resLE V W hW)).map u.hom).app ⊤
        ((Scheme.Modules.pullbackObjUnitIso (g.resLE V W hW)).inv.app ⊤ (1 : Γ(W.toScheme, ⊤))))
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] at hid
    refine hid.trans ?_
    rw [Scheme.Hom.pullbackObjUnitIso_inv_app_one]
    erw [← Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_naturality]
    rfl
  rw [hrhs]
  change ((Scheme.Modules.restrictPullbackIso g V W hW).hom.app M).app ⊤ _ = _
  rw [Scheme.Modules.restrictPullbackIso_hom_app]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv,
    Scheme.Hom.pullbackSectionsLE_map (i := homOfLE (W.ι_image_le ⊤)) (hV := by simp),
    Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr,
    Scheme.Hom.pullbackSectionsLE_comp, Scheme.Hom.pullbackSectionsLE_naturality]
  · have h_inner : (M.restrict V.ι).presheaf.map
          (homOfLE (by simp : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)).op
          (((Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app M).app (V.ι ⁻¹ᵁ V)
            (V.ι.pullbackSectionsLE M V (V.ι ⁻¹ᵁ V) le_rfl (frameSection M u))) =
        u.hom.val.app (op ⊤) (1 : Γ(V.toScheme, ⊤)) := by
      erw [← PresheafOfModules.naturality_apply
        ((Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app M).val
        (homOfLE (by simp : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)).op
        (V.ι.pullbackSectionsLE M V (V.ι ⁻¹ᵁ V) le_rfl (frameSection M u)),
        Scheme.Hom.presheaf_map_pullbackSectionsLE,
        ← Scheme.Hom.pullbackSectionsLE_map V.ι M V ⊤ (by simp)
          (homOfLE (V.ι_image_le ⊤)) (by simp) (frameSection M u),
        ← Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv]
      erw [ConcreteCategory.comp_apply]
      change (((Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app M).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback V.ι).hom.app M).app ⊤) _) = _
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app,
        Iso.hom_inv_id, NatTrans.id_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
        restrictAppIso_inv_frameSection]
    rw [← Scheme.Hom.pullbackSectionsLE_map (g.resLE V W hW) (M.restrict V.ι)
      (V.ι ⁻¹ᵁ V) ⊤ (by simp) (homOfLE (by simp : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)) (by simp),
      h_inner]
  · exact le_rfl
  · simp


end CechFrames

end Lib.HilbertModularForms.Geometry.Crystalline
