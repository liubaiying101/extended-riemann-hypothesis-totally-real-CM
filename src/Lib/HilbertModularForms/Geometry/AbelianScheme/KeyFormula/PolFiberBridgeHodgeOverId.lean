module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChange
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDerivation
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Hodge Sheaf and Lie Algebra Transport Over the Same Base

1. `isPullback_overId_self`: pullback square for an isomorphism `e : B₁ ≅ B₂` over `Spec (.of R')`.
2. `abelianHodgeOmegaEquivOverId` / `lieAlgEquivOverId`: transport of `ω_{B/R'}` and `Lie(B/R')`.
3. `hodgeDualSheafHom_overId`: naturality of `hodgeDualSheafHom` under `e`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section OverId

variable (R' : Type) [CommRing R'] {B₁ B₂ : AbelianScheme (Spec (.of R'))}
  (e : B₁.toScheme ≅ B₂.toScheme)

private lemma specMap_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap R' R')) = 𝟙 (Spec (.of R')) := by
  change Spec.map (𝟙 (CommRingCat.of R')) = 𝟙 _
  exact Spec.map_id _

lemma isPullback_overId_self (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom) :
    letI : B₁.toScheme.Over (Spec (.of R')) := ⟨B₁.toOver.hom⟩
    letI : B₂.toScheme.Over (Spec (.of R')) := ⟨B₂.toOver.hom⟩
    IsPullback e.hom (B₁.toScheme ↘ Spec (.of R')) (B₂.toScheme ↘ Spec (.of R'))
      (Spec.map (CommRingCat.ofHom (algebraMap R' R'))) := by
  rw [specMap_algebraMap_self R']
  refine IsPullback.of_iso (IsPullback.id_horiz B₂.toOver.hom) e.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) ?_ (by simp) (by simp)
  rw [Iso.refl_hom, Category.comp_id]
  change B₂.toOver.hom = e.inv ≫ B₁.toOver.hom
  rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- Pullback identification `(𝟙)^* ω_{B₂/R'} ≅ ω_{B₁/R'}` along an isomorphism `e : B₁ ≅ B₂`. -/
def abelianHodgeSheafPullIsoOverId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection) :
    (Scheme.Modules.pullback (𝟙 (Spec (.of R')))).obj (abelianHodgeSheaf R' B₂) ≅
      abelianHodgeSheaf R' B₁ :=
  letI : B₁.toScheme.Over (Spec (.of R')) := ⟨B₁.toOver.hom⟩
  letI : B₂.toScheme.Over (Spec (.of R')) := ⟨B₂.toOver.hom⟩
  have hcomp : B₁.zeroSection ≫ e.hom = 𝟙 (Spec (.of R')) ≫ B₂.zeroSection :=
    hz.trans (Category.id_comp _).symm
  (Scheme.Modules.pullbackComp (𝟙 (Spec (.of R'))) B₂.zeroSection).app _ ≪≫
    (Scheme.Modules.pullbackCongr hcomp.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp B₁.zeroSection e.hom).app _).symm ≪≫
    (Scheme.Modules.pullback B₁.zeroSection).mapIso
      (relativeDifferentialsBaseChangeIso (isPullback_overId_self R' e he))

/-- Identification `ω_{B₂/R'} ≅ ω_{B₁/R'}` induced by `e : B₁ ≅ B₂`. -/
def abelianHodgeSheafIsoOverId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection) :
    abelianHodgeSheaf R' B₂ ≅ abelianHodgeSheaf R' B₁ :=
  (Scheme.Modules.pullbackId (Spec (.of R'))).symm.app (abelianHodgeSheaf R' B₂) ≪≫
    abelianHodgeSheafPullIsoOverId R' e he hz

/-- `R'`-linear equivalence `abelianHodgeOmega R' B₂ ≃ₗ[R'] abelianHodgeOmega R' B₁`. -/
def abelianHodgeOmegaEquivOverId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection) :
    abelianHodgeOmega R' B₂ ≃ₗ[R'] abelianHodgeOmega R' B₁ :=
  (abelianHodgeModuleSpecΓEquiv R' B₂) ≪≫ₗ
    (moduleSpecΓFunctor.mapIso (abelianHodgeSheafIsoOverId R' e he hz)).toLinearEquiv ≪≫ₗ
    (abelianHodgeModuleSpecΓEquiv R' B₁).symm

/-- `R'`-linear equivalence `lieAlg R' B₂ ≃ₗ[R'] lieAlg R' B₁` dual to `abelianHodgeOmegaEquivOverId`. -/
def lieAlgEquivOverId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection) : lieAlg R' B₂ ≃ₗ[R'] lieAlg R' B₁ :=
  (abelianHodgeOmegaEquivOverId R' e he hz).symm.dualMap

lemma hodgeDualSheafHom_overId (he : e.hom ≫ B₂.toOver.hom = B₁.toOver.hom)
    (hz : B₁.zeroSection ≫ e.hom = B₂.zeroSection) (v : lieAlg R' B₂) :
    (abelianHodgeSheafPullIsoOverId R' e he hz).hom ≫
        hodgeDualSheafHom R' B₁ (lieAlgEquivOverId R' e he hz v) =
      (Scheme.Modules.pullback (𝟙 (Spec (.of R')))).map (hodgeDualSheafHom R' B₂ v) ≫
        (Scheme.Modules.pullbackObjUnitIso (𝟙 (Spec (.of R')))).hom := by
  let : B₁.toScheme.Over (Spec (.of R')) := ⟨B₁.toOver.hom⟩
  let : B₂.toScheme.Over (Spec (.of R')) := ⟨B₂.toOver.hom⟩
  have : (B₁.toScheme.relativeDifferentials R').IsQuasicoherent := inferInstance
  have : (B₂.toScheme.relativeDifferentials R').IsQuasicoherent := inferInstance
  have : (abelianHodgeSheaf R' B₁).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback B₁.zeroSection _
  have : (abelianHodgeSheaf R' B₂).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback B₂.zeroSection _
  have hiso : (abelianHodgeSheafIsoOverId R' e he hz).hom ≫
        hodgeDualSheafHom R' B₁ (lieAlgEquivOverId R' e he hz v) =
      hodgeDualSheafHom R' B₂ v := by
    apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective _ _).1
    rw [CategoryTheory.Functor.map_comp, hodgeDualSheafHom_map_specΓ, hodgeDualSheafHom_map_specΓ]
    apply ModuleCat.hom_ext; ext m
    rw [ModuleCat.comp_apply]
    let x : abelianHodgeOmega R' B₂ := (abelianHodgeModuleSpecΓEquiv R' B₂).symm m
    have hm : m = abelianHodgeModuleSpecΓEquiv R' B₂ x :=
      (LinearEquiv.apply_symm_apply _ m).symm
    rw [hm]
    have hmap : (moduleSpecΓFunctor.map (abelianHodgeSheafIsoOverId R' e he hz).hom).hom
          (abelianHodgeModuleSpecΓEquiv R' B₂ x) =
        abelianHodgeModuleSpecΓEquiv R' B₁ (abelianHodgeOmegaEquivOverId R' e he hz x) := by
      dsimp only [abelianHodgeOmegaEquivOverId, LinearEquiv.trans_apply]
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hmap]
    dsimp only [dualSheafLin, lieAlgEquivOverId]
    change (unitSpecΓEquiv R').symm
        (((abelianHodgeOmegaEquivOverId R' e he hz).symm.dualMap v)
          ((abelianHodgeModuleSpecΓEquiv R' B₁).symm
            ((abelianHodgeModuleSpecΓEquiv R' B₁) ((abelianHodgeOmegaEquivOverId R' e he hz) x)))) =
      (unitSpecΓEquiv R').symm
        (v ((abelianHodgeModuleSpecΓEquiv R' B₂).symm ((abelianHodgeModuleSpecΓEquiv R' B₂) x)))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.dualMap_apply,
      LinearEquiv.symm_apply_apply]
  have hnat := (Scheme.Modules.pullbackId (Spec (.of R'))).hom.naturality (hodgeDualSheafHom R' B₂ v)
  dsimp only [Functor.id_map] at hnat
  have h1 := congrArg ((Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫ ·) hiso
  have h0 : (Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫
        (abelianHodgeSheafIsoOverId R' e he hz).hom =
      (abelianHodgeSheafPullIsoOverId R' e he hz).hom := by
    dsimp only [abelianHodgeSheafIsoOverId]
    rw [Iso.trans_hom, ← Category.assoc]
    have hcomp : (Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫
          ((Scheme.Modules.pullbackId (Spec (.of R'))).symm.app (abelianHodgeSheaf R' B₂)).hom =
        𝟙 _ :=
      Iso.hom_inv_id_app (Scheme.Modules.pullbackId (Spec (.of R'))) (abelianHodgeSheaf R' B₂)
    rw [hcomp, Category.id_comp]
  have hnat' : (Scheme.Modules.pullback (𝟙 (Spec (.of R')))).map (hodgeDualSheafHom R' B₂ v) ≫
        (Scheme.Modules.pullbackObjUnitIso (𝟙 (Spec (.of R')))).hom =
      (Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫
        hodgeDualSheafHom R' B₂ v := by
    rw [Scheme.Modules.pullbackObjUnitIso_id]
    exact hnat
  calc (abelianHodgeSheafPullIsoOverId R' e he hz).hom ≫
        hodgeDualSheafHom R' B₁ (lieAlgEquivOverId R' e he hz v)
      = ((Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫
          (abelianHodgeSheafIsoOverId R' e he hz).hom) ≫
          hodgeDualSheafHom R' B₁ (lieAlgEquivOverId R' e he hz v) := by rw [h0]
    _ = (Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫
          (abelianHodgeSheafIsoOverId R' e he hz).hom ≫
          hodgeDualSheafHom R' B₁ (lieAlgEquivOverId R' e he hz v) := Category.assoc _ _ _
    _ = (Scheme.Modules.pullbackId (Spec (.of R'))).hom.app (abelianHodgeSheaf R' B₂) ≫
          hodgeDualSheafHom R' B₂ v := h1
    _ = (Scheme.Modules.pullback (𝟙 (Spec (.of R')))).map (hodgeDualSheafHom R' B₂ v) ≫
          (Scheme.Modules.pullbackObjUnitIso (𝟙 (Spec (.of R')))).hom := hnat'.symm

end OverId

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
