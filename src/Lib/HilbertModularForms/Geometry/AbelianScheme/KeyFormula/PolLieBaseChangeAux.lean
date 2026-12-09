module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDerivation
import Mathlib.Tactic.Lemma

/-!
# Base-Change Compatibility of `hodgeDualSheafHom`

Establishes:
1. `hodgeDualSheafHom_baseChange`: base-change compatibility of `hodgeDualSheafHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct ChangeOfRings

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma hodgeDualSheafHom_baseChange (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (v : lieAlg R A) :
    let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
    let A' := A.baseChange f
    let v' : lieAlg R' A' := lieAlgBaseChangeEquiv R R' A g ((1 : R') ⊗ₜ[R] v)
    (abelianHodgeSheafBaseChangeIso R R' A).hom ≫ hodgeDualSheafHom R' A' v' =
      (Scheme.Modules.pullback f).map (hodgeDualSheafHom R A v) ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom := by
  intro φ f A' v'
  have ⟨hFin, hProj, _⟩ := finite_projective_abelianHodgeOmega R A g
  have : Module.Finite R (abelianHodgeOmega R A) := hFin
  have : Module.Projective R (abelianHodgeOmega R A) := hProj
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have _ : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : (abelianHodgeSheaf R A).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  symm
  rw [← CommRingCat.Hom.moduleSpecΓPullbackAdjoint_naturality_iff]
  apply ModuleCat.hom_ext
  ext m
  let x : abelianHodgeOmega R A := (abelianHodgeModuleSpecΓEquiv R A).symm m
  have hm : m = abelianHodgeModuleSpecΓEquiv R A x :=
    (LinearEquiv.apply_symm_apply _ m).symm
  rw [hm]
  change (moduleSpecΓFunctor.map (hodgeDualSheafHom R' A' v'))
      (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φ
        (abelianHodgeSheafBaseChangeIso R R' A).hom (abelianHodgeModuleSpecΓEquiv R A x)) =
    CommRingCat.Hom.moduleSpecΓPullbackAdjoint φ (Scheme.Modules.pullbackObjUnitIso f).hom
      (moduleSpecΓFunctor.map (hodgeDualSheafHom R A v) (abelianHodgeModuleSpecΓEquiv R A x))
  have h1 : CommRingCat.Hom.moduleSpecΓPullbackAdjoint φ
        (abelianHodgeSheafBaseChangeIso R R' A).hom (abelianHodgeModuleSpecΓEquiv R A x) =
      abelianHodgeModuleSpecΓEquiv R' A'
        (abelianHodgeOmegaBaseChangeEquiv R R' A ((1 : R') ⊗ₜ[R] x)) := by
    have hL1 : CommRingCat.Hom.moduleSpecΓPullbackAdjoint φ
          (abelianHodgeSheafBaseChangeIso R R' A).hom (abelianHodgeModuleSpecΓEquiv R A x) =
        moduleSpecΓFunctor.map (abelianHodgeSheafBaseChangeIso R R' A).hom
          ((CommRingCat.Hom.moduleSpecΓPullback φ).app (abelianHodgeSheaf R A)
            ((1 : R') ⊗ₜ[R, φ.hom] abelianHodgeModuleSpecΓEquiv R A x)) := by
      rw [CommRingCat.Hom.moduleSpecΓPullbackAdjoint_apply,
        ← CommRingCat.Hom.moduleSpecΓPullback_app_one_tmul]
    rw [hL1]
    dsimp [abelianHodgeOmegaBaseChangeEquiv]
    change moduleSpecΓFunctor.map (abelianHodgeSheafBaseChangeIso R R' A).hom
        ((CommRingCat.Hom.moduleSpecΓPullback φ).app (abelianHodgeSheaf R A)
          ((1 : R') ⊗ₜ[R, φ.hom] abelianHodgeModuleSpecΓEquiv R A x)) =
      abelianHodgeModuleSpecΓEquiv R' A'
        ((abelianHodgeModuleSpecΓEquiv R' A').symm
          (moduleSpecΓFunctor.map (abelianHodgeSheafBaseChangeIso R R' A).hom
            ((CommRingCat.Hom.moduleSpecΓPullbackIso φ (abelianHodgeSheaf R A)).hom
              ((ModuleCat.extendScalarsAlgebraMapIso
                (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A))).inv
                  ((1 : R') ⊗ₜ[R] abelianHodgeModuleSpecΓEquiv R A x)))))
    rw [LinearEquiv.apply_symm_apply, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
      CommRingCat.Hom.moduleSpecΓPullbackIso_hom]
    rfl
  rw [h1]
  have hL : moduleSpecΓFunctor.map (hodgeDualSheafHom R' A' v')
      (abelianHodgeModuleSpecΓEquiv R' A'
        (abelianHodgeOmegaBaseChangeEquiv R R' A ((1 : R') ⊗ₜ[R] x))) =
      (unitSpecΓEquiv R').symm (algebraMap R R' (v x)) := by
    rw [hodgeDualSheafHom_map_specΓ]
    dsimp [dualSheafLin]
    rw [LinearEquiv.symm_apply_apply]
    congr 1
    change ((abelianHodgeOmegaBaseChangeEquiv R R' A).symm.dualMap
        (dualBaseChangeEquiv R R' (abelianHodgeOmega R A) ((1 : R') ⊗ₜ[R] v)))
      (abelianHodgeOmegaBaseChangeEquiv R R' A ((1 : R') ⊗ₜ[R] x)) = algebraMap R R' (v x)
    rw [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply, dualBaseChangeEquiv_tmul_tmul,
      one_mul, one_mul]
  have hR : CommRingCat.Hom.moduleSpecΓPullbackAdjoint φ
        (Scheme.Modules.pullbackObjUnitIso f).hom
        (moduleSpecΓFunctor.map (hodgeDualSheafHom R A v) (abelianHodgeModuleSpecΓEquiv R A x)) =
      (unitSpecΓEquiv R').symm (algebraMap R R' (v x)) := by
    rw [hodgeDualSheafHom_map_specΓ]
    dsimp [dualSheafLin]
    rw [LinearEquiv.symm_apply_apply, CommRingCat.Hom.moduleSpecΓPullbackAdjoint_apply]
    have hunit : moduleSpecΓFunctor.map (Scheme.Modules.pullbackObjUnitIso f).hom
        ((moduleSpecΓFunctor (R := .of R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ (Spec (.of R)).Modules))
          ((unitSpecΓEquiv R).symm (v x))) =
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom).val.app (.op ⊤)
          ((unitSpecΓEquiv R).symm (v x)) := by
      have hadj := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f
      rw [Adjunction.homEquiv_unit] at hadj
      exact congrArg (fun ψ ↦ ψ.val.app (.op ⊤) ((unitSpecΓEquiv R).symm (v x))) hadj
    rw [hunit]
    apply (unitSpecΓEquiv R').injective
    rw [LinearEquiv.apply_symm_apply]
    change (Scheme.ΓSpecIso (.of R')).hom
        (f.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv (v x))) = algebraMap R R' (v x)
    have hnat := congrArg (fun g ↦ g.hom (v x)) (Scheme.ΓSpecIso_inv_naturality φ)
    change (Scheme.ΓSpecIso (.of R')).inv (algebraMap R R' (v x)) =
      f.appTop ((Scheme.ΓSpecIso (.of R)).inv (v x)) at hnat
    have htop : f.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv (v x)) =
        f.appTop ((Scheme.ΓSpecIso (.of R)).inv (v x)) := rfl
    rw [htop, ← hnat, (Scheme.ΓSpecIso (.of R')).inv_hom_id_apply]
  exact hL.trans hR.symm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
