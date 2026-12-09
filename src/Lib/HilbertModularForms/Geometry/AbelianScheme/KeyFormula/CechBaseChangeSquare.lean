module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChangeDef
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import Mathlib.Tactic.Lemma

/-!
# Comparison Square Between `cechPullbackBaseChange` and `complexHomologyBaseChange`

Proves `cechPullbackBaseChange_eq_complexHomologyBaseChange`: for any pullback square `H` along
`R → R'`, `cechPullbackBaseChange R R' g H n` agrees with `complexHomologyBaseChange` on the
Čech complex of `canonCover X` via `cechComplexBaseChangeIso` and `pullbackObjUnitIso g`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct ChangeOfRings

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section Square

variable (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
  {X Y : Scheme.{0}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
  [CompactSpace X] [CompactSpace Y]
  [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R'))]
  (g : Y ⟶ X)
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

lemma cechPullbackBaseChange_eq_complexHomologyBaseChange (n : ℕ) :
    let U := canonCover X
    let hU := canonCover_affine R X
    let hUcov := canonCover_iSup X
    let MX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let MY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')
    let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj MX)
    let eX : C.homology n ≃ₗ[R] Cohomology MX n :=
      exposedHomologyCechLinearEquiv U hU hUcov MX n
    have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
    let eBC : ((F.mapHomologicalComplex _).obj C) ≅
        (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj ((sectionsBasePresheafFunctor R').obj MY) :=
      cechComplexBaseChangeIso H U MX hU ≪≫
        (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).mapIso
          ((sectionsBasePresheafFunctor R').mapIso (Scheme.Modules.pullbackObjUnitIso g))
    let eY : ((F.mapHomologicalComplex _).obj C).homology n ≃ₗ[R'] Cohomology MY n :=
      (HomologicalComplex.homologyMapIso eBC n).toLinearEquiv ≪≫ₗ
        exposedHomologyCechLinearEquiv (fun i ↦ g ⁻¹ᵁ U i)
          (g.isAffineOpen_finset_inf_preimage hU)
          (by rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]) MY n
    (cechPullbackBaseChange R R' g H n).comp (eX.baseChange R R' _ _).toLinearMap =
      eY.toLinearMap.comp (complexHomologyBaseChange R' C n) := by
  intro U hU hUcov MX MY F C eX hAff eBC eY
  let hU' := g.isAffineOpen_finset_inf_preimage hU
  have hU'cov : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]
  let _ : Y.Over (Spec (.of R)) := overOfBaseChange R R' (Y := Y)
  have _ := isSeparatedOfBaseChange R R' (Y := Y)
  have _ := isOverOfBaseChange R R' g H
  let P₁ := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let P₂ := (sectionsBasePresheafFunctor R).obj MX
  let Q₁ := @structureAlgPresheaf R _ Y (overOfBaseChange R R') ⋙
    forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let Q₂ := (sectionsBasePresheafFunctor R').obj MY
  let eAlgX : P₁ ≅ P₂ := structureAlgPresheafForgetIso R X
  let C_alg := cechAlgebraComplex U (structureAlgPresheaf R X)
  let D_alg := cechAlgebraComplex (fun i ↦ g ⁻¹ᵁ U i)
    (@structureAlgPresheaf R _ Y (overOfBaseChange R R' (Y := Y)))
  let D_R' := (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj Q₂
  let D_ab := (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj MY.presheaf
  let GR := forget₂ (ModuleCat.{0} R) Ab
  let GR' := forget₂ (ModuleCat.{0} R') Ab
  let eDR' : ((GR'.mapHomologicalComplex _).obj D_R') ≅ D_ab :=
    (cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR').app Q₂ ≪≫
      (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).mapIso (exposedSectionsForgetIso R' MY)
  let eDalg : ((GR.mapHomologicalComplex _).obj D_alg) ≅ D_ab :=
    (cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR).app Q₁ ≪≫
      (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).mapIso
        (Functor.isoWhiskerRight (@structureAlgPresheafForgetIso R _ Y (overOfBaseChange R R')) GR ≪≫
          exposedSectionsForgetIso R MY)
  let : Module R' (Cohomology MY n) := cohomologyBaseModule R' Y MY n
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | tmul r' h =>
    have hsmul : ∀ (f₁ f₂ : R' ⊗[R] C.homology n →ₗ[R'] Cohomology MY n),
        f₁ (1 ⊗ₜ[R] h) = f₂ (1 ⊗ₜ[R] h) → f₁ (r' ⊗ₜ[R] h) = f₂ (r' ⊗ₜ[R] h) := by
      intro f₁ f₂ h1
      rw [show r' ⊗ₜ[R] h = r' • ((1 : R') ⊗ₜ[R] h) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        _root_.map_smul, _root_.map_smul, h1]
    refine hsmul _ _ ?_
    obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective n h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul]
    erw [cechPullbackBaseChange_tmul, one_smul]
    rw [complexHomologyBaseChange_tmul_homologyπ]
    have hpull_eq :=
      @exposedCechPullbackHom_eq R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
        (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) _ _
        U (fun i ↦ g ⁻¹ᵁ U i) hU hU' hUcov hU'cov (𝟙 _) n
    let eC : C_alg ≅ C := (cechComplexFunctor U).mapIso eAlgX
    let zAlg : C_alg.cycles n := (HomologicalComplex.cyclesMap eC.inv n).hom z
    have hsymm : (exposedCechEquiv R X U hU hUcov n).symm (eX ((C.homologyπ n).hom z)) =
        (C_alg.homologyπ n).hom zAlg := by
      apply (exposedCechEquiv R X U hU hUcov n).injective
      rw [LinearEquiv.apply_symm_apply]
      change eX ((C.homologyπ n).hom z) =
        eX ((HomologicalComplex.homologyMap eC.hom n).hom ((C_alg.homologyπ n).hom zAlg))
      congr 1
      have hz : z = (HomologicalComplex.cyclesMap eC.hom n).hom zAlg := by
        have hcomp := congrArg (fun φ ↦ HomologicalComplex.cyclesMap φ n) eC.inv_hom_id
        rw [HomologicalComplex.cyclesMap_comp, HomologicalComplex.cyclesMap_id] at hcomp
        exact (ConcreteCategory.congr_hom hcomp z).symm
      have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality eC.hom n) zAlg
      simp only [ConcreteCategory.comp_apply] at h1
      rw [hz]
      exact h1.symm
    have hL : exposedCechEquiv R X U hU hUcov n ((C_alg.homologyπ n).hom zAlg) =
        eX ((C.homologyπ n).hom z) := by
      rw [← hsymm, LinearEquiv.apply_symm_apply]
    have hpull_eq' := hpull_eq ((C_alg.homologyπ n).hom zAlg)
    rw [hL] at hpull_eq'
    rw [hpull_eq']
    dsimp only [eY, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
      HomologicalComplex.homologyMapIso_hom, exposedCechEquiv]
    rw [TauCeti.CategoryTheory.cechComplexMap_id, HomologicalComplex.homologyMap_id,
      ModuleCat.hom_id, LinearMap.id_apply, HomologicalComplex.moduleCat_homologyMap_homologyπ]
    rw [exposedHomologyCechLinearEquiv_apply]
    erw [exposedHomologyCechLinearEquiv_apply]
    congr 1
    let z_Dalg : D_alg.cycles n := (HomologicalComplex.cyclesMap (cechPullbackChain R g U) n).hom zAlg
    let zBC : ((F.mapHomologicalComplex _).obj C).cycles n :=
      ((F.mapHomologicalComplex _).obj C).moduleCatCyclesMk
        ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z) ((ComplexShape.up ℕ).next n) rfl (by
          change (F.map (C.d n ((ComplexShape.up ℕ).next n))).hom
            ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z) = 0
          have h0 : (F.map (C.d n ((ComplexShape.up ℕ).next n))).hom
              ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z) =
              (1 : R') ⊗ₜ[R, algebraMap R R'] ((C.d n ((ComplexShape.up ℕ).next n)).hom
                ((C.iCycles n).hom z)) := rfl
          rw [h0, HomologicalComplex.moduleCat_d_iCycles_apply, TensorProduct.tmul_zero]; rfl)
    have hLHS : (HomologicalComplex.homologyMap eDalg.hom n)
        ((((D_alg.sc n).mapHomologyIso GR).inv) ((D_alg.homologyπ n).hom z_Dalg)) =
        (D_ab.homologyπ n) ((HomologicalComplex.cyclesMap eDalg.hom n)
          (((D_alg.sc n).mapCyclesIso GR).inv z_Dalg)) := by
      have h1 := ConcreteCategory.congr_hom
        (ShortComplex.map_homologyπ_comp_mapHomologyIso_inv (D_alg.sc n) GR) z_Dalg
      have h2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality eDalg.hom n)
        (((D_alg.sc n).mapCyclesIso GR).inv z_Dalg)
      simp only [ConcreteCategory.comp_apply] at h1 h2
      exact (congrArg (HomologicalComplex.homologyMap eDalg.hom n) h1).trans h2
    have hRHS : (HomologicalComplex.homologyMap eDR'.hom n)
        ((((D_R'.sc n).mapHomologyIso GR').inv)
          ((HomologicalComplex.homologyMap eBC.hom n).hom
            ((((F.mapHomologicalComplex _).obj C).homologyπ n).hom zBC))) =
        (D_ab.homologyπ n) ((HomologicalComplex.cyclesMap eDR'.hom n)
          (((D_R'.sc n).mapCyclesIso GR').inv
            ((HomologicalComplex.cyclesMap eBC.hom n).hom zBC))) := by
      rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
      have h1 := ConcreteCategory.congr_hom
        (ShortComplex.map_homologyπ_comp_mapHomologyIso_inv (D_R'.sc n) GR')
        ((HomologicalComplex.cyclesMap eBC.hom n).hom zBC)
      have h2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality eDR'.hom n)
        (((D_R'.sc n).mapCyclesIso GR').inv ((HomologicalComplex.cyclesMap eBC.hom n).hom zBC))
      simp only [ConcreteCategory.comp_apply] at h1 h2
      exact (congrArg (HomologicalComplex.homologyMap eDR'.hom n) h1).trans h2
    have hLHS_eq : (HomologicalComplex.homologyMap ((cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR).hom.app _ ≫
          (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map (exposedSectionsForgetIso R MY).hom) n)
        ((((((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).obj ((sectionsBasePresheafFunctor R).obj MY)).sc n).mapHomologyIso GR).inv)
          ((HomologicalComplex.homologyMap ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map
            (@structureAlgPresheafForgetIso R _ Y (overOfBaseChange R R' (Y := Y))).hom) n).hom
              ((D_alg.homologyπ n).hom z_Dalg))) =
        (HomologicalComplex.homologyMap eDalg.hom n)
          ((((D_alg.sc n).mapHomologyIso GR).inv) ((D_alg.homologyπ n).hom z_Dalg)) := by
      let eAlgY := @structureAlgPresheafForgetIso R _ Y (overOfBaseChange R R' (Y := Y))
      have hnat := ShortComplex.mapHomologyIso_inv_naturality
        (HomologicalComplex.shortComplexFunctor _ _ n |>.map
          ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map eAlgY.hom)) GR
      have hcomp : (GR.mapHomologicalComplex _).map ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map eAlgY.hom) ≫
          (cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR).hom.app _ ≫
          (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map (exposedSectionsForgetIso R MY).hom =
          eDalg.hom := by
        rw [← Category.assoc]
        erw [(cechComplexFunctorMapIso _ GR).hom.naturality eAlgY.hom]
        rw [Category.assoc]
        erw [← (cechComplexFunctor _).map_comp]; rfl
      have h1 := congrArg (fun φ ↦ (HomologicalComplex.homologyMap
        ((cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR).hom.app _ ≫
          (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map (exposedSectionsForgetIso R MY).hom) n).hom
          (φ ((D_alg.homologyπ n).hom z_Dalg))) hnat
      have hdef : ShortComplex.homologyMap (GR.mapShortComplex.map
          ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) n).map
            ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map eAlgY.hom))) =
          HomologicalComplex.homologyMap ((GR.mapHomologicalComplex _).map
            ((cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map eAlgY.hom)) n := rfl
      rw [hdef] at h1
      have h2 := ConcreteCategory.congr_hom (congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n) hcomp)
        (((D_alg.sc n).mapHomologyIso GR).inv ((D_alg.homologyπ n).hom z_Dalg))
      exact h1.trans (by simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using h2)
    erw [hLHS_eq, hLHS, hRHS]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective (D_ab.iCycles n)).mp inferInstance
    have hiL := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i eDalg.hom n)
      (((D_alg.sc n).mapCyclesIso GR).inv z_Dalg)
    have hiL2eq : ((D_alg.sc n).mapCyclesIso GR).inv ≫ ((D_alg.sc n).map GR).iCycles =
        GR.map (D_alg.sc n).iCycles := by
      rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
    have hiL2 := ConcreteCategory.congr_hom hiL2eq z_Dalg
    have hiR := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i eDR'.hom n)
      (((D_R'.sc n).mapCyclesIso GR').inv ((HomologicalComplex.cyclesMap eBC.hom n).hom zBC))
    have hiR2eq : ((D_R'.sc n).mapCyclesIso GR').inv ≫ ((D_R'.sc n).map GR').iCycles =
        GR'.map (D_R'.sc n).iCycles := by
      rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
    have hiR2 := ConcreteCategory.congr_hom hiR2eq
      ((HomologicalComplex.cyclesMap eBC.hom n).hom zBC)
    simp only [ConcreteCategory.comp_apply] at hiL hiL2 hiR hiR2
    rw [hiL, hiR]
    change (eDalg.hom.f n) _ = (eDR'.hom.f n) _
    erw [hiL2, hiR2, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    have heq_pi : ∀ a : Fin (n + 1) → canonCoverIdx X,
        (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
            MY.presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a)
          ((eDalg.hom.f n) (((cechPullbackChain R g U).f n).hom ((C_alg.iCycles n).hom zAlg))) =
        (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
            MY.presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a)
          ((eDR'.hom.f n) ((eBC.hom.f n).hom
            ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z))) := by
      intro a
      let W : X.Opens := ∏ᶜ fun j ↦ U (a j)
      let W' : Y.Opens := ∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)
      have hres : W' ≤ g ⁻¹ᵁ W := (g.preimage_finite_product fun j ↦ U (a j)).ge
      have hL1 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_π (fun i ↦ g ⁻¹ᵁ U i) (Q₁ ⋙ GR)
          (Functor.isoWhiskerRight (@structureAlgPresheafForgetIso R _ Y (overOfBaseChange R R' (Y := Y))) GR ≪≫
            exposedSectionsForgetIso R MY).hom n a)
        (((cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR).hom.app Q₁).f n
          (((cechPullbackChain R g U).f n).hom ((C_alg.iCycles n).hom zAlg)))
      have hL2 := ConcreteCategory.congr_hom
        (cechComplexFunctorMapIso_hom_app_f_π (fun i ↦ g ⁻¹ᵁ U i) GR Q₁ n a)
        (((cechPullbackChain R g U).f n).hom ((C_alg.iCycles n).hom zAlg))
      have hL3 := ConcreteCategory.congr_hom
        (g.base.cechComplexPullback_f_π U (structureAlgComapMod R g) n a) ((C_alg.iCycles n).hom zAlg)
      have hR1 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_π (fun i ↦ g ⁻¹ᵁ U i) (Q₂ ⋙ GR')
          (exposedSectionsForgetIso R' MY).hom n a)
        (((cechComplexFunctorMapIso (fun i ↦ g ⁻¹ᵁ U i) GR').hom.app Q₂).f n
          ((eBC.hom.f n).hom ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z)))
      have hR2 := ConcreteCategory.congr_hom
        (cechComplexFunctorMapIso_hom_app_f_π (fun i ↦ g ⁻¹ᵁ U i) GR' Q₂ n a)
        ((eBC.hom.f n).hom ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z))
      have hR3 := ConcreteCategory.congr_hom
        (cechComplexFunctor_map_f_π (fun i ↦ g ⁻¹ᵁ U i)
          ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj MX))
          ((sectionsBasePresheafFunctor R').map (Scheme.Modules.pullbackObjUnitIso g).hom) n a)
        (((cechComplexBaseChangeIso H U MX hU).hom.f n).hom
          ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z))
      have hR4 := ConcreteCategory.congr_hom
        (cechComplexBaseChangeIso_hom_f_π H U MX hU n a)
        ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z)
      have hLval : (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
            MY.presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a)
          ((eDalg.hom.f n) (((cechPullbackChain R g U).f n).hom ((C_alg.iCycles n).hom zAlg))) =
          (Y.presheaf.map (homOfLE hres).op).hom
            ((g.app W).hom ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
              ((C.iCycles n).hom z))) := by
        dsimp only [eDalg, Iso.trans_hom, Functor.mapIso_hom]
        erw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hL1, hL2]
        change (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ Q₁.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a).hom
          (((cechPullbackChain R g U).f n).hom ((C_alg.iCycles n).hom zAlg)) = _
        erw [hL3]
        have hzAlg_i : (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₁.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
              ((C_alg.iCycles n).hom zAlg) =
            (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
              ((C.iCycles n).hom z) := by
          have hc := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i eC.inv n) z
          have hp := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π U P₂ eAlgX.inv n a) ((C.iCycles n).hom z)
          simp only [ConcreteCategory.comp_apply] at hc hp
          change (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₁.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
            ((C_alg.iCycles n).hom ((HomologicalComplex.cyclesMap eC.inv n).hom z)) = _
          rw [hc]
          exact hp
        change (Y.presheaf.map _).hom ((g.app W).hom
          ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₁.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
            ((C_alg.iCycles n).hom zAlg))) = _
        rw [hzAlg_i]
        congr 2
      have hRval : (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
            MY.presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a)
          ((eDR'.hom.f n) ((eBC.hom.f n).hom
            ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z))) =
          (Y.presheaf.map (homOfLE hres).op).hom
            ((g.app W).hom ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
              ((C.iCycles n).hom z))) := by
        dsimp only [eDR', Iso.trans_hom, Functor.mapIso_hom]
        erw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hR1, hR2, hR3]
        change ((Scheme.Modules.pullbackObjUnitIso g).hom.app W')
          ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
              ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj MX)).obj
                (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a).hom
            (((cechComplexBaseChangeIso H U MX hU).hom.f n).hom
              ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z))) = _
        erw [hR4]
        have hpi_tmul : (((ModuleCat.extendScalars (algebraMap R R')).map
            (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a)).hom'
              ((1 : R') ⊗ₜ[R, algebraMap R R'] (C.iCycles n).hom z)) =
            (1 : R') ⊗ₜ[R, algebraMap R R']
              ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
                ((C.iCycles n).hom z)) := rfl
        have hnat := ConcreteCategory.congr_hom
          ((Scheme.Modules.pullbackObjUnitIso g).hom.val.naturality (homOfLE hres).op)
          (((sectionsPullbackExtend H.toCommSq MX).app (op W)).hom
            ((1 : R') ⊗ₜ[R, algebraMap R R']
              (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
                ((C.iCycles n).hom z)))
        have hnat_LHS : ((Scheme.Modules.pullbackObjUnitIso g).hom.app W')
            (((Scheme.Modules.pullback g).obj MX).presheaf.map (homOfLE hres).op
              (((sectionsPullbackExtend H.toCommSq MX).app (op W)).hom
                ((1 : R') ⊗ₜ[R, algebraMap R R']
                  (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
                    ((C.iCycles n).hom z)))) =
            (Y.presheaf.map (homOfLE hres).op).hom
              (((Scheme.Modules.pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ W))
                (((sectionsPullbackExtend H.toCommSq MX).app (op W)).hom
                  ((1 : R') ⊗ₜ[R, algebraMap R R']
                    (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
                      ((C.iCycles n).hom z)))) := by
          erw [← ConcreteCategory.comp_apply]
          exact hnat
        change ((Scheme.Modules.pullbackObjUnitIso g).hom.app W')
          (((Scheme.Modules.pullback g).obj MX).presheaf.map (homOfLE hres).op _) = _
        erw [hpi_tmul, hnat_LHS]
        congr 1
        have hs1 : ((sectionsPullbackExtend H.toCommSq MX).app (op W)).hom
            ((1 : R') ⊗ₜ[R, algebraMap R R']
              (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
                ((C.iCycles n).hom z)) =
            g.pullbackSections MX W
              ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
                ((C.iCycles n).hom z)) :=
          extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply
            H.toCommSq MX (op W) _
        rw [hs1]
        have hε := g.pullbackObjUnitIso_hom_app_pullbackSections_ε (U := W)
          ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦ P₂.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom
            ((C.iCycles n).hom z))
        simp only [Scheme.Modules.sectionsFunctor_ε] at hε
        exact hε
      exact hLval.trans hRval.symm
    have hD_ext : ∀ u v : D_ab.X n,
        (∀ a : Fin (n + 1) → canonCoverIdx X,
          (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
            MY.presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a) u =
          (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
            MY.presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a) v) → u = v := by
      intro u v huv
      let fu : AddCommGrpCat.of ℤ ⟶ D_ab.X n := AddCommGrpCat.ofHom (zmultiplesHom (D_ab.X n) u)
      let fv : AddCommGrpCat.of ℤ ⟶ D_ab.X n := AddCommGrpCat.ofHom (zmultiplesHom (D_ab.X n) v)
      have heq : fu = fv := Pi.hom_ext _ _ fun a ↦ by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ ?_)
        dsimp only [fu, fv]
        erw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
          zmultiplesHom_apply, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
          AddCommGrpCat.hom_ofHom, zmultiplesHom_apply, map_zsmul, map_zsmul]
        exact congrArg (k • ·) (by erw [huv a]; rfl)
      have h1 := ConcreteCategory.congr_hom heq (1 : ℤ)
      change (1 : ℤ) • u = (1 : ℤ) • v at h1
      simpa only [one_zsmul] using h1
    have hC_alg : (C_alg.iCycles n).hom zAlg = (eC.inv.f n).hom ((C.iCycles n).hom z) := by
      dsimp only [zAlg]
      rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rw [hC_alg] at heq_pi
    exact hD_ext _ _ heq_pi

end Square

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
