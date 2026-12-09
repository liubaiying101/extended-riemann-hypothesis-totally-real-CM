module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeEquiv
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeCoh
import Mathlib.Tactic.Lemma

/-!
# Affine-Open Restriction Compatibility for `affineHodgeExtEquiv`

Proves `affineHodgeExtEquiv_res`: compatibility of `affineHodgeExtEquiv` with restriction `V ≤ U`
along `affineHodgeOmegaResEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma hLHS_bridge {X Y : Scheme.{0}} (ρ : Y ⟶ X)
    (g : ℕ) (L M : X.Modules) (N : Y.Modules)
    (eL : L ≅ sheafExt M g) (Φ : (Scheme.Modules.pullback ρ).obj M ⟶ N)
    (ω_top : Fin g → Γ(M, ⊤)) (s : Γ(L, ⊤))
    (hs : s = (eL.inv.app ⊤) (M.exteriorPowerMk (R := X.sheaf) (.op ⊤) ω_top))
    (ψ : (Scheme.Modules.pullback ρ).obj L ⟶ sheafExt N g)
    (hψ : ψ = (Scheme.Modules.pullback ρ).map eL.hom ≫
      (Scheme.Modules.pullbackExteriorPowerComparison ρ g).app M ≫
      (SheafOfModules.exteriorPower Y.sheaf g).map Φ) :
    ψ.app ⊤ (ρ.pullbackSections L ⊤ s) =
      N.exteriorPowerMk (R := Y.sheaf) (.op ⊤)
        (fun j ↦ Φ.app ⊤ (ρ.pullbackSections M ⊤ (ω_top j))) := by
  subst hψ hs
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have hstep1 : (((Scheme.Modules.pullback ρ).map eL.hom).app ⊤)
      (ρ.pullbackSections L ⊤ ((eL.inv.app ⊤) (M.exteriorPowerMk (R := X.sheaf) (.op ⊤) ω_top))) =
      ρ.pullbackSections (sheafExt M g) ⊤ (M.exteriorPowerMk (R := X.sheaf) (.op ⊤) ω_top) := by
    erw [← ρ.pullbackSections_naturality (sheafExt M g) ⊤ eL.inv _]
    have hinv : (Scheme.Modules.pullback ρ).map eL.inv ≫
        (Scheme.Modules.pullback ρ).map eL.hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact (ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app ⊤) hinv) _).trans
      (by rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply])
  rw [hstep1]
  erw [pullbackExteriorPowerComparison_pullbackSections_top]
  exact SheafOfModules.exteriorPower_map_val_app_mk g Φ (.op ⊤) _

private lemma hcoh_to_mk {X Y : Scheme.{0}} (ρ : Y ⟶ X)
    (g : ℕ) (L M : X.Modules) (N : Y.Modules) (L' : Y.Modules)
    (eL : L ≅ sheafExt M g) (eL' : L' ≅ sheafExt N g)
    (Φ : (Scheme.Modules.pullback ρ).obj M ⟶ N)
    (ψ' : (Scheme.Modules.pullback ρ).obj L ⟶ L')
    (hiso : (Scheme.Modules.pullback ρ).map eL.hom ≫
      (Scheme.Modules.pullbackExteriorPowerComparison ρ g).app M ≫
      (SheafOfModules.exteriorPower Y.sheaf g).map Φ = ψ' ≫ eL'.hom)
    (ω_top : Fin g → Γ(M, ⊤)) (s : Γ(L, ⊤))
    (hs : s = (eL.inv.app ⊤) (M.exteriorPowerMk (R := X.sheaf) (.op ⊤) ω_top)) :
    (eL'.hom.app ⊤) (ψ'.app ⊤ (ρ.pullbackSections L ⊤ s)) =
      N.exteriorPowerMk (R := Y.sheaf) (.op ⊤)
        (fun j ↦ Φ.app ⊤ (ρ.pullbackSections M ⊤ (ω_top j))) := by
  have hcoh := congrArg (fun φ : (Scheme.Modules.pullback ρ).obj L ⟶ sheafExt N g ↦
    φ.app ⊤ (ρ.pullbackSections L ⊤ s)) hiso
  have hrhs : (ψ' ≫ eL'.hom).app ⊤ (ρ.pullbackSections L ⊤ s) =
      (eL'.hom.app ⊤) (ψ'.app ⊤ (ρ.pullbackSections L ⊤ s)) := by
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact hrhs.symm.trans (hcoh.symm.trans (hLHS_bridge ρ g L M N eL Φ ω_top s hs _ rfl))

private lemma extToSectionsEquiv_symm_exteriorPowerMk {R : Type} [CommRing R]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent] (g : ℕ) (m : Fin g → Γ(M, ⊤)) :
    (extToSectionsEquiv M g (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm
        (M.exteriorPowerMk (R := (Spec (.of R)).sheaf) (.op ⊤) m) =
      exteriorPower.ιMulti Γ(Spec (.of R), ⊤) g m :=
  (congrArg (extToSectionsEquiv M g
    (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm
      (extToSections_ιMulti M g ⊤ m).symm).trans
    (LinearEquiv.symm_apply_apply _ _)

theorem affineHodgeExtEquiv_res {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {U V : S.affineOpens} (hVU : V.1 ≤ U.1)
    (ω : Fin g → abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)) :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    affineHodgeExtEquiv A g V
        ((globalHodgeLine S A g).obj.presheaf.map (homOfLE hVU).op
          ((affineHodgeExtEquiv A g U).symm (exteriorPower.ιMulti R g ω))) =
      exteriorPower.ιMulti R' g
        fun j ↦ affineHodgeOmegaResEquiv A hVU ((1 : R') ⊗ₜ[R] ω j) := by
  intro R R' instAlg
  let A_U := A.baseChange U.2.fromSpec
  let A_V := A.baseChange V.2.fromSpec
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
  let _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g U.2.fromSpec
  let _ : SmoothOfRelativeDimension g A_V.toOver.hom := smooth_baseChange A g V.2.fromSpec
  have _ : (A_U.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : (A_V.toScheme.relativeDifferentials R').IsQuasicoherent := inferInstance
  have _ : (abelianHodgeSheaf R A_U).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A_U.zeroSection _
  have _ : (abelianHodgeSheaf R' A_V).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A_V.zeroSection _
  let hModel := globalHodgeLineLocalModel S A g
  let eU : Γ((globalHodgeLine S A g).obj, U.1) ≃+ Γ((affineHodgeLine A g U).obj, ⊤) :=
    AddEquiv.ofBijective (hModel.choose U) (hModel.choose_spec.1 U)
  let eExtU : Γ((affineHodgeLine A g U).obj, ⊤) ≃+
      Γ(sheafExt (abelianHodgeSheaf R A_U) g, ⊤) :=
    AddEquiv.ofBijective ((hodgeLineToSheafExt R A_U g).hom.app ⊤).hom
      (ConcreteCategory.bijective_of_isIso ((hodgeLineToSheafExt R A_U g).hom.app ⊤))
  let ω_top : Fin g → Γ(abelianHodgeSheaf R A_U, ⊤) := fun j ↦ omegaToωTop R A_U (ω j)
  let y_U : Γ(sheafExt (abelianHodgeSheaf R A_U) g, ⊤) :=
    (abelianHodgeSheaf R A_U).exteriorPowerMk (R := (Spec (.of R)).sheaf) (.op ⊤) ω_top
  have hU_symm : (affineHodgeExtEquiv A g U).symm (exteriorPower.ιMulti R g ω) =
      eU.symm (eExtU.symm y_U) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    have hy : y_U = extToSections (abelianHodgeSheaf R A_U) g ⊤
        (exteriorPower.ιMulti Γ(Spec (.of R), ⊤) g ω_top) :=
      (extToSections_ιMulti (abelianHodgeSheaf R A_U) g ⊤ ω_top).symm
    have hback : extTopToOmegaEquiv R A_U g
          ((extToSectionsEquiv (abelianHodgeSheaf R A_U) g
              (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm
            (eExtU (eU (eU.symm (eExtU.symm y_U))))) =
        exteriorPower.ιMulti R g ω := by
      refine (congrArg (fun z ↦ extTopToOmegaEquiv R A_U g
          ((extToSectionsEquiv (abelianHodgeSheaf R A_U) g
              (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm z))
          ((congrArg eExtU (eU.apply_symm_apply _)).trans (eExtU.apply_symm_apply _))).trans ?_
      refine (congrArg (extTopToOmegaEquiv R A_U g)
          ((congrArg (extToSectionsEquiv (abelianHodgeSheaf R A_U) g
            (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm hy).trans
            (LinearEquiv.symm_apply_apply _ _))).trans ?_
      refine (extTopToOmegaEquiv_ιMulti R A_U g ω_top).trans ?_
      exact congrArg (exteriorPower.ιMulti R g) (funext fun j ↦ ωTopToOmega_omegaToωTop R A_U (ω j))
    exact hback.symm
  refine (congrArg (fun z ↦ affineHodgeExtEquiv A g V
      ((globalHodgeLine S A g).obj.presheaf.map (homOfLE hVU).op z)) hU_symm).trans ?_
  have hres_mod := hModel.choose_spec.2.2 U V hVU (eU.symm (eExtU.symm y_U))
  change hModel.choose V _ = _ at hres_mod
  have heU_eq : hModel.choose U (eU.symm (eExtU.symm y_U)) = eExtU.symm y_U :=
    eU.apply_symm_apply _
  have hres_mod' : hModel.choose V
        ((globalHodgeLine S A g).obj.presheaf.map (homOfLE hVU).op (eU.symm (eExtU.symm y_U))) =
      affineHodgeLineRestrict A g U V hVU (eExtU.symm y_U) :=
    hres_mod.trans (congrArg (affineHodgeLineRestrict A g U V hVU) heU_eq)
  have hext_inv : eExtU.symm y_U = ((hodgeLineToSheafExt R A_U g).inv.app ⊤) y_U := by
    apply eExtU.injective
    rw [AddEquiv.apply_symm_apply]
    change _ = ((hodgeLineToSheafExt R A_U g).hom.app ⊤) (((hodgeLineToSheafExt R A_U g).inv.app ⊤) y_U)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have hiso := hodgeLineToSheafExt_pullbackIso A hVU g
  dsimp only at hiso
  have hV_arg_raw := hcoh_to_mk (affineRestrictSpec U V hVU) g (affineHodgeLine A g U).obj
    (abelianHodgeSheaf R A_U) (abelianHodgeSheaf R' A_V) (affineHodgeLine A g V).obj
    (hodgeLineToSheafExt R A_U g) (hodgeLineToSheafExt R' A_V g)
    _ _ hiso ω_top (eExtU.symm y_U) hext_inv
  have hV_arg := (congrArg ((hodgeLineToSheafExt R' A_V g).hom.app ⊤) hres_mod').trans hV_arg_raw
  refine (congrArg (fun z ↦ extTopToOmegaEquiv R' A_V g
      ((extToSectionsEquiv (abelianHodgeSheaf R' A_V) g
          (AlgebraicGeometry.isAffineOpen_top (Spec (.of R')))).symm z)) hV_arg).trans ?_
  refine (congrArg (extTopToOmegaEquiv R' A_V g)
    (extToSectionsEquiv_symm_exteriorPowerMk (abelianHodgeSheaf R' A_V) g _)).trans ?_
  refine (extTopToOmegaEquiv_ιMulti R' A_V g _).trans ?_
  refine congrArg (exteriorPower.ιMulti R' g) (funext fun j ↦ ?_)
  have h := ωTopToOmega_Φ_pullbackSections A hVU (ω j)
  dsimp only at h
  have hrhs_test : affineHodgeOmegaResEquiv A hVU ((1 : R') ⊗ₜ[R] ω j) =
      affineHodgeOmegaResEquiv A hVU ((1 : Γ(S, V.1)) ⊗ₜ[Γ(S, U.1)] ω j) := by
    dsimp only [R, R', instAlg]
  have h_rhs_ok : _ = (affineHodgeOmegaResEquiv A hVU) ((1 : Γ(S, V.1)) ⊗ₜ[Γ(S, U.1)] ω j) := h
  refine Eq.trans ?_ (h_rhs_ok.trans hrhs_test.symm)
  dsimp only [ω_top, R, R', instAlg, A_U, A_V]
  refine congrArg (ωTopToOmega Γ(S, V.1) (A.baseChange V.2.fromSpec)) ?_
  congr 6

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
