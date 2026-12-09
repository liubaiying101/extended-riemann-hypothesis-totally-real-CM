module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeExtRing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeChern
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeOverId
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Affine-Open Restriction Maps for `ω_A` and `Lie(A)`

Packages `resSpecMap`, `resAbelianIso`, `resAbelianProdHom`, `isPullback_resAbelianProdHom`,
`affineHodgeOmegaResEquiv`, `affineLieAlgResEquiv`, and `affineLieAlgResEquiv_apply` for inclusions
`V ≤ U` of affine opens of `S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section BaseHelpers

variable {S : Scheme.{0}} (A : AbelianScheme S) {U V : S.affineOpens} (hVU : V.1 ≤ U.1)

abbrev resSpecMap {S : Scheme.{0}} {U V : S.affineOpens} (hVU : V.1 ≤ U.1) :
    Spec (.of Γ(S, V.1)) ⟶ Spec (.of Γ(S, U.1)) :=
  let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1) Γ(S, V.1)))

noncomputable def resAbelianIso : (A.baseChange V.2.fromSpec).toScheme ≅
    ((A.baseChange U.2.fromSpec).baseChange (resSpecMap hVU)).toScheme :=
  abelianBaseChangeIso A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

noncomputable def resAbelianProdHom :
    ((A.baseChange V.2.fromSpec).prod (A.baseChange V.2.fromSpec)).toScheme ⟶
      (((A.baseChange U.2.fromSpec).baseChange (resSpecMap hVU)).prod
        ((A.baseChange U.2.fromSpec).baseChange (resSpecMap hVU))).toScheme :=
  abelianBaseChangeProdHom A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

private lemma isIso_resAbelianProdHom : IsIso (resAbelianProdHom A hVU) := by
  let A_V := A.baseChange V.2.fromSpec
  let A_UV := (A.baseChange U.2.fromSpec).baseChange (resSpecMap hVU)
  let e := resAbelianIso A hVU
  have hinv := abelianBaseChangeIso_inv_snd A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hfst := abelianBaseChangeProdHom_fst A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hsnd := abelianBaseChangeProdHom_snd A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  let invP : (A_UV.prod A_UV).toScheme ⟶ (A_V.prod A_V).toScheme :=
    pullback.lift
      (pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv)
      (pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv)
      (calc (pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv) ≫ A_V.toOver.hom
          = pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ (e.inv ≫ A_V.toOver.hom) :=
            Category.assoc _ _ _
        _ = pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ A_UV.toOver.hom :=
            congrArg (pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ ·) hinv
        _ = pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ A_UV.toOver.hom := pullback.condition
        _ = pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ (e.inv ≫ A_V.toOver.hom) :=
            congrArg (pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ ·) hinv.symm
        _ = (pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv) ≫ A_V.toOver.hom :=
            (Category.assoc _ _ _).symm)
  refine ⟨invP, ?_, ?_⟩
  · apply pullback.hom_ext
    · calc (resAbelianProdHom A hVU ≫ invP) ≫ pullback.fst A_V.toOver.hom A_V.toOver.hom
          = resAbelianProdHom A hVU ≫ (invP ≫ pullback.fst A_V.toOver.hom A_V.toOver.hom) :=
            Category.assoc _ _ _
        _ = resAbelianProdHom A hVU ≫ (pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv) :=
            congrArg (resAbelianProdHom A hVU ≫ ·) (pullback.lift_fst _ _ _)
        _ = (resAbelianProdHom A hVU ≫ pullback.fst A_UV.toOver.hom A_UV.toOver.hom) ≫ e.inv :=
            (Category.assoc _ _ _).symm
        _ = (pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ e.hom) ≫ e.inv :=
            congrArg (· ≫ e.inv) hfst
        _ = pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ (e.hom ≫ e.inv) := Category.assoc _ _ _
        _ = pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ 𝟙 _ :=
            congrArg (pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ ·) e.hom_inv_id
        _ = 𝟙 _ ≫ pullback.fst A_V.toOver.hom A_V.toOver.hom :=
            (Category.comp_id _).trans (Category.id_comp _).symm
    · calc (resAbelianProdHom A hVU ≫ invP) ≫ pullback.snd A_V.toOver.hom A_V.toOver.hom
          = resAbelianProdHom A hVU ≫ (invP ≫ pullback.snd A_V.toOver.hom A_V.toOver.hom) :=
            Category.assoc _ _ _
        _ = resAbelianProdHom A hVU ≫ (pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv) :=
            congrArg (resAbelianProdHom A hVU ≫ ·) (pullback.lift_snd _ _ _)
        _ = (resAbelianProdHom A hVU ≫ pullback.snd A_UV.toOver.hom A_UV.toOver.hom) ≫ e.inv :=
            (Category.assoc _ _ _).symm
        _ = (pullback.snd A_V.toOver.hom A_V.toOver.hom ≫ e.hom) ≫ e.inv :=
            congrArg (· ≫ e.inv) hsnd
        _ = pullback.snd A_V.toOver.hom A_V.toOver.hom ≫ (e.hom ≫ e.inv) := Category.assoc _ _ _
        _ = pullback.snd A_V.toOver.hom A_V.toOver.hom ≫ 𝟙 _ :=
            congrArg (pullback.snd A_V.toOver.hom A_V.toOver.hom ≫ ·) e.hom_inv_id
        _ = 𝟙 _ ≫ pullback.snd A_V.toOver.hom A_V.toOver.hom :=
            (Category.comp_id _).trans (Category.id_comp _).symm
  · apply pullback.hom_ext
    · calc (invP ≫ resAbelianProdHom A hVU) ≫ pullback.fst A_UV.toOver.hom A_UV.toOver.hom
          = invP ≫ (resAbelianProdHom A hVU ≫ pullback.fst A_UV.toOver.hom A_UV.toOver.hom) :=
            Category.assoc _ _ _
        _ = invP ≫ (pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ e.hom) :=
            congrArg (invP ≫ ·) hfst
        _ = (invP ≫ pullback.fst A_V.toOver.hom A_V.toOver.hom) ≫ e.hom :=
            (Category.assoc _ _ _).symm
        _ = (pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv) ≫ e.hom :=
            congrArg (· ≫ e.hom) (pullback.lift_fst _ _ _)
        _ = pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ (e.inv ≫ e.hom) := Category.assoc _ _ _
        _ = pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ 𝟙 _ :=
            congrArg (pullback.fst A_UV.toOver.hom A_UV.toOver.hom ≫ ·) e.inv_hom_id
        _ = 𝟙 _ ≫ pullback.fst A_UV.toOver.hom A_UV.toOver.hom :=
            (Category.comp_id _).trans (Category.id_comp _).symm
    · calc (invP ≫ resAbelianProdHom A hVU) ≫ pullback.snd A_UV.toOver.hom A_UV.toOver.hom
          = invP ≫ (resAbelianProdHom A hVU ≫ pullback.snd A_UV.toOver.hom A_UV.toOver.hom) :=
            Category.assoc _ _ _
        _ = invP ≫ (pullback.snd A_V.toOver.hom A_V.toOver.hom ≫ e.hom) :=
            congrArg (invP ≫ ·) hsnd
        _ = (invP ≫ pullback.snd A_V.toOver.hom A_V.toOver.hom) ≫ e.hom :=
            (Category.assoc _ _ _).symm
        _ = (pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ e.inv) ≫ e.hom :=
            congrArg (· ≫ e.hom) (pullback.lift_snd _ _ _)
        _ = pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ (e.inv ≫ e.hom) := Category.assoc _ _ _
        _ = pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ 𝟙 _ :=
            congrArg (pullback.snd A_UV.toOver.hom A_UV.toOver.hom ≫ ·) e.inv_hom_id
        _ = 𝟙 _ ≫ pullback.snd A_UV.toOver.hom A_UV.toOver.hom :=
            (Category.comp_id _).trans (Category.id_comp _).symm

lemma isPullback_resAbelianProdHom :
    let R' := Γ(S, V.1)
    let A_V := A.baseChange V.2.fromSpec
    let A_UV := (A.baseChange U.2.fromSpec).baseChange (resSpecMap hVU)
    let _ : (A_V.prod A_V).toScheme.Over (Spec (.of R')) := ⟨(A_V.prod A_V).toOver.hom⟩
    let _ : (A_UV.prod A_UV).toScheme.Over (Spec (.of R')) := ⟨(A_UV.prod A_UV).toOver.hom⟩
    IsPullback (resAbelianProdHom A hVU) ((A_V.prod A_V).toScheme ↘ Spec (.of R'))
      ((A_UV.prod A_UV).toScheme ↘ Spec (.of R'))
      (Spec.map (CommRingCat.ofHom (algebraMap R' R'))) := by
  intro R' A_V A_UV _ _
  have hid : Spec.map (CommRingCat.ofHom (algebraMap R' R')) = 𝟙 (Spec (.of R')) := by
    change Spec.map (𝟙 (CommRingCat.of R')) = 𝟙 _; exact Spec.map_id _
  rw [hid]
  have hw : resAbelianProdHom A hVU ≫ (A_UV.prod A_UV).toOver.hom = (A_V.prod A_V).toOver.hom := by
    have hs := abelianBaseChangeIso_hom_snd A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    have hf := abelianBaseChangeProdHom_fst A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    calc resAbelianProdHom A hVU ≫ (A_UV.prod A_UV).toOver.hom
        = (resAbelianProdHom A hVU ≫ pullback.fst A_UV.toOver.hom A_UV.toOver.hom) ≫
            A_UV.toOver.hom := (Category.assoc _ _ _).symm
      _ = (pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ (resAbelianIso A hVU).hom) ≫
            A_UV.toOver.hom := congrArg (· ≫ A_UV.toOver.hom) hf
      _ = pullback.fst A_V.toOver.hom A_V.toOver.hom ≫
            ((resAbelianIso A hVU).hom ≫ A_UV.toOver.hom) := Category.assoc _ _ _
      _ = (A_V.prod A_V).toOver.hom :=
            congrArg (pullback.fst A_V.toOver.hom A_V.toOver.hom ≫ ·) hs
  have _ : IsIso (resAbelianProdHom A hVU) := isIso_resAbelianProdHom A hVU
  refine IsPullback.of_iso (IsPullback.id_horiz (A_UV.prod A_UV).toOver.hom)
    (asIso (resAbelianProdHom A hVU)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) ?_ (by simp; rfl) (by simp)
  rw [Iso.refl_hom, Category.comp_id]
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ (A_UV.prod A_UV).toOver.hom)
        (asIso (resAbelianProdHom A hVU)).inv_hom_id.symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((asIso (resAbelianProdHom A hVU)).inv ≫ ·) hw)))

end BaseHelpers

section AffineRes

variable {S : Scheme.{0}} (A : AbelianScheme S) {U V : S.affineOpens} (hVU : V.1 ≤ U.1)

/-- Base-change identification `Γ(S, V) ⊗[Γ(S, U)] ω_{A_U} ≃ₗ[Γ(S, V)] ω_{A_V}`. -/
def affineHodgeOmegaResEquiv :
    let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    (Γ(S, V.1) ⊗[Γ(S, U.1)] abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)) ≃ₗ[Γ(S, V.1)]
      abelianHodgeOmega Γ(S, V.1) (A.baseChange V.2.fromSpec) :=
  let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  let A_U := A.baseChange U.2.fromSpec
  (abelianHodgeOmegaBaseChangeEquiv Γ(S, U.1) Γ(S, V.1) A_U).trans
    (abelianHodgeOmegaEquivOverId Γ(S, V.1) (resAbelianIso A hVU)
      (abelianBaseChangeIso_hom_snd A _ _ _ _ _ _ _)
      (abelianBaseChangeIso_zeroSection A _ _ _ _ _ _ _))

/-- Base-change identification `Γ(S, V) ⊗[Γ(S, U)] Lie(A_U) ≃ₗ[Γ(S, V)] Lie(A_V)`. -/
def affineLieAlgResEquiv (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    (Γ(S, V.1) ⊗[Γ(S, U.1)] lieAlg Γ(S, U.1) (A.baseChange U.2.fromSpec)) ≃ₗ[Γ(S, V.1)]
      lieAlg Γ(S, V.1) (A.baseChange V.2.fromSpec) :=
  let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  let A_U := A.baseChange U.2.fromSpec
  have _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g U.2.fromSpec
  have ⟨hFin, hProj, _⟩ := finite_projective_abelianHodgeOmega Γ(S, U.1) A_U g
  let _ : Module.Finite Γ(S, U.1) (abelianHodgeOmega Γ(S, U.1) A_U) := hFin
  let _ : Module.Projective Γ(S, U.1) (abelianHodgeOmega Γ(S, U.1) A_U) := hProj
  (dualBaseChangeEquiv Γ(S, U.1) Γ(S, V.1) (abelianHodgeOmega Γ(S, U.1) A_U)).trans
    (affineHodgeOmegaResEquiv A hVU).symm.dualMap

private lemma dualMap_trans {R : Type} [CommRing R] {M₁ M₂ M₃ : Type}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (e₁ : M₁ ≃ₗ[R] M₂) (e₂ : M₂ ≃ₗ[R] M₃) (φ : Module.Dual R M₁) :
    (e₁.trans e₂).symm.dualMap φ = e₂.symm.dualMap (e₁.symm.dualMap φ) := by
  ext m
  simp [LinearEquiv.dualMap_apply]

lemma affineLieAlgResEquiv_apply (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (x : let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
      Γ(S, V.1) ⊗[Γ(S, U.1)] lieAlg Γ(S, U.1) (A.baseChange U.2.fromSpec)) :
    let _ : Algebra Γ(S, U.1) Γ(S, V.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let _ : SmoothOfRelativeDimension g (A.baseChange U.2.fromSpec).toOver.hom :=
      smooth_baseChange A g U.2.fromSpec
    affineLieAlgResEquiv A hVU g x =
      lieAlgEquivOverId Γ(S, V.1) (resAbelianIso A hVU)
        (abelianBaseChangeIso_hom_snd A _ _ _ _ _ _ _)
        (abelianBaseChangeIso_zeroSection A _ _ _ _ _ _ _)
        (lieAlgBaseChangeEquiv Γ(S, U.1) Γ(S, V.1) (A.baseChange U.2.fromSpec) g x) := by
  intro _ _
  have ⟨hFin, hProj, _⟩ :=
    finite_projective_abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec) g
  have : Module.Finite Γ(S, U.1) (abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)) := hFin
  have : Module.Projective Γ(S, U.1) (abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)) := hProj
  dsimp only [affineLieAlgResEquiv, affineHodgeOmegaResEquiv, lieAlgEquivOverId,
    lieAlgBaseChangeEquiv, LinearEquiv.trans_apply]
  have hfin : ∀ (F₁ F₂ : Module.Finite Γ(S, U.1)
        (abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)))
      (P₁ P₂ : Module.Projective Γ(S, U.1)
        (abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec))),
      @dualBaseChangeEquiv Γ(S, U.1) Γ(S, V.1) _ _ _ _ _ _ F₁ P₁ x =
        @dualBaseChangeEquiv Γ(S, U.1) Γ(S, V.1) _ _ _ _ _ _ F₂ P₂ x := by
    intro F₁ F₂ P₁ P₂; cases Subsingleton.elim F₁ F₂; cases Subsingleton.elim P₁ P₂; rfl
  refine (dualMap_trans _ _ _).trans ?_
  apply congrArg; apply congrArg; exact hfin _ _ _ _

end AffineRes

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
