module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Complex Evaluation of `dzWedge` & `hodgeAlternatingWedge` (`ChartHodgeEval`)

Evaluates `dzWedge` (to `1`) and `hodgeAlternatingWedge B g ω` (to the Jacobian matrix
determinant in `cotangentBasis u h0 g hg`) under `hodgeLinePowComplexEval u h0 g hg 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F]

private lemma rightUnitor_inv_tensorPowOne {C : Type*} [Category C] [MonoidalCategory C]
    {L : C} (ψ : L ≅ 𝟙_ C) :
    (ρ_ L).inv ≫ (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom = ψ.hom := by
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
    TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_succ_hom, TauCeti.tensorPowUnitIso_zero,
    Iso.refl_hom, Category.comp_id]
  rw [unitors_equal]
  rw [tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- `hodgeLinePowComplexEval u h0 g hg 1` evaluates `((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤)`
of `dzWedge u h0 g hg` to `1`. -/
lemma hodgeLinePowComplexEval_dzWedge
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left) :
    hodgeLinePowComplexEval u h0 g hg 1
      (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) (dzWedge u h0 g hg)) = 1 := by
  let ψ := (hodgeLineComplexIso u h0 g hg).symm
  have hcomp : (ρ_ (hodgeLine ℂ B g)).inv ≫
      (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom = ψ.hom :=
    rightUnitor_inv_tensorPowOne ψ
  have hdz : ψ.hom.hom.app ⊤ (dzWedge u h0 g hg) = (1 : Γ(Spec (.of ℂ), ⊤)) := by
    dsimp only [ψ, Iso.symm_hom]
    have hev : (hodgeLineComplexIso u h0 g hg).hom.hom.app ⊤ (1 : Γ(Spec (.of ℂ), ⊤)) =
        dzWedge u h0 g hg := by
      change (hodgeLineTrivMor u h0 g hg).val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) = _
      dsimp only [hodgeLineTrivMor]
      erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
      have hsec : (((hodgeLine ℂ B g).obj.sectionsEquivTop).symm
            (dzWedge u h0 g hg)).eval (op ⊤) = dzWedge u h0 g hg :=
        ((hodgeLine ℂ B g).obj.sectionsEquivTop_apply _).symm.trans
          ((hodgeLine ℂ B g).obj.sectionsEquivTop.apply_symm_apply _)
      change (1 : Γ(Spec (.of ℂ), ⊤)) •
          (((hodgeLine ℂ B g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤) =
        dzWedge u h0 g hg
      rw [hsec]; erw [one_smul]
    erw [← hev, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    have hid : (hodgeLineComplexIso u h0 g hg).hom.hom ≫
        (hodgeLineComplexIso u h0 g hg).inv.hom = 𝟙 _ := by
      change ((hodgeLineComplexIso u h0 g hg).hom ≫ (hodgeLineComplexIso u h0 g hg).inv).hom = _
      rw [Iso.hom_inv_id]; rfl
    rw [hid, Scheme.Modules.Hom.id_app]
    rfl
  have happ : (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom.app ⊤
      (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) (dzWedge u h0 g hg)) =
      (1 : Γ(Spec (.of ℂ), ⊤)) := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    have hcomp' := congrArg (·.hom) hcomp
    rw [ObjectProperty.FullSubcategory.comp_hom] at hcomp'
    rw [hcomp']
    exact hdz
  change fromUnitSpecℂ (((TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom.app ⊤)
    (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) (dzWedge u h0 g hg))) = 1
  rw [happ, ← (toSpecℂ ⊤).map_one]
  erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
  exact fromSpecℂTop_toSpecℂ 1

/-- `hodgeLinePowComplexEval u h0 g hg 1` evaluates `((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤)`
of `hodgeAlternatingWedge B g ω` to the Jacobian determinant in `cotangentBasis u h0 g hg`. -/
theorem hodgeLinePowComplexEval_hodgeAlternatingWedge
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left)
    (ω : Fin g → Γ(cotangentAtZero B, ⊤)) :
    hodgeLinePowComplexEval u h0 g hg 1
        (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) (hodgeAlternatingWedge B g ω)) =
      Matrix.det (Matrix.of fun (i j : Fin g) ↦
        fromUnitSpecℂ ((uniformisationCotangentHom u h0
          (Pi.single ((Fintype.equivFinOfCardEq hg).symm i) 1)).app ⊤ (ω j))) := by
  let _ : Module ℂ Γ((hodgeLine ℂ B g).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (hodgeLine ℂ B g).obj
  let _ : Module ℂ Γ((hodgeLinePow ℂ B g 1).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (hodgeLinePow ℂ B g 1).obj
  have hw := alternatingMap_eq_det_smul (cotangentBasis u h0 g hg) (hodgeAlternatingWedge B g) ω
  rw [hodgeAlternatingWedge_basis u h0 g hg] at hw
  rw [hw]
  have hsmul₁ := Scheme.Modules.base_smul_globalSections ℂ (Spec (.of ℂ)) (hodgeLine ℂ B g).obj
    ((cotangentBasis u h0 g hg).det ω) (dzWedge u h0 g hg)
  have hsmul₂ := Scheme.Modules.base_smul_globalSections ℂ (Spec (.of ℂ)) (hodgeLinePow ℂ B g 1).obj
    ((cotangentBasis u h0 g hg).det ω)
    (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) (dzWedge u h0 g hg))
  change (hodgeLinePowComplexEval u h0 g hg 1)
    (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤)
      ((cotangentBasis u h0 g hg).det ω • dzWedge u h0 g hg)) = _
  rw [hsmul₁, ((ρ_ (hodgeLine ℂ B g)).inv.hom).app_smul, ← hsmul₂,
    LinearEquiv.map_smul, smul_eq_mul, hodgeLinePowComplexEval_dzWedge, mul_one,
    Module.Basis.det_apply]
  rfl

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
