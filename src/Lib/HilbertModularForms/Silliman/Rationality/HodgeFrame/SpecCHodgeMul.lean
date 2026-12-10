module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorMulEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorPowEval
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.TypeStar

/-!
# Complex Hodge-Frame Evaluation of Tensor Arithmetic on `Spec ℂ` (`SpecCHodgeMul`)

1. `fromUnitSpecℂ_one`, `fromUnitSpecℂ_mul`: `fromUnitSpecℂ` is a ring homomorphism on
   `Γ(Spec (.of ℂ), ⊤)`.
2. `hodgeLinePowComplexEval_tensorPowAddIso_mulSections` &
   `hodgeLinePowComplexEval_tensorPowMulIso_sectionTensorPow`: complex Hodge-frame evaluation on
   `Spec (.of ℂ)` converts `mulSections` and `sectionTensorPow` into multiplication and powers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section SpecCHodgeMul

variable {F : Type} [Field F] [NumberField F]

lemma fromUnitSpecℂ_one : fromUnitSpecℂ ((1 : Γ(Spec (.of ℂ), ⊤)) : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) = 1 := by
  erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply,
    show (1 : Γ(Spec (.of ℂ), ⊤)) = toSpecℂ ⊤ 1 from (map_one (toSpecℂ ⊤ : ℂ →+* _)).symm,
    fromSpecℂTop_toSpecℂ]

lemma fromUnitSpecℂ_mul (x y : Γ(Spec (.of ℂ), ⊤)) :
    fromUnitSpecℂ ((x * y : Γ(Spec (.of ℂ), ⊤)) : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) =
      fromUnitSpecℂ (x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) *
        fromUnitSpecℂ (y : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) := by
  have heq : ∀ z : Γ(Spec (.of ℂ), ⊤),
      z = toSpecℂ ⊤ (fromUnitSpecℂ (z : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) := by
    intro z
    erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
    change z = ((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom
      ((Scheme.ΓSpecIso (.of ℂ)).inv.hom (fromSpecℂTop z))
    have hs : (Scheme.ΓSpecIso (.of ℂ)).inv.hom (fromSpecℂTop z) = z := by
      change (Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom z) = z
      exact (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply z
    rw [hs, Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
      (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
  nth_rw 1 [heq x, heq y]
  rw [← map_mul (toSpecℂ ⊤)]
  erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply,
    fromSpecℂTop_toSpecℂ]

lemma inv_comp_of_iso_eq {C : Type*} [Category C] {X₁ X₂ Y₁ Y₂ : C}
    (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) (f : X₁ ≅ Y₁) (g : X₂ ≅ Y₂)
    (h : f.hom ≫ e₂.hom = e₁.hom ≫ g.hom) :
    e₁.inv ≫ f.hom = g.hom ≫ e₂.inv := by
  rw [← cancel_epi e₁.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

lemma hodgeLinePowComplexEval_zero_one
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left) :
    hodgeLinePowComplexEval u h0 g hg 0
      ((1 : Γ(Spec (.of ℂ), ⊤)) : Γ((hodgeLinePow ℂ B g 0).obj, ⊤)) = 1 := by
  change fromUnitSpecℂ (((TauCeti.tensorPowMapIso (hodgeLineComplexIso u h0 g hg).symm 0 ≪≫
    TauCeti.tensorPowUnitIso 0).hom.hom.app ⊤)
    ((1 : Γ(Spec (.of ℂ), ⊤)) : Γ((hodgeLinePow ℂ B g 0).obj, ⊤))) = 1
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero,
    TauCeti.tensorPowUnitIso_zero, Iso.refl_hom, Category.comp_id]
  erw [Scheme.Modules.Hom.id_app]
  exact fromUnitSpecℂ_one

lemma hodgeLinePowComplexEval_tensorPowAddIso_mulSections
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left)
    (a b : ℕ) (ξ₁ : Γ((hodgeLinePow ℂ B g a).obj, ⊤))
    (ξ₂ : Γ((hodgeLinePow ℂ B g b).obj, ⊤)) :
    hodgeLinePowComplexEval u h0 g hg (a + b)
        ((tensorPowAddIso (hodgeLine ℂ B g) a b).inv.hom.app ⊤
          (mulSections (hodgeLinePow ℂ B g a).obj (hodgeLinePow ℂ B g b).obj ⊤ ξ₁ ξ₂)) =
      hodgeLinePowComplexEval u h0 g hg a ξ₁ * hodgeLinePowComplexEval u h0 g hg b ξ₂ := by
  let L := hodgeLine ℂ B g
  let ψ := (hodgeLineComplexIso u h0 g hg).symm
  let φ : ∀ n : ℕ, hodgeLinePow ℂ B g n ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    fun n ↦ TauCeti.tensorPowMapIso ψ n ≪≫ TauCeti.tensorPowUnitIso n
  have h1 := tensorPowAddIso_natural ψ a b
  have h2 := tensorPowUnitIso_tensorPowAddIso (C := InvertibleSheaf (Spec (.of ℂ))) a b
  have hcomm : (tensorPowAddIso L a b).inv ≫ (φ (a + b)).hom =
      ((φ a).hom ⊗ₘ (φ b).hom) ≫ (λ_ (𝟙_ (InvertibleSheaf (Spec (.of ℂ))))).hom := by
    have hnat : (tensorPowAddIso L a b).inv ≫ (TauCeti.tensorPowMapIso ψ (a + b)).hom =
        ((TauCeti.tensorPowMapIso ψ a).hom ⊗ₘ (TauCeti.tensorPowMapIso ψ b).hom) ≫
          (tensorPowAddIso (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) a b).inv :=
      inv_comp_of_iso_eq (tensorPowAddIso L a b) (tensorPowAddIso _ a b)
        (TauCeti.tensorPowMapIso ψ (a + b))
        ((TauCeti.tensorPowMapIso ψ a) ⊗ᵢ (TauCeti.tensorPowMapIso ψ b)) h1
    have hu : (tensorPowAddIso (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) a b).inv ≫
          (TauCeti.tensorPowUnitIso (a + b)).hom =
        ((TauCeti.tensorPowUnitIso a).hom ⊗ₘ (TauCeti.tensorPowUnitIso b).hom) ≫
          (λ_ (𝟙_ (InvertibleSheaf (Spec (.of ℂ))))).hom := by
      rw [← h2, Iso.inv_hom_id_assoc]
    calc (tensorPowAddIso L a b).inv ≫ (φ (a + b)).hom
        = ((tensorPowAddIso L a b).inv ≫ (TauCeti.tensorPowMapIso ψ (a + b)).hom) ≫
            (TauCeti.tensorPowUnitIso (a + b)).hom := by
          simp only [φ, Iso.trans_hom, Category.assoc]
      _ = ((TauCeti.tensorPowMapIso ψ a).hom ⊗ₘ (TauCeti.tensorPowMapIso ψ b).hom) ≫
            ((tensorPowAddIso (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) a b).inv ≫
              (TauCeti.tensorPowUnitIso (a + b)).hom) := by
          rw [hnat, Category.assoc]
      _ = _ := by
          rw [hu, ← Category.assoc, tensorHom_comp_tensorHom]; rfl
  have happ := congrArg (fun f : (hodgeLinePow ℂ B g a ⊗ hodgeLinePow ℂ B g b) ⟶
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ↦
      f.hom.app ⊤ (mulSections (hodgeLinePow ℂ B g a).obj (hodgeLinePow ℂ B g b).obj ⊤ ξ₁ ξ₂))
    hcomm
  change fromUnitSpecℂ (((φ (a + b)).hom.hom.app ⊤)
    ((tensorPowAddIso L a b).inv.hom.app ⊤ (mulSections _ _ ⊤ ξ₁ ξ₂))) =
    fromUnitSpecℂ ((φ a).hom.hom.app ⊤ ξ₁) * fromUnitSpecℂ ((φ b).hom.hom.app ⊤ ξ₂)
  erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  change fromUnitSpecℂ (((tensorPowAddIso L a b).inv ≫ (φ (a + b)).hom).hom.app ⊤
    (mulSections _ _ ⊤ ξ₁ ξ₂)) = _
  rw [happ]
  change fromUnitSpecℂ (((λ_ (𝟙_ (Spec (.of ℂ)).Modules)).hom.app ⊤)
    ((((φ a).hom.hom ⊗ₘ (φ b).hom.hom).app ⊤)
      (mulSections (hodgeLinePow ℂ B g a).obj (hodgeLinePow ℂ B g b).obj ⊤ ξ₁ ξ₂))) = _
  rw [mulSections_natural]
  erw [leftUnitor_hom_app_mulSections_unit, fromUnitSpecℂ_mul]

lemma hodgeLinePowComplexEval_tensorPowMulIso_sectionTensorPow
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver] (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g)
    (u : Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left)
    (m r : ℕ) (ξ : Γ((hodgeLinePow ℂ B g m).obj, ⊤)) :
    hodgeLinePowComplexEval u h0 g hg (m * r)
        ((tensorPowMulIso (hodgeLine ℂ B g) m r).inv.hom.app ⊤
          (sectionTensorPow (hodgeLinePow ℂ B g m) r ξ)) =
      (hodgeLinePowComplexEval u h0 g hg m ξ) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero]
    simp only [tensorPowMulIso, Iso.refl_inv, sectionTensorPow_zero]
    erw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    exact hodgeLinePowComplexEval_zero_one g hg u h0
  | succ r ih =>
    let L := hodgeLine ℂ B g
    let Lm := hodgeLinePow ℂ B g m
    have hmul : (tensorPowMulIso L m (r + 1)).inv =
        (𝟙 Lm ⊗ₘ (tensorPowMulIso L m r).inv) ≫ (tensorPowAddIso L m (m * r)).inv ≫
          (eqToIso (congrArg (TauCeti.tensorPow L)
            ((Nat.mul_succ m r).trans (Nat.add_comm (m * r) m)))).inv := rfl
    have heq_eval : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
        (η : Γ((hodgeLinePow ℂ B g n₂).obj, ⊤)),
        hodgeLinePowComplexEval u h0 g hg n₁
          ((eqToIso (congrArg (TauCeti.tensorPow L) h)).inv.hom.app ⊤ η) =
          hodgeLinePowComplexEval u h0 g hg n₂ η := by
      intro n₁ n₂ h η; subst h; erw [Scheme.Modules.Hom.id_app]; rfl
    have hsec : sectionTensorPow Lm (r + 1) ξ =
        mulSections Lm.obj (TauCeti.tensorPow Lm r).obj ⊤ ξ (sectionTensorPow Lm r ξ) := by
      rw [sectionTensorPow_succ]
      exact Scheme.Modules.tmulRight_apply Lm.obj (sectionTensorPow Lm r ξ) ξ
    have htop := congrArg (fun f : Lm ⊗ TauCeti.tensorPow Lm r ⟶ TauCeti.tensorPow L (m * (r + 1)) ↦
      f.hom.app ⊤ (sectionTensorPow Lm (r + 1) ξ)) hmul
    change hodgeLinePowComplexEval u h0 g hg (m * (r + 1))
      ((tensorPowMulIso L m (r + 1)).inv.hom.app ⊤ (sectionTensorPow Lm (r + 1) ξ)) = _
    rw [htop]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    rw [heq_eval ((Nat.mul_succ m r).trans (Nat.add_comm (m * r) m)), hsec]
    have h_nat : ((𝟙 Lm.obj ⊗ₘ (tensorPowMulIso L m r).inv.hom).app ⊤)
        (mulSections Lm.obj (TauCeti.tensorPow Lm r).obj ⊤ ξ (sectionTensorPow Lm r ξ)) =
        mulSections Lm.obj (hodgeLinePow ℂ B g (m * r)).obj ⊤ ξ
          ((tensorPowMulIso L m r).inv.hom.app ⊤ (sectionTensorPow Lm r ξ)) := by
      rw [mulSections_natural]
      erw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    change hodgeLinePowComplexEval u h0 g hg (m + m * r)
      ((tensorPowAddIso L m (m * r)).inv.hom.app ⊤
        (((𝟙 Lm.obj ⊗ₘ (tensorPowMulIso L m r).inv.hom).app ⊤)
          (mulSections Lm.obj (TauCeti.tensorPow Lm r).obj ⊤ ξ (sectionTensorPow Lm r ξ)))) = _
    rw [h_nat, hodgeLinePowComplexEval_tensorPowAddIso_mulSections, ih, pow_succ']

end SpecCHodgeMul

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
