module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingActFun
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Affine-Preimage Extensionality and Monoidal Action Helpers

Provides `hom_eq_zero_of_app_eq_zero_on_affine_preimages`,
`epi_of_app_surjective_on_affine_preimages`, `actℱ_comp_trℱ`, and the canonical `pushℰ f`-module
action `actE` on `(pushforward f).obj E` needed for relative duality.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open MonoidalClosed Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

section AffinePreimageExtensionality

private lemma iSup_preimage_affineOpens_eq_top {X P : Scheme.{0}} (f : X ⟶ P) :
    (⨆ U : P.affineOpens, f ⁻¹ᵁ U.val) = ⊤ := by
  refine le_antisymm le_top fun x _ ↦ ?_
  have hx : f.base x ∈ ⨆ U : P.affineOpens, U.val := by
    rw [iSup_affineOpens_eq_top P]; trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, hU⟩

lemma hom_eq_zero_of_app_eq_zero_on_affine_preimages {X P : Scheme.{0}} (f : X ⟶ P) [IsFinite f]
    {A B : X.Modules} [A.IsQuasicoherent] (η : A ⟶ B)
    (hη : ∀ U : P.Opens, IsAffineOpen U → η.app (f ⁻¹ᵁ U) = 0) :
    η = 0 := by
  refine hom_ext_of_iSup_eq_top (fun U : P.affineOpens ↦ f ⁻¹ᵁ U.val)
    (iSup_preimage_affineOpens_eq_top f) fun U ↦ ?_
  have hV : IsAffineOpen (f ⁻¹ᵁ U.val) := U.property.preimage f
  have h0_fromSpec : (restrictFunctor hV.fromSpec).map η = 0 := by
    let : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
    let : ((restrictFunctor hV.fromSpec).obj A).IsQuasicoherent := inferInstance
    apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective
      ((restrictFunctor hV.fromSpec).obj A) ((restrictFunctor hV.fromSpec).obj B)).1
    rw [Functor.map_zero]
    apply ModuleCat.hom_ext
    ext x
    have hx : (x : Γ((restrictFunctor hV.fromSpec).obj A, ⊤)) =
        (A.fromSpecSectionsEquiv hV) ((A.fromSpecSectionsEquiv hV).symm x) :=
      ((A.fromSpecSectionsEquiv hV).apply_symm_apply x).symm
    change ((restrictFunctor hV.fromSpec).map η).app ⊤ x = 0
    rw [hx, Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hη U.val U.property,
      AddCommGrpCat.zero_apply, map_zero]
  have h1 : (restrictFunctor (hV.isoSpec.hom ≫ hV.fromSpec)).map η = 0 := by
    let e := (restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app
    have hnat := ((restrictFunctorComp hV.isoSpec.hom hV.fromSpec).hom.naturality η)
    have hL : (restrictFunctor hV.isoSpec.hom).map ((restrictFunctor hV.fromSpec).map η) = 0 := by
      rw [h0_fromSpec, Functor.map_zero]
    change (restrictFunctor (hV.isoSpec.hom ≫ hV.fromSpec)).map η ≫ (e B).hom =
      (e A).hom ≫ (restrictFunctor hV.isoSpec.hom).map ((restrictFunctor hV.fromSpec).map η) at hnat
    rw [hL, Limits.comp_zero] at hnat
    let : IsIso (e B).hom := inferInstance
    exact (cancel_mono (e B).hom).mp (hnat.trans Limits.zero_comp.symm)
  have heq : (f ⁻¹ᵁ U.val).ι = hV.isoSpec.hom ≫ hV.fromSpec := hV.isoSpec_hom_fromSpec.symm
  have hnat := (restrictFunctorCongr heq).hom.naturality η
  change (restrictFunctor (f ⁻¹ᵁ U.val).ι).map η ≫ (restrictFunctorCongr heq).hom.app B =
    (restrictFunctorCongr heq).hom.app A ≫
      (restrictFunctor (hV.isoSpec.hom ≫ hV.fromSpec)).map η at hnat
  rw [h1, Limits.comp_zero] at hnat
  let : IsIso ((restrictFunctorCongr heq).hom.app B) := inferInstance
  exact (cancel_mono ((restrictFunctorCongr heq).hom.app B)).mp (hnat.trans Limits.zero_comp.symm)

lemma epi_of_app_surjective_on_affine_preimages {X P : Scheme.{0}} (f : X ⟶ P) [IsFinite f]
    {A B : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent] (φ : A ⟶ B)
    (hφ : ∀ U : P.Opens, IsAffineOpen U → Function.Surjective (φ.app (f ⁻¹ᵁ U))) :
    Epi φ := by
  have hπ : Limits.cokernel.π φ = 0 := by
    refine hom_eq_zero_of_app_eq_zero_on_affine_preimages f (Limits.cokernel.π φ) fun U hU ↦ ?_
    have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
    let eCok := sectionsCokernelEquiv φ hV
    ext b
    apply eCok.injective
    have hpi : eCok ((Limits.cokernel.π φ).app (f ⁻¹ᵁ U) b) =
        Submodule.Quotient.mk (b : (sectionsFunctor (f ⁻¹ᵁ U)).obj B) :=
      sectionsCokernelEquiv_π_app φ hV b
    rw [hpi, AddCommGrpCat.zero_apply, map_zero]
    erw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨a, ha⟩ := hφ U hU b
    exact ⟨a, ha⟩
  refine ⟨fun {Z} u v huv ↦ ?_⟩
  have hsub : φ ≫ (u - v) = 0 := by rw [Preadditive.comp_sub, huv, sub_self]
  have hfac : u - v = Limits.cokernel.π φ ≫ Limits.cokernel.desc φ (u - v) hsub :=
    (Limits.cokernel.π_desc φ (u - v) hsub).symm
  rw [hπ, Limits.zero_comp, sub_eq_zero] at hfac
  exact hfac

end AffinePreimageExtensionality

section MonoidalTraceAndAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

lemma actℱ_comp_trℱ {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) :
    actℱ f ω ≫ trℱ f ω = (ihom.ev (pushℰ f)).app ω := by
  let E := pushℰ f; let F := relℱ f ω
  have hev (A : P.Modules) (g : A ⟶ F) :
      ((ihom.adjunction E).homEquiv A ω).symm g = E ◁ g ≫ (ihom.ev E).app ω := by
    rw [Adjunction.homEquiv_counit]; rfl
  have hact : E ◁ actℱ f ω ≫ (ihom.ev E).app ω =
      (α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω := by
    have := ((ihom.adjunction E).homEquiv (E ⊗ F) ω).symm_apply_apply
      ((α_ E E F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω)
    rw [hev] at this
    exact this
  have htri : (λ_ (E ⊗ F)).inv ≫ (α_ (𝟙_ P.Modules) E F).inv = (λ_ E).inv ▷ F :=
    (leftUnitor_inv_tensor_id E F).symm.trans (tensorHom_id (λ_ E).inv F)
  calc actℱ f ω ≫ (λ_ F).inv ≫ (oneℰ f ▷ F) ≫ (ihom.ev E).app ω
      = (actℱ f ω ≫ (λ_ F).inv) ≫ (oneℰ f ▷ F) ≫ (ihom.ev E).app ω := by
          simp only [Category.assoc]
    _ = (λ_ (E ⊗ F)).inv ≫ ((𝟙_ P.Modules ◁ actℱ f ω) ≫ (oneℰ f ▷ F)) ≫ (ihom.ev E).app ω := by
          change actℱ f ω ≫ (λ_ F).inv ≫ (oneℰ f ▷ F) ≫ (ihom.ev E).app ω = _
          rw [← Category.assoc (actℱ f ω), leftUnitor_inv_naturality]; simp only [Category.assoc]
          rfl
    _ = (λ_ (E ⊗ F)).inv ≫ (oneℰ f ▷ (E ⊗ F)) ≫ (E ◁ actℱ f ω) ≫ (ihom.ev E).app ω := by
          rw [whisker_exchange]; rfl
    _ = (λ_ (E ⊗ F)).inv ≫ (oneℰ f ▷ (E ⊗ F) ≫ (α_ E E F).inv) ≫ (mulℰ f ▷ F) ≫
          (ihom.ev E).app ω := by
          rw [hact]; simp only [Category.assoc]
    _ = ((λ_ (E ⊗ F)).inv ≫ (α_ (𝟙_ P.Modules) E F).inv) ≫
          ((oneℰ f ▷ E) ▷ F) ≫ (mulℰ f ▷ F) ≫ (ihom.ev E).app ω := by
          rw [associator_inv_naturality_left]; simp only [Category.assoc]
    _ = (((λ_ E).inv ≫ (oneℰ f ▷ E) ≫ mulℰ f) ▷ F) ≫ (ihom.ev E).app ω := by
          rw [htri]; simp only [Category.assoc, comp_whiskerRight]
    _ = (ihom.ev E).app ω := by
          rw [show (oneℰ f ▷ E) ≫ mulℰ f = (λ_ E).hom from
            MonObj.one_mul (X := f.pushforwardStructureAlgebra.X),
            Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

def actE {X P : Scheme.{0}} (f : X ⟶ P) (E : X.Modules) :
    pushℰ f ⊗ (pushforward f).obj E ⟶ (pushforward f).obj E :=
  μ (pushforward f) (𝟙_ X.Modules) E ≫ (pushforward f).map (λ_ E).hom

lemma actE_one {X P : Scheme.{0}} (f : X ⟶ P) (E : X.Modules) :
    (λ_ ((pushforward f).obj E)).inv ≫ (oneℰ f ▷ (pushforward f).obj E) ≫ actE f E =
      𝟙 ((pushforward f).obj E) := by
  have hl := Functor.LaxMonoidal.left_unitality (pushforward f) E
  change (λ_ ((pushforward f).obj E)).hom =
    (oneℰ f ▷ (pushforward f).obj E) ≫ actE f E at hl
  rw [← hl, Iso.inv_hom_id]

lemma actE_assoc {X P : Scheme.{0}} (f : X ⟶ P) (E : X.Modules) :
    (pushℰ f ◁ actE f E) ≫ actE f E =
      (α_ (pushℰ f) (pushℰ f) ((pushforward f).obj E)).inv ≫
        (mulℰ f ▷ (pushforward f).obj E) ≫ actE f E := by
  have hμR : ((pushforward f).obj (𝟙_ X.Modules) ◁ (pushforward f).map (λ_ E).hom) ≫
        μ (pushforward f) (𝟙_ X.Modules) E =
      μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules ⊗ E) ≫
        (pushforward f).map (𝟙_ X.Modules ◁ (λ_ E).hom) := by
    have hn := μ_natural (pushforward f) (𝟙 (𝟙_ X.Modules)) (λ_ E).hom
    rw [(pushforward f).map_id, id_tensorHom, id_tensorHom] at hn
    exact hn
  have hμL : ((pushforward f).map (λ_ (𝟙_ X.Modules)).hom ▷ (pushforward f).obj E) ≫
        μ (pushforward f) (𝟙_ X.Modules) E =
      μ (pushforward f) (𝟙_ X.Modules ⊗ 𝟙_ X.Modules) E ≫
        (pushforward f).map ((λ_ (𝟙_ X.Modules)).hom ▷ E) := by
    have hn := μ_natural (pushforward f) (λ_ (𝟙_ X.Modules)).hom (𝟙 E)
    rw [(pushforward f).map_id, tensorHom_id, tensorHom_id] at hn
    exact hn
  have hassoc := Functor.LaxMonoidal.associativity (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules) E
  have hcoh : (α_ (𝟙_ X.Modules) (𝟙_ X.Modules) E).inv ≫
        ((λ_ (𝟙_ X.Modules)).hom ▷ E) ≫ (λ_ E).hom =
      (𝟙_ X.Modules ◁ (λ_ E).hom) ≫ (λ_ E).hom := by
    rw [unitors_equal, ← triangle (𝟙_ X.Modules) E, ← Category.assoc, Iso.inv_hom_id_assoc]
  have hmul_def : mulℰ f = μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
      (pushforward f).map (λ_ (𝟙_ X.Modules)).hom := rfl
  have h5 : (α_ ((pushforward f).obj (𝟙_ X.Modules)) ((pushforward f).obj (𝟙_ X.Modules))
        ((pushforward f).obj E)).inv ≫
      (μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules) ▷ (pushforward f).obj E) ≫
        μ (pushforward f) (𝟙_ X.Modules ⊗ 𝟙_ X.Modules) E ≫
          (pushforward f).map (α_ (𝟙_ X.Modules) (𝟙_ X.Modules) E).hom =
      ((pushforward f).obj (𝟙_ X.Modules) ◁ μ (pushforward f) (𝟙_ X.Modules) E) ≫
        μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules ⊗ E) := by
    rw [hassoc, Iso.inv_hom_id_assoc]
  change ((pushforward f).obj (𝟙_ X.Modules) ◁ actE f E) ≫ actE f E =
    (α_ ((pushforward f).obj (𝟙_ X.Modules)) ((pushforward f).obj (𝟙_ X.Modules))
      ((pushforward f).obj E)).inv ≫ (mulℰ f ▷ (pushforward f).obj E) ≫ actE f E
  calc ((pushforward f).obj (𝟙_ X.Modules) ◁ actE f E) ≫ actE f E
      = ((pushforward f).obj (𝟙_ X.Modules) ◁ μ (pushforward f) (𝟙_ X.Modules) E) ≫
          (((pushforward f).obj (𝟙_ X.Modules) ◁ (pushforward f).map (λ_ E).hom) ≫
            μ (pushforward f) (𝟙_ X.Modules) E) ≫ (pushforward f).map (λ_ E).hom := by
          simp only [actE, whiskerLeft_comp, Category.assoc]
    _ = (((pushforward f).obj (𝟙_ X.Modules) ◁ μ (pushforward f) (𝟙_ X.Modules) E) ≫
          μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules ⊗ E)) ≫
            (pushforward f).map ((𝟙_ X.Modules ◁ (λ_ E).hom) ≫ (λ_ E).hom) := by
          rw [hμR]; simp only [Category.assoc, (pushforward f).map_comp]
    _ = (α_ ((pushforward f).obj (𝟙_ X.Modules)) ((pushforward f).obj (𝟙_ X.Modules))
          ((pushforward f).obj E)).inv ≫
          (μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules) ▷ (pushforward f).obj E) ≫
            (μ (pushforward f) (𝟙_ X.Modules ⊗ 𝟙_ X.Modules) E ≫
              (pushforward f).map ((λ_ (𝟙_ X.Modules)).hom ▷ E)) ≫
                (pushforward f).map (λ_ E).hom := by
          rw [← h5, ← hcoh]
          simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
    _ = (α_ ((pushforward f).obj (𝟙_ X.Modules)) ((pushforward f).obj (𝟙_ X.Modules))
          ((pushforward f).obj E)).inv ≫
          (μ (pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules) ▷ (pushforward f).obj E) ≫
            (((pushforward f).map (λ_ (𝟙_ X.Modules)).hom ▷ (pushforward f).obj E) ≫
              μ (pushforward f) (𝟙_ X.Modules) E) ≫ (pushforward f).map (λ_ E).hom := by
          rw [hμL]
    _ = (α_ ((pushforward f).obj (𝟙_ X.Modules)) ((pushforward f).obj (𝟙_ X.Modules))
          ((pushforward f).obj E)).inv ≫ (mulℰ f ▷ (pushforward f).obj E) ≫ actE f E := by
          rw [hmul_def, comp_whiskerRight]; simp only [actE, Category.assoc]

lemma actE_app_μSec {X P : Scheme.{0}} (f : X ⟶ P) (E : X.Modules) (U : P.Opens)
    (a : Γ(X, f ⁻¹ᵁ U)) (e : Γ(E, f ⁻¹ᵁ U)) :
    (actE f E).app U (μSec U (pushℰ f) ((pushforward f).obj E)
      (toPushℰ f U a ⊗ₜ[Γ(P, U)] (e : Γ((pushforward f).obj E, U)))) = a • e := by
  have hto : toPushℰ f U a = (a : Γ(X, f ⁻¹ᵁ U)) :=
    f.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply U a
  have hμ : (μ (pushforward f) (𝟙_ X.Modules) E).app U
      (μSec U (pushℰ f) ((pushforward f).obj E)
        (toPushℰ f U a ⊗ₜ[Γ(P, U)] (e : Γ((pushforward f).obj E, U)))) =
      μSec (f ⁻¹ᵁ U) (𝟙_ X.Modules) E (a ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] e) := by
    erw [SheafOfModules.pushforward_μ_app_tmul f.toRingCatSheafHom (𝟙_ X.Modules) E (op U)
      (toPushℰ f U a) e, hto]
    rfl
  have hact : (actE f E).app U (μSec U (pushℰ f) ((pushforward f).obj E)
      (toPushℰ f U a ⊗ₜ[Γ(P, U)] (e : Γ((pushforward f).obj E, U)))) =
      (λ_ E).hom.app (f ⁻¹ᵁ U) (μSec (f ⁻¹ᵁ U) (𝟙_ X.Modules) E (a ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] e)) := by
    change ((pushforward f).map (λ_ E).hom).app U ((μ (pushforward f) (𝟙_ X.Modules) E).app U _) = _
    rw [hμ]
    rfl
  exact hact.trans (sectionsFunctor_left_unitality_tmul (f ⁻¹ᵁ U) E a e)

end MonoidalTraceAndAction

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
