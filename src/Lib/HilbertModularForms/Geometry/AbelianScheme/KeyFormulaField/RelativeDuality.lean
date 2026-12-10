module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingSheaf
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjHomModule
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.RelativeDualityBase
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Relative Grothendieck-Serre Duality Adjunction for Finite Flat Pushforwards

Constructs the natural isomorphism `(E ⟶ dualizingSheaf f ω) ≃ₗ[L] ((pushforward f).obj E ⟶ ω)`
for any finite morphism `f : X ⟶ P` with `pushℰ f` finite locally free, any quasicoherent
`ω : P.Modules`, and any quasicoherent `E : X.Modules`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open MonoidalClosed Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

section RelativeDuality

def dualizingHomToPushforward {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) [IsFinite f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent]
    (E : X.Modules) : (E ⟶ dualizingSheaf f ω) →+ ((pushforward f).obj E ⟶ ω) where
  toFun θ := (pushforward f).map θ ≫ dualizingTrace f ω
  map_zero' := by rw [Functor.map_zero, Limits.zero_comp]
  map_add' θ₁ θ₂ := by rw [Functor.map_add, Preadditive.add_comp]

lemma dualizingHomToPushforward_injective {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [IsFinite f] [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent]
    (E : X.Modules) [E.IsQuasicoherent] :
    Function.Injective (dualizingHomToPushforward f ω E) := by
  refine (injective_iff_map_eq_zero _).mpr fun θ hθ ↦ ?_
  refine hom_eq_zero_of_app_eq_zero_on_affine_preimages f θ fun U _ ↦ ?_
  ext e
  rw [AddCommGrpCat.zero_apply]
  let : IsIso (dualizingComparison f ω) := isIso_dualizingComparison f ω
  let s : Γ(relℱ f ω, U) := (inv (dualizingComparison f ω)).app U (θ.app (f ⁻¹ᵁ U) e)
  have hs_comp : (dualizingComparison f ω).app U s = θ.app (f ⁻¹ᵁ U) e := by
    change ((inv (dualizingComparison f ω) ≫ dualizingComparison f ω).app U) (θ.app (f ⁻¹ᵁ U) e) = _
    rw [IsIso.inv_hom_id, Hom.id_app]
    rfl
  suffices hs0 : s = 0 by
    rw [← hs_comp, hs0, map_zero]
    rfl
  apply ((pushℰ f).ihomObjEquiv ω U).injective
  apply _root_.SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨⟨V, ⟨⟨⟩⟩, g⟩⟩
  ext m
  have hzero : ((pushℰ f).ihomObjEquiv ω U (0 : Γ(relℱ f ω, U))).val.app (op (Over.mk g)) m = 0 := by
    have hmap := (_root_.SheafOfModules.ihomObjEquiv_map_app
      (M := (pushℰ f : _root_.SheafOfModules P.ringCatSheaf))
      (N := (ω : _root_.SheafOfModules P.ringCatSheaf))
      (0 : Γ(relℱ f ω, U)) g (𝟙 V) m).symm
    rw [Category.id_comp] at hmap
    refine hmap.trans ?_
    erw [map_zero, ← _root_.SheafOfModules.ihom_ev_app_tmul _ _ V m 0,
      TensorProduct.tmul_zero, map_zero, map_zero]
    rfl
  change ((pushℰ f).ihomObjEquiv ω U s).val.app (op (Over.mk g)) m =
    ((pushℰ f).ihomObjEquiv ω U (0 : Γ(relℱ f ω, U))).val.app (op (Over.mk g)) m
  rw [hzero]
  let s' : Γ(relℱ f ω, V) := (relℱ f ω).presheaf.map g.op s
  let e' : Γ(E, f ⁻¹ᵁ V) := E.presheaf.map ((TopologicalSpace.Opens.map f.base).map g).op e
  let a : Γ(X, f ⁻¹ᵁ V) := (f.pushforwardStructureAlgebraSectionsRingEquiv V) m
  have hm : toPushℰ f V a = m := (f.pushforwardStructureAlgebraSectionsRingEquiv V).symm_apply_apply m
  have hs'_comp : (dualizingComparison f ω).app V s' = θ.app (f ⁻¹ᵁ V) e' := by
    have hnat := PresheafOfModules.naturality_apply (dualizingComparison f ω).val g.op s
    have hθnat := PresheafOfModules.naturality_apply θ.val
      ((TopologicalSpace.Opens.map f.base).map g).op e
    exact hnat.trans ((congrArg _ hs_comp).trans hθnat.symm)
  have hev : ((pushℰ f).ihomObjEquiv ω U s).val.app (op (Over.mk g)) m =
      (trℱ f ω).app V (actFun f ω V a s') := by
    have hmap := (_root_.SheafOfModules.ihomObjEquiv_map_app
      (M := (pushℰ f : _root_.SheafOfModules P.ringCatSheaf))
      (N := (ω : _root_.SheafOfModules P.ringCatSheaf)) s g (𝟙 V) m).symm
    rw [Category.id_comp] at hmap
    rw [hmap]
    erw [← _root_.SheafOfModules.ihom_ev_app_tmul _ _ V m s']
    have hact_ev := congrArg (fun φ : pushℰ f ⊗ relℱ f ω ⟶ ω ↦
        φ.app V (μSec V (pushℰ f) (relℱ f ω) (m ⊗ₜ[Γ(P, V)] s'))) (actℱ_comp_trℱ f ω)
    rw [Hom.comp_app, ConcreteCategory.comp_apply] at hact_ev
    change ((ihom.ev (pushℰ f)).app ω).app V (μSec V (pushℰ f) (relℱ f ω) (m ⊗ₜ[Γ(P, V)] s')) = _
    rw [← hact_ev, ← hm]
    rfl
  have htr : (trℱ f ω).app V (actFun f ω V a s') =
      ((pushforward f).map θ ≫ dualizingTrace f ω).app V (a • e') := by
    rw [← dualizingComparison_comp_dualizingTrace f ω, Hom.comp_app, ConcreteCategory.comp_apply,
      dualizingComparison_app_actFun, hs'_comp]
    change (dualizingTrace f ω).app V (a • θ.app (f ⁻¹ᵁ V) e') = _
    rw [← θ.app_smul]
    rfl
  have hθ' : (pushforward f).map θ ≫ dualizingTrace f ω = 0 := hθ
  rw [hev, htr, hθ']
  rfl

lemma dualizingHomToPushforward_surjective {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [IsFinite f] [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent]
    (E : X.Modules) [E.IsQuasicoherent] :
    Function.Surjective (dualizingHomToPushforward f ω E) := by
  intro ψ
  let F_E := (pushforward f).obj E
  let : F_E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward E f
  let adj := pullbackPushforwardAdjunction f
  let E_sheaf := pushℰ f; let F := relℱ f ω
  let psiTilde : F_E ⟶ F := ((ihom.adjunction E_sheaf).homEquiv F_E ω) (actE f E ≫ ψ)
  have hpsiTilde_ev : E_sheaf ◁ psiTilde ≫ (ihom.ev E_sheaf).app ω = actE f E ≫ ψ := by
    have := ((ihom.adjunction E_sheaf).homEquiv F_E ω).symm_apply_apply (actE f E ≫ ψ)
    rw [Adjunction.homEquiv_counit] at this
    exact this
  have hpsiTilde_act : actE f E ≫ psiTilde = (E_sheaf ◁ psiTilde) ≫ actℱ f ω := by
    apply ((ihom.adjunction E_sheaf).homEquiv (E_sheaf ⊗ F_E) ω).symm.injective
    have hev (A : P.Modules) (g : A ⟶ F) :
        ((ihom.adjunction E_sheaf).homEquiv A ω).symm g =
          E_sheaf ◁ g ≫ (ihom.ev E_sheaf).app ω := by
      rw [Adjunction.homEquiv_counit]; rfl
    have hact : E_sheaf ◁ actℱ f ω ≫ (ihom.ev E_sheaf).app ω =
        (α_ E_sheaf E_sheaf F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E_sheaf).app ω := by
      have := ((ihom.adjunction E_sheaf).homEquiv (E_sheaf ⊗ F) ω).symm_apply_apply
        ((α_ E_sheaf E_sheaf F).inv ≫ (mulℰ f ▷ F) ≫ (ihom.ev E_sheaf).app ω)
      rw [hev] at this
      exact this
    calc E_sheaf ◁ (actE f E ≫ psiTilde) ≫ (ihom.ev E_sheaf).app ω
        = (E_sheaf ◁ actE f E) ≫ (E_sheaf ◁ psiTilde ≫ (ihom.ev E_sheaf).app ω) := by
            simp only [whiskerLeft_comp, Category.assoc]
      _ = ((E_sheaf ◁ actE f E) ≫ actE f E) ≫ ψ := by rw [hpsiTilde_ev]; simp only [Category.assoc]
      _ = (α_ E_sheaf E_sheaf F_E).inv ≫ (mulℰ f ▷ F_E) ≫ actE f E ≫ ψ := by
            rw [actE_assoc]; rfl
      _ = (α_ E_sheaf E_sheaf F_E).inv ≫ (mulℰ f ▷ F_E) ≫
            E_sheaf ◁ psiTilde ≫ (ihom.ev E_sheaf).app ω := by
            rw [hpsiTilde_ev]
      _ = (α_ E_sheaf E_sheaf F_E).inv ≫ ((mulℰ f ▷ F_E) ≫ E_sheaf ◁ psiTilde) ≫
            (ihom.ev E_sheaf).app ω := by
            simp only [Category.assoc]
      _ = ((α_ E_sheaf E_sheaf F_E).inv ≫ ((E_sheaf ⊗ E_sheaf) ◁ psiTilde)) ≫
            (mulℰ f ▷ F) ≫ (ihom.ev E_sheaf).app ω := by
            rw [← whisker_exchange]; rfl
      _ = (E_sheaf ◁ E_sheaf ◁ psiTilde) ≫ (α_ E_sheaf E_sheaf F).inv ≫
            (mulℰ f ▷ F) ≫ (ihom.ev E_sheaf).app ω := by
            rw [← associator_inv_naturality_right]; simp only [Category.assoc]
      _ = E_sheaf ◁ ((E_sheaf ◁ psiTilde) ≫ actℱ f ω) ≫ (ihom.ev E_sheaf).app ω := by
            rw [whiskerLeft_comp, Category.assoc, hact]
  have hpsiTilde_smul (U : P.Opens) (a : Γ(X, f ⁻¹ᵁ U)) (e : Γ(E, f ⁻¹ᵁ U)) :
      psiTilde.app U (a • e) = actFun f ω U a (psiTilde.app U e) := by
    rw [← actE_app_μSec f E U a e]
    change (actE f E ≫ psiTilde).app U
        (μSec U E_sheaf F_E (toPushℰ f U a ⊗ₜ[Γ(P, U)] (e : Γ(F_E, U)))) = _
    rw [hpsiTilde_act, Hom.comp_app, ConcreteCategory.comp_apply]
    erw [sectionsFunctor_μ_natural_right]
    rfl
  let thetaTilde : (Scheme.Modules.pullback f).obj F_E ⟶ dualizingSheaf f ω :=
    (Scheme.Modules.pullback f).map psiTilde ≫ Limits.cokernel.π (act₁ f ω - act₂ f ω)
  let ε : (Scheme.Modules.pullback f).obj F_E ⟶ E := adj.counit.app E
  have hε_epi : Epi ε := epi_of_app_surjective_on_affine_preimages f ε fun U _ e ↦ by
    refine ⟨f.pullbackSections F_E U e, ?_⟩
    rw [← pullbackPushforwardAdjunction_homEquiv_app_apply f ε U e,
      Adjunction.homEquiv_unit, adj.right_triangle_components]
    rfl
  have hker : Limits.kernel.ι ε ≫ thetaTilde = 0 := by
    let : (Limits.kernel ε).IsQuasicoherent := inferInstance
    refine hom_eq_zero_of_app_eq_zero_on_affine_preimages f (Limits.kernel.ι ε ≫ thetaTilde)
      fun U hU ↦ ?_
    have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
    let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    let eFE := extendScalarsSectionsEquiv f F_E hU hV
    let πD := Limits.cokernel.π (act₁ f ω - act₂ f ω)
    let viaE (w : Γ((Scheme.Modules.pullback f).obj F_E, f ⁻¹ᵁ U)) :
        Γ(dualizingSheaf f ω, f ⁻¹ᵁ U) :=
      πD.app (f ⁻¹ᵁ U) (f.pullbackSections F U (psiTilde.app U (ε.app (f ⁻¹ᵁ U) w)))
    have hviaE_add (w₁ w₂ : Γ((Scheme.Modules.pullback f).obj F_E, f ⁻¹ᵁ U)) :
        viaE (w₁ + w₂) = viaE w₁ + viaE w₂ := by
      dsimp only [viaE]
      rw [map_add]
      erw [map_add]
      rw [map_add, map_add]
      rfl
    have hagree (w : Γ((Scheme.Modules.pullback f).obj F_E, f ⁻¹ᵁ U)) :
        thetaTilde.app (f ⁻¹ᵁ U) w = viaE w := by
      obtain ⟨t, rfl⟩ := eFE.surjective w
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [LinearEquiv.map_add, _root_.map_add, hviaE_add, h₁, h₂]
      | tmul a e =>
        have hae : eFE (a ⊗ₜ[Γ(P, U)] e) = a • f.pullbackSections F_E U e :=
          extendScalarsSectionsEquiv_tmul f F_E hU hV a e
        let eE : Γ(E, f ⁻¹ᵁ U) := e
        have hε_ae : ε.app (f ⁻¹ᵁ U) (a • f.pullbackSections F_E U e) = a • eE := by
          rw [ε.app_smul, ← pullbackPushforwardAdjunction_homEquiv_app_apply f ε U e,
            Adjunction.homEquiv_unit, adj.right_triangle_components]
          rfl
        have hthetaTilde_ae : thetaTilde.app (f ⁻¹ᵁ U) (a • f.pullbackSections F_E U e) =
            πD.app (f ⁻¹ᵁ U) (f.pullbackSections F U (actFun f ω U a (psiTilde.app U e))) := by
          change πD.app (f ⁻¹ᵁ U) (((Scheme.Modules.pullback f).map psiTilde).app (f ⁻¹ᵁ U)
            (a • f.pullbackSections F_E U e)) = _
          rw [Hom.app_smul, Scheme.Hom.pullbackSections_naturality, πD.app_smul,
            ← cokernel_π_pullbackSections_actFun]
        rw [hae]
        dsimp only [viaE]
        rw [hε_ae, hthetaTilde_ae, hpsiTilde_smul]
    ext z
    rw [Hom.comp_app, ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply, hagree]
    have hk0 : ε.app (f ⁻¹ᵁ U) ((Limits.kernel.ι ε).app (f ⁻¹ᵁ U) z) = 0 := by
      change (Limits.kernel.ι ε ≫ ε).app (f ⁻¹ᵁ U) z = 0
      rw [Limits.kernel.condition, Hom.zero_app, AddCommGrpCat.zero_apply]
    dsimp only [viaE]
    have hhk : (ε.app (f ⁻¹ᵁ U) ((Limits.kernel.ι ε).app (f ⁻¹ᵁ U) z) : Γ(F_E, U)) = 0 := hk0
    have hpsi0 : psiTilde.app U (0 : Γ(F_E, U)) = 0 := map_zero _
    rw [hhk]
    erw [hpsi0]
    rw [map_zero, map_zero]
    rfl
  let : Epi ε := hε_epi
  obtain ⟨θ, hθ⟩ := CokernelCofork.IsColimit.desc'
    (Abelian.epiIsCokernelOfKernel _ (Limits.kernelIsKernel ε)) thetaTilde hker
  refine ⟨θ, ?_⟩
  have hεθ : (pushforward f).map θ = psiTilde ≫ dualizingComparison f ω := by
    have hL : (adj.homEquiv F_E (dualizingSheaf f ω)) (ε ≫ θ) = (pushforward f).map θ := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
        adj.right_triangle_components, Category.id_comp]
    have hR : (adj.homEquiv F_E (dualizingSheaf f ω)) thetaTilde =
        psiTilde ≫ dualizingComparison f ω := by
      rw [Adjunction.homEquiv_unit]
      dsimp only [thetaTilde]
      erw [Functor.map_comp]
      rw [← Category.assoc]
      erw [← (adj.unit).naturality psiTilde]
      rw [Category.assoc]
      rfl
    have hθ' : ε ≫ θ = thetaTilde := hθ
    exact hL.symm.trans ((congrArg (adj.homEquiv F_E (dualizingSheaf f ω)) hθ').trans hR)
  have htr_id : actE f E ≫ ψ = (E_sheaf ◁ psiTilde) ≫ (ihom.ev E_sheaf).app ω := hpsiTilde_ev.symm
  have hpsiTilde_tr : psiTilde ≫ trℱ f ω = ψ := by
    calc psiTilde ≫ (λ_ F).inv ≫ (oneℰ f ▷ F) ≫ (ihom.ev E_sheaf).app ω
        = (λ_ F_E).inv ≫ (𝟙_ P.Modules ◁ psiTilde) ≫ (oneℰ f ▷ F) ≫ (ihom.ev E_sheaf).app ω := by
            rw [leftUnitor_inv_naturality_assoc]
      _ = (λ_ F_E).inv ≫ (oneℰ f ▷ F_E) ≫ (E_sheaf ◁ psiTilde) ≫ (ihom.ev E_sheaf).app ω := by
            simp only [whisker_exchange_assoc]; rfl
      _ = ((λ_ F_E).inv ≫ (oneℰ f ▷ F_E) ≫ actE f E) ≫ ψ := by
            rw [← htr_id]; simp only [Category.assoc]
      _ = ψ := by rw [actE_one, Category.id_comp]
  calc (pushforward f).map θ ≫ dualizingTrace f ω
      = psiTilde ≫ dualizingComparison f ω ≫ dualizingTrace f ω := by rw [hεθ, Category.assoc]
    _ = psiTilde ≫ trℱ f ω := by rw [dualizingComparison_comp_dualizingTrace]
    _ = ψ := hpsiTilde_tr

def dualizingHomLinearEquivPushforward (L : Type) [Field L] {X P : Scheme.{0}}
    [X.Over (Spec (.of L))] [P.Over (Spec (.of L))] (f : X ⟶ P) [f.IsOver (Spec (.of L))]
    [IsFinite f] (ω : P.Modules) [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    [ω.IsQuasicoherent] (E : X.Modules) [E.IsQuasicoherent] :
    (E ⟶ dualizingSheaf f ω) ≃ₗ[L] ((pushforward f).obj E ⟶ ω) :=
  let φ : (E ⟶ dualizingSheaf f ω) →ₗ[L] ((pushforward f).obj E ⟶ ω) :=
    { __ := dualizingHomToPushforward f ω E
      map_smul' r θ := by
        have hr : f.appTop (baseRingToGlobalSections L P r) = baseRingToGlobalSections L X r := by
          rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
        change (pushforward f).map (r • θ) ≫ dualizingTrace f ω =
          r • ((pushforward f).map θ ≫ dualizingTrace f ω)
        rw [baseHomModule_smul_def, Functor.map_comp, ← hr, pushforward_map_globalSectionsSmul,
          Category.assoc, globalSectionsSmul_naturality, ← Category.assoc, ← baseHomModule_smul_def] }
  LinearEquiv.ofBijective φ
    ⟨dualizingHomToPushforward_injective f ω E, dualizingHomToPushforward_surjective f ω E⟩

end RelativeDuality

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
