module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AutomorphyPowHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SectionClearedDenomAux
import Mathlib.Tactic.Lemma

/-!
# Factorised `evalTrivPow` Relations (`EvalTrivPowFactor`)

Abstract weight-`k` comparison used on both the formal punctured cusp and complex points:
1. `evalTrivPow_mapIso_trans`: naturality of `evalTrivPow` in the line bundle.
2. `pullbackComp_hom_app_pullbackSectionsLE`: `pullbackComp` on iterated pulled-back sections.
3. `evalTrivPow_factor_rel`: if `A • e^{⊗ k}(p_ω^* s) = B • (p_L^* σ)^{⊗ k}` on an open `W₁ ⊆ W`
   containing the image of `η : Z ⟶ W`, then
   `η^♯ A * evalTrivPow (η ≫ p_ω) ω triv_ω k s = η^♯ B * (triv_L ((η ≫ p_L)^* σ)) ^ k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section EvalTrivPowFactor

private lemma eqToHom_app_heq₂ {Y : Scheme.{0}} {M₁ M₂ : Y.Modules} (h : M₁ = M₂)
    (U : Y.Opens) (x : Γ(M₁, U)) : HEq ((eqToHom h).app U x) x := by
  subst h; simp

/-- Naturality of `evalTrivPow` in the line bundle: transporting the trivialisation along
`e : L ≅ L'` corresponds to applying `e^{⊗ k}` to the section. -/
lemma evalTrivPow_mapIso_trans {Z X : Scheme.{0}} (f : Z ⟶ X) {L L' : InvertibleSheaf X}
    (e : L ≅ L') (t' : (InvertibleSheaf.pullback f).obj L' ≅ 𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ f ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow L k).obj, V)) :
    evalTrivPow f L ((InvertibleSheaf.pullback f).mapIso e ≪≫ t') k V hV s =
      evalTrivPow f L' t' k V hV ((TauCeti.tensorPowMapIso e k).hom.hom.app V s) := by
  let Lk := TauCeti.tensorPow L k
  let L'k := TauCeti.tensorPow L' k
  let φ : Lk ⟶ L'k := (TauCeti.tensorPowMapIso e k).hom
  have hnat_s : f.pullbackSectionsLE L'k.obj V ⊤ hV (φ.hom.app V s) =
      ((Scheme.Modules.pullback f).map φ.hom).app ⊤ (f.pullbackSectionsLE Lk.obj V ⊤ hV s) :=
    (Scheme.Hom.pullbackSectionsLE_naturality f Lk.obj V ⊤ hV φ.hom s).symm
  have hmor : (monoidalTensorPowIso (InvertibleSheaf.pullback f) L k).hom ≫
        (TauCeti.tensorPowMapIso ((InvertibleSheaf.pullback f).mapIso e ≪≫ t') k).hom ≫
        (TauCeti.tensorPowUnitIso k).hom =
      (InvertibleSheaf.pullback f).map φ ≫
        (monoidalTensorPowIso (InvertibleSheaf.pullback f) L' k).hom ≫
        (TauCeti.tensorPowMapIso t' k).hom ≫ (TauCeti.tensorPowUnitIso k).hom := by
    rw [reassoc_of% (monoidalTensorPowIso_natural (InvertibleSheaf.pullback f) e k)]
    simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom, TauCeti.tensorPowMap_comp,
      Category.assoc]
  have hpm_eq (z) : ((InvertibleSheaf.pullback f).map φ).hom.app ⊤ z =
      ((Scheme.Modules.pullback f).map φ.hom).app ⊤ z := by
    rw [InvertibleSheaf.pullback_map, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact eq_of_heq ((eqToHom_app_heq₂ _ _ _).trans
      (congrArg (fun w ↦ ((Scheme.Modules.pullback f).map φ.hom).app ⊤ w)
        (eq_of_heq (eqToHom_app_heq₂ _ _ _))).heq)
  dsimp only [evalTrivPow]
  rw [show (eqToHom (InvertibleSheaf.pullback_obj_obj f L'k).symm).app ⊤ _ = _ from
        eq_of_heq (eqToHom_app_heq₂ _ _ _),
      show (eqToHom (InvertibleSheaf.pullback_obj_obj f Lk).symm).app ⊤ _ = _ from
        eq_of_heq (eqToHom_app_heq₂ _ _ _),
      hnat_s]
  let x₀ : Γ(((InvertibleSheaf.pullback f).obj Lk).obj, ⊤) := f.pullbackSectionsLE Lk.obj V ⊤ hV s
  have happ := ConcreteCategory.congr_hom (congrArg (fun m ↦ m.hom.app ⊤) hmor) x₀
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Scheme.Modules.Hom.comp_app] at happ ⊢
  rw [ConcreteCategory.comp_apply (((InvertibleSheaf.pullback f).map φ).hom.app ⊤)] at happ
  refine happ.trans ?_
  exact congrArg _ (hpm_eq x₀)

/-- **Factorised weight-`k` relation.** Let `e : p_ω^* ω ≅ p_L^* L` on `W`, `η : Z ⟶ W`, and
`T₂ : η^* p_L^* L ≅ 𝟙`. If `A • e^{⊗ k}(p_ω^* s) = B • σ_W^{⊗ k}` on an open `W₁ ⊆ W` containing
the image of `η`, then
`η^♯ A * evalTrivPow (η ≫ p_ω) ω (pullbackComp.symm ≪≫ η^* e ≪≫ T₂) k s = η^♯ B * T₂(η^* σ_W) ^ k`. -/
theorem evalTrivPow_factor_rel {U' W S Z : Scheme.{0}}
    (ω : InvertibleSheaf U') (L : InvertibleSheaf S) (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e : (InvertibleSheaf.pullback p_ω).obj ω ≅ (InvertibleSheaf.pullback p_L).obj L)
    (η : Z ⟶ W)
    (T₂ : (InvertibleSheaf.pullback η).obj ((InvertibleSheaf.pullback p_L).obj L) ≅
      𝟙_ (InvertibleSheaf Z))
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (W₁ : W.Opens) (hW₁ : W₁ ≤ p_ω ⁻¹ᵁ ⊤) (hη : ⊤ ≤ η ⁻¹ᵁ W₁) (A B : Γ(W, W₁))
    (σW : Γ(((InvertibleSheaf.pullback p_L).obj L).obj, W₁))
    (hrel : A • (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE hW₁).op
          ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
            ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
              ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
                (p_ω ⁻¹ᵁ ⊤)
                (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))) =
        B • sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k σW) :
    (η.appLE W₁ ⊤ hη).hom A *
        evalTrivPow (η ≫ p_ω) ω
          ((InvertibleSheaf.pullbackComp η p_ω).symm.app ω ≪≫
            (InvertibleSheaf.pullback η).mapIso e ≪≫ T₂) k ⊤ le_top s =
      (η.appLE W₁ ⊤ hη).hom B *
        (show Γ(Z, ⊤) from T₂.hom.hom.app ⊤
          ((eqToHom (InvertibleSheaf.pullback_obj_obj η
              ((InvertibleSheaf.pullback p_L).obj L)).symm).app ⊤
            (η.pullbackSectionsLE ((InvertibleSheaf.pullback p_L).obj L).obj W₁ ⊤ hη σW))) ^ k := by
  have hV₁ : (⊤ : Z.Opens) ≤ η ⁻¹ᵁ (p_ω ⁻¹ᵁ ⊤) := hη.trans (η.preimage_mono hW₁)
  have h1 := evalTrivPow_pullback_eq η p_ω ω ((InvertibleSheaf.pullback η).mapIso e ≪≫ T₂) k ⊤
    le_top s
  dsimp only at h1
  have h2 := evalTrivPow_mapIso_trans η e T₂ k (p_ω ⁻¹ᵁ ⊤) hV₁
    ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
      ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
        (p_ω ⁻¹ᵁ ⊤)
        (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))
  have h3 := evalTrivPow_res η ((InvertibleSheaf.pullback p_L).obj L) T₂ k hW₁ hη hV₁
    ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
      ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
        ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
          (p_ω ⁻¹ᵁ ⊤)
          (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s))))
  have h4 := evalTrivPow_smul η ((InvertibleSheaf.pullback p_L).obj L) T₂ k W₁ hη A
    ((TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
      (homOfLE hW₁).op
      ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
        ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
          ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
            (p_ω ⁻¹ᵁ ⊤)
            (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))))
  have h5 := evalTrivPow_smul η ((InvertibleSheaf.pullback p_L).obj L) T₂ k W₁ hη B
    (sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k σW)
  have h6 := evalTrivPow_sectionTensorPow η ((InvertibleSheaf.pullback p_L).obj L) T₂ k W₁ hη σW
  dsimp only at h6
  rw [← h1, h2, ← h3, ← h4, hrel, h5, h6]

end EvalTrivPowFactor

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
