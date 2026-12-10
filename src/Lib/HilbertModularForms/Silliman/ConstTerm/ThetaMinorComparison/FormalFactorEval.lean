module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.OrbitTateTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoordHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.EvalTrivPowFactor

/-!
# Formal Factorised Weight-`k` Relation (`FormalFactorEval`)

Specialises `evalTrivPow_factor_rel` to the formal Tate trivialisation
`ofPullbackFormalTateTriv p_ω (transportObjIsoFormalTateTriv (pullbackFormalTateTriv p_L D_X ι_sub hι) e)`
(the shape of `formalTateHodgeTriv_trueCover_of_factor_with_iso`), expressing `trivSections` of a
weight-`k` section through `D_X.trivSections₁` of a weight-1 section `σ` on the factor.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section FormalFactorEval

private lemma eqToHom_app_heq₃ {Y : Scheme.{0}} {M₁ M₂ : Y.Modules} (h : M₁ = M₂)
    (U : Y.Opens) (x : Γ(M₁, U)) : HEq ((eqToHom h).app U x) x := by
  subst h; simp

/-- `pullbackComp` (followed by `eqToIso` along `η ≫ p = fg`) sends the iterated pulled-back
section `η^* (p^* σ |_{W₁})` to `fg^* σ`. -/
lemma pullbackComp_eqToIso_app_pullbackSectionsLE {Z W S : Scheme.{0}} (η : Z ⟶ W) (p : W ⟶ S)
    (fg : Z ⟶ S) (hfg : η ≫ p = fg) (L : InvertibleSheaf S) (V : S.Opens)
    (hV : ⊤ ≤ fg ⁻¹ᵁ V) (W₁ : W.Opens) (hW₁V : W₁ ≤ p ⁻¹ᵁ V) (hη : ⊤ ≤ η ⁻¹ᵁ W₁)
    (σ : Γ(L.obj, V)) :
    (((InvertibleSheaf.pullbackComp η p).app L ≪≫
        eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hfg)).hom.hom.app ⊤)
        ((eqToHom (InvertibleSheaf.pullback_obj_obj η
            ((InvertibleSheaf.pullback p).obj L)).symm).app ⊤
          (η.pullbackSectionsLE ((InvertibleSheaf.pullback p).obj L).obj W₁ ⊤ hη
            ((eqToHom (InvertibleSheaf.pullback_obj_obj p L).symm).app W₁
              (p.pullbackSectionsLE L.obj V W₁ hW₁V σ)))) =
      (eqToHom (InvertibleSheaf.pullback_obj_obj fg L).symm).app ⊤
        (fg.pullbackSectionsLE L.obj V ⊤ hV σ) := by
  have hmain := pullbackComp_hom_app_pullbackSectionsLE η p fg hfg L V hV σ
  dsimp only at hmain
  have hres : p.pullbackSectionsLE L.obj V W₁ hW₁V σ =
      ((Scheme.Modules.pullback p).obj L.obj).presheaf.map (homOfLE hW₁V).op
        (p.pullbackSectionsLE L.obj V (p ⁻¹ᵁ V) le_rfl σ) :=
    (Scheme.Hom.presheaf_map_pullbackSectionsLE p L.obj V (p ⁻¹ᵁ V) le_rfl (homOfLE hW₁V) σ).symm
  rw [show (eqToHom (InvertibleSheaf.pullback_obj_obj fg L).symm).app ⊤ _ = _ from
        eq_of_heq (eqToHom_app_heq₃ _ _ _),
      show (eqToHom (InvertibleSheaf.pullback_obj_obj η
          ((InvertibleSheaf.pullback p).obj L)).symm).app ⊤ _ = _ from
        eq_of_heq (eqToHom_app_heq₃ _ _ _),
      show (eqToHom (InvertibleSheaf.pullback_obj_obj p L).symm).app W₁ _ = _ from
        eq_of_heq (eqToHom_app_heq₃ _ _ _),
      hres, ← hmain]
  congr 1
  exact Scheme.Hom.pullbackSectionsLE_map η ((Scheme.Modules.pullback p).obj L.obj) (p ⁻¹ᵁ V) ⊤
    _ (homOfLE hW₁V) hη _

/-- **Formal factorised weight-`k` relation.** For the formal Tate trivialisation
`D := ofPullbackFormalTateTriv p_ω (transportObjIsoFormalTateTriv (pullbackFormalTateTriv p_L D_X ι_sub hι) e⁻¹)`,
a relation `A • e^{⊗ k}(p_ω^* s) = B • (p_L^* σ)^{⊗ k}` on an open `W₁ ⊆ W` containing the image of
`ι_sub` gives `ι_sub^♯ A * D.trivSections k s = ι_sub^♯ B * (D_X.trivSections₁ σ) ^ k`. -/
theorem trivSections_factor_rel {U' W S : Scheme.{0}}
    (ω : InvertibleSheaf U') (L : InvertibleSheaf S) (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e : (InvertibleSheaf.pullback p_ω).obj ω ≅ (InvertibleSheaf.pullback p_L).obj L)
    {T : Type} [CommRing T] {I : Ideal T} (D_X : TateFormalHodgeTriv L T I)
    (ι_sub : (formalPuncturedSpec T I).toScheme ⟶ W) (hι : ι_sub ≫ p_L = D_X.ι)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (V : S.Opens) (hV : ⊤ ≤ D_X.ι ⁻¹ᵁ V) (σ : Γ(L.obj, V))
    (W₁ : W.Opens) (hW₁ : W₁ ≤ p_ω ⁻¹ᵁ ⊤) (hW₁V : W₁ ≤ p_L ⁻¹ᵁ V) (hη : ⊤ ≤ ι_sub ⁻¹ᵁ W₁)
    (A B : Γ(W, W₁))
    (hrel : A • (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE hW₁).op
          ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
            ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
              ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
                (p_ω ⁻¹ᵁ ⊤)
                (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))) =
        B • sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
          ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
            (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ))) :
    (ι_sub.appLE W₁ ⊤ hη).hom A *
        (ofPullbackFormalTateTriv p_ω (transportObjIsoFormalTateTriv
          (pullbackFormalTateTriv p_L (formalTateHodgeTrivOfTate D_X) ι_sub hι)
          ((ObjectProperty.ι _).mapIso e.symm))).trivSections k ⊤ le_top s =
      (ι_sub.appLE W₁ ⊤ hη).hom B *
        (show Γ((formalPuncturedSpec T I).toScheme, ⊤) from D_X.trivSections₁ V hV σ) ^ k := by
  let P := pullbackFormalTateTriv p_L (formalTateHodgeTrivOfTate D_X) ι_sub hι
  let T₂ : (InvertibleSheaf.pullback ι_sub).obj ((InvertibleSheaf.pullback p_L).obj L) ≅
      𝟙_ (InvertibleSheaf (formalPuncturedSpec T I).toScheme) :=
    P.triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _
  let D := ofPullbackFormalTateTriv p_ω (transportObjIsoFormalTateTriv P
    ((ObjectProperty.ι _).mapIso e.symm))
  have hD := trivSections_eq_evalTrivPow D k ⊤ le_top s
  have htriv : D.triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit _ =
      (InvertibleSheaf.pullbackComp ι_sub p_ω).symm.app ω ≪≫
        (InvertibleSheaf.pullback ι_sub).mapIso e ≪≫ T₂ := by
    apply Iso.ext
    rfl
  have hmain := evalTrivPow_factor_rel ω L p_ω p_L e ι_sub T₂ k s W₁ hW₁ hη A B
    ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
      (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ)) hrel
  have hσ : (show Γ((formalPuncturedSpec T I).toScheme, ⊤) from T₂.hom.hom.app ⊤
      ((eqToHom (InvertibleSheaf.pullback_obj_obj ι_sub
          ((InvertibleSheaf.pullback p_L).obj L)).symm).app ⊤
        (ι_sub.pullbackSectionsLE ((InvertibleSheaf.pullback p_L).obj L).obj W₁ ⊤ hη
          ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
            (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ))))) = D_X.trivSections₁ V hV σ := by
    have hpc := pullbackComp_eqToIso_app_pullbackSectionsLE ι_sub p_L D_X.ι hι L V hV W₁ hW₁V hη σ
    rw [TateFormalHodgeTriv.trivSections₁_apply]
    change (InvertibleSheaf.trivialIsoTensorUnit _).hom.hom.app ⊤
      (D_X.triv.hom.hom.app ⊤ ((((InvertibleSheaf.pullbackComp ι_sub p_L).app L ≪≫
        eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hι)).hom.hom.app ⊤) _)) = _
    rw [hpc, InvertibleSheaf.trivialIsoTensorUnit_hom_hom]
    rfl
  rw [hD]
  exact (congrArg (fun t ↦ (ι_sub.appLE W₁ ⊤ hη).hom A *
    evalTrivPow (ι_sub ≫ p_ω) ω t k ⊤ le_top s) htriv).trans (hmain.trans (by rw [hσ]))

end FormalFactorEval

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
