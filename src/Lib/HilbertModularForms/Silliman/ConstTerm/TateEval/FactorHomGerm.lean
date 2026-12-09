module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspFactorBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspPointStalk
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
import Mathlib.Tactic.HaveI

/-!
# Germ Evaluation of the Affine Cusp-Factor Morphism

1. `homToCuspFactor_of_affineEval_app`: on the affine open `V`, the cusp-factor morphism built from
   `ev : Γ(ℰ, V) →ₗ[Γ(Y, V)] O` sends `t` to the constant section `ev t` of `O~` over `sec ⁻¹ᵁ V`.
2. `cuspFactorStalkEquiv_germ` & `cuspFactorCompletedStalkEquiv_of`: germ formulas for the
   (completed) stalk identification of the single cusp factor with `cuspPointRing O s y`.
3. `cuspFactorCompletedStalkEquiv_homToCuspFactor_germ`: the completed stalk of the cusp-factor
   morphism evaluates the germ of `t` at `y ∈ range sec` to `algebraMap O _ (ev t)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section AppFormula

theorem homToCuspFactor_of_affineEval_app {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O) (t : Γ(ℰ, V)) :
    (homToCuspFactor_of_affineEval sec hV hsecV ℰ ev).app V t =
      tilde.toOpen (ModuleCat.of O O) (sec ⁻¹ᵁ V) (ev t) := by
  let _ : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
  let φ_r : Γ(Y, V) →+* O := sectionAffineRingHom sec hV hsecV
  let N := ℰ.restrict hV.fromSpec
  have : N.IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec ℰ
  have : IsIso ((tilde.adjunction (R := Γ(Y, V))).counit.app N) := isIso_tildeCounit N
  let fSpec : N ⟶ (pushforward (Spec.map (CommRingCat.ofHom φ_r))).obj
      (tilde (R := .of O) (ModuleCat.of O O)) :=
    inv ((tilde.adjunction (R := Γ(Y, V))).counit.app N) ≫
      (tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ ev) ≫
      tildeRestrictHom (CommRingCat.ofHom φ_r)
  have hfSpec_top (u : Γ(N, ⊤)) :
      fSpec.app ⊤ u = (show Γ(tilde (R := .of O) (ModuleCat.of O O), ⊤) from
        tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤
          (ev ((ℰ.fromSpecSectionsEquiv hV).symm u))) := by
    have hc : ((tilde.adjunction (R := Γ(Y, V))).counit.app N).app ⊤
        (tilde.toOpen ((moduleSpecΓFunctor (R := Γ(Y, V))).obj N) ⊤ u) = u :=
      Scheme.Modules.fromTildeΓ_val_app_toOpen_top N u
    have h1 : (inv ((tilde.adjunction (R := Γ(Y, V))).counit.app N)).app ⊤ u =
        tilde.toOpen ((moduleSpecΓFunctor (R := Γ(Y, V))).obj N) ⊤ u := by
      have hinv := ConcreteCategory.congr_hom
        (congrArg (fun f ↦ Hom.app f ⊤)
          (IsIso.hom_inv_id ((tilde.adjunction (R := Γ(Y, V))).counit.app N)))
        (tilde.toOpen ((moduleSpecΓFunctor (R := Γ(Y, V))).obj N) ⊤ u)
      exact (congrArg ((inv ((tilde.adjunction (R := Γ(Y, V))).counit.app N)).app ⊤) hc).symm.trans
        hinv
    have h2 := tilde_map_val_app_toOpen (affineEvalMod sec hV hsecV ℰ ev) ⊤ u
    have h3 := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom φ_r)
      (ModuleCat.of O O) (affineEvalMod sec hV hsecV ℰ ev u)
    have h4 : affineEvalMod sec hV hsecV ℰ ev u = ev ((ℰ.fromSpecSectionsEquiv hV).symm u) := by
      dsimp only [affineEvalMod]
      rw [IsAffineOpen.restrictFromSpecCompModuleSpecΓFunctorIso_hom_app]
      rfl
    change (tildeRestrictHom (CommRingCat.ofHom φ_r)).app ⊤
      (((tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ ev)).app ⊤
        ((inv ((tilde.adjunction (R := Γ(Y, V))).counit.app N)).app ⊤ u)) = _
    rw [h1]
    refine (congrArg _ h2).trans (h3.trans ?_)
    rw [h4]
  have hu : ℰ.presheaf.map (homOfLE (hV.fromSpec.image_preimage_le V)).op t =
      N.presheaf.map (homOfLE (le_top : hV.fromSpec ⁻¹ᵁ V ≤ ⊤)).op
        (ℰ.fromSpecSectionsEquiv hV t) := by
    rw [Scheme.Modules.fromSpecSectionsEquiv_apply]
    change _ = ℰ.presheaf.map _ (ℰ.presheaf.map _ t)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hnat := ConcreteCategory.congr_hom
    (fSpec.mapPresheaf.naturality (homOfLE (le_top : hV.fromSpec ⁻¹ᵁ V ≤ ⊤)).op)
    (ℰ.fromSpecSectionsEquiv hV t)
  have key : fSpec.app (hV.fromSpec ⁻¹ᵁ V)
      (ℰ.presheaf.map (homOfLE (hV.fromSpec.image_preimage_le V)).op t) =
      tilde.toOpen (ModuleCat.of O O)
        (Spec.map (CommRingCat.ofHom φ_r) ⁻¹ᵁ (hV.fromSpec ⁻¹ᵁ V)) (ev t) := by
    rw [hu]
    refine hnat.trans ?_
    change ((pushforward (Spec.map (CommRingCat.ofHom φ_r))).obj
      (tilde (R := .of O) (ModuleCat.of O O))).presheaf.map _
        (fSpec.app ⊤ (ℰ.fromSpecSectionsEquiv hV t)) = _
    rw [hfSpec_top, LinearEquiv.symm_apply_apply]
    rfl
  have hE : sec ⁻¹ᵁ V = (Spec.map (CommRingCat.ofHom φ_r) ≫ hV.fromSpec) ⁻¹ᵁ V := by
    rw [specMap_sectionAffineRingHom sec hV hsecV]
  have e1 : (homToCuspFactor_of_affineEval sec hV hsecV ℰ ev).app V t =
      (tilde (R := .of O) (ModuleCat.of O O)).presheaf.map (eqToHom hE).op
        (fSpec.app (hV.fromSpec ⁻¹ᵁ V)
          (ℰ.presheaf.map (homOfLE (hV.fromSpec.image_preimage_le V)).op t)) := rfl
  rw [e1, key]
  rfl


end AppFormula

section Germ

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] in
theorem cuspFactorStalkEquiv_germ [IsProper s] (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base)
    (W : Y.Opens) (hyW : y ∈ W)
    (b : Γ((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O)), W)) :
    cuspFactorStalkEquiv s sec hsec_over hy
        (((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.germ W y hyW b) =
      (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
        ((Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
          (by change sec (s y) ∈ W; rwa [sec_apply_s_eq s hsec_over hy]) b) := by
  have hind : Topology.IsInducing sec.base :=
    (isClosedImmersion_sec sec hsec_over).isClosedEmbedding.isEmbedding.isInducing
  have hxy : sec (s y) = y := sec_apply_s_eq s hsec_over hy
  let M : Y.Modules := (pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))
  let e1 : M.presheaf.stalk y ≅ M.presheaf.stalk (sec (s y)) :=
    eqToIso (congrArg M.presheaf.stalk hxy.symm)
  let e2 : M.presheaf.stalk (sec (s y)) ≅
      (tilde (R := .of O) (ModuleCat.of O O)).presheaf.stalk (s y) :=
    @asIso _ _ _ _
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} sec.base
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf (s y))
      (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hind
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf (s y))
  let F_ab : CommRingCat.{0} ⥤ AddCommGrpCat.{0} :=
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  let e3 : (tilde (R := .of O) (ModuleCat.of O O)).presheaf.stalk (s y) ≅
      F_ab.obj ((Spec (.of O)).presheaf.stalk (s y)) :=
    Limits.colimit.isoColimitCocone ⟨_, Limits.isColimitOfPreserves F_ab
      (Limits.colimit.isColimit
        ((TopologicalSpace.OpenNhds.inclusion (s y)).op ⋙ (Spec (.of O)).presheaf))⟩
  have h1 : e1.hom (M.presheaf.germ W y hyW b) =
      M.presheaf.germ W (sec (s y)) (by rwa [hxy]) b := germ_eqToHom_presheaf M hxy.symm hyW b
  have h2 : e2.hom (M.presheaf.germ W (sec (s y)) (by rwa [hxy]) b) =
      (tilde (R := .of O) (ModuleCat.of O O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
        (by change sec (s y) ∈ W; rwa [hxy]) b := by
    change (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} sec.base
      (tilde (R := .of O) (ModuleCat.of O O)).presheaf (s y))
      (((TopCat.Presheaf.pushforward AddCommGrpCat.{0} sec.base).obj
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf).germ W (sec (s y))
          (by change sec (s y) ∈ W; rwa [hxy]) b) = _
    exact TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat.{0} sec.base
      (tilde (R := .of O) (ModuleCat.of O O)).presheaf W (s y)
      (by change sec (s y) ∈ W; rwa [hxy]) b
  have h3 : e3.hom ((tilde (R := .of O) (ModuleCat.of O O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
        (by change sec (s y) ∈ W; rwa [hxy]) b) =
      (Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
        (by change sec (s y) ∈ W; rwa [hxy]) b :=
    ConcreteCategory.congr_hom (Limits.colimit.isoColimitCocone_ι_hom (C := AddCommGrpCat)
      ⟨_, Limits.isColimitOfPreserves F_ab (Limits.colimit.isColimit
        ((TopologicalSpace.OpenNhds.inclusion (s y)).op ⋙ (Spec (.of O)).presheaf))⟩
      (op ⟨sec ⁻¹ᵁ W, by change sec (s y) ∈ W; rwa [hxy]⟩)) b
  change (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
    (e3.hom (e2.hom (e1.hom (M.presheaf.germ W y hyW b)))) = _
  rw [h1, h2, h3]

theorem stalkIso_symm_germ_tilde_toOpen {R : Type} [CommRing R] (p : PrimeSpectrum R)
    (U : (Spec (.of R)).Opens) (hp : p ∈ U) (r : R) :
    (StructureSheaf.stalkIso R p).symm ((Spec (.of R)).presheaf.germ U p hp
        (tilde.toOpen (R := .of R) (ModuleCat.of R R) U r)) =
      algebraMap R (Localization.AtPrime p.asIdeal) r := by
  rw [← (StructureSheaf.stalkIso R p).symm.commutes r]
  congr 1
  exact StructureSheaf.algebraMap_germ_apply U p hp r

theorem cuspFactorCompletedStalkEquiv_of [IsProper s] (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base)
    (z : ((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y) :
    cuspFactorCompletedStalkEquiv s sec hsec_over hy
        (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk y)) _ z) =
      cuspFactorStalkEquiv s sec hsec_over hy z := by
  let _ : Module (Y.presheaf.stalk y) (cuspPointRing O s y) :=
    Module.compHom (cuspPointRing O s y) (secStalkEvalRingHom s sec hsec_over hy)
  have _ : IsAdicComplete (maximalIdeal (cuspPointRing O s y)) (cuspPointRing O s y) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O s y)
  dsimp only [cuspFactorCompletedStalkEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [AdicCompletion.map_of]
  exact completedRetractEquiv_of (secStalkEvalRingHom s sec hsec_over hy)
    (baseStalkSectionRingHom s y) (secStalkEvalRingHom_comp_baseStalkSection s sec hsec_over hy) _

theorem cuspFactorCompletedStalkEquiv_homToCuspFactor_germ [IsProper s]
    (sec : Spec (.of O) ⟶ Y) (hsec_over : sec ≫ s = 𝟙 (Spec (.of O)))
    {V : Y.Opens} (hV : IsAffineOpen V) (hsecV : Set.range sec.base ⊆ (V : Set Y))
    (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ev : letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O)
    {y : Y} (hy : y ∈ Set.range sec.base) (hyV : y ∈ V) (t : Γ(ℰ, V)) :
    cuspFactorCompletedStalkEquiv s sec hsec_over hy
        (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk y)) _
          ((homToCuspFactor_of_affineEval sec hV hsecV ℰ ev).stalkₗ y
            (ℰ.presheaf.germ V y hyV t))) =
      algebraMap O (cuspPointRing O s y) (ev t) := by
  rw [cuspFactorCompletedStalkEquiv_of, Scheme.Modules.Hom.stalkₗ_germ,
    homToCuspFactor_of_affineEval_app]
  exact (cuspFactorStalkEquiv_germ s sec hsec_over hy V hyV _).trans
    (stalkIso_symm_germ_tilde_toOpen _ _ _ _)

theorem cuspFactorCompletedStalkEquiv_homToCuspFactor_germₗ [IsProper s]
    (sec : Spec (.of O) ⟶ Y) (hsec_over : sec ≫ s = 𝟙 (Spec (.of O)))
    {V : Y.Opens} (hV : IsAffineOpen V) (hsecV : Set.range sec.base ⊆ (V : Set Y))
    (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ev : letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O)
    {y : Y} (hy : y ∈ Set.range sec.base) (hyV : y ∈ V) (t : Γ(ℰ, V)) :
    cuspFactorCompletedStalkEquiv s sec hsec_over hy
        (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk y)) _
          ((homToCuspFactor_of_affineEval sec hV hsecV ℰ ev).stalkₗ y
            (ℰ.germₗ ⟨y, hyV⟩ t))) =
      algebraMap O (cuspPointRing O s y) (ev t) := by
  rw [Scheme.Modules.germₗ_apply]
  exact cuspFactorCompletedStalkEquiv_homToCuspFactor_germ s sec hsec_over hV hsecV ℰ ev hy hyV t

end Germ

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
