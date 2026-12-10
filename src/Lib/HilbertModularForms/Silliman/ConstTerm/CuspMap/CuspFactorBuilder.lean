module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import Mathlib.Tactic.Lemma

/-!
# Affine Cusp-Factor Sheaf Morphism Builder (`CuspMap`)

Builds a sheaf morphism `ℰ ⟶ (pushforward sec).obj (tilde (ModuleCat.of O O))` from a
`Γ(Y, V)`-linear evaluation `ev : Γ(ℰ, V) →ₗ[Γ(Y, V)] O` on any affine open `V` containing
`Set.range sec.base`, together with precomposition naturality and `O`-scalar multiplication.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite TauCeti
  TauCeti.AlgebraicGeometry
open scoped Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section AffineFactorBuilder

/-- Underlying ring homomorphism `Γ(Y, V) →+* O` of a section `sec : Spec O ⟶ Y` landing in an
affine open `V`. -/
def sectionAffineRingHom {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y)) : Γ(Y, V) →+* O :=
  let secV : Spec (.of O) ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι sec (by rwa [Scheme.Opens.range_ι])
  (Spec.preimage (secV ≫ hV.isoSpec.hom)).hom

theorem specMap_sectionAffineRingHom {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y)) :
    Spec.map (CommRingCat.ofHom (sectionAffineRingHom sec hV hsecV)) ≫ hV.fromSpec = sec := by
  dsimp only [sectionAffineRingHom]
  have hs := Spec.map_preimage (IsOpenImmersion.lift V.ι sec (by rwa [Scheme.Opens.range_ι]) ≫
    hV.isoSpec.hom)
  change Spec.map (Spec.preimage _) ≫ hV.fromSpec = sec
  rw [hs, Category.assoc, hV.isoSpec_hom_fromSpec, IsOpenImmersion.lift_fac]

/-- Pull back a `Γ(Y, V)`-linear evaluation along a sheaf morphism `α : ℰ ⟶ ℰ'`. -/
def pullAffineEval {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    {ℰ ℰ' : Y.Modules} (α : ℰ ⟶ ℰ')
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ', V) →ₗ[Γ(Y, V)] O) :
    letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
    Γ(ℰ, V) →ₗ[Γ(Y, V)] O :=
  letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
  { toFun := fun s ↦ ev (α.app V s)
    map_add' := fun s₁ s₂ ↦ by rw [map_add, map_add]
    map_smul' := fun a s ↦ by
      rw [Scheme.Modules.Hom.app_smul, ev.map_smul]; rfl }

/-- Scale a `Γ(Y, V)`-linear evaluation by `r : O`. -/
def smulAffineEval {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    {ℰ : Y.Modules}
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O)
    (r : O) :
    letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
    Γ(ℰ, V) →ₗ[Γ(Y, V)] O :=
  letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
  { toFun := fun s ↦ r * ev s
    map_add' := fun s₁ s₂ ↦ by rw [map_add, mul_add]
    map_smul' := fun a s ↦ by
      change r * ev (a • s) = sectionAffineRingHom sec hV hsecV a * (r * ev s)
      rw [ev.map_smul]
      change r * (sectionAffineRingHom sec hV hsecV a * ev s) = _
      ring }

/-- Bundled `ModuleCat Γ(Y, V)` evaluation morphism induced by `ev : Γ(ℰ, V) →ₗ[Γ(Y, V)] O`. -/
def affineEvalMod {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y)) (ℰ : Y.Modules)
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O) :
    (moduleSpecΓFunctor (R := Γ(Y, V))).obj (ℰ.restrict hV.fromSpec) ⟶
      (ModuleCat.restrictScalars (sectionAffineRingHom sec hV hsecV)).obj (ModuleCat.of O O) :=
  letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
  hV.restrictFromSpecCompModuleSpecΓFunctorIso.hom.app ℰ ≫
    ModuleCat.ofHom (R := Γ(Y, V)) (X := (sectionsFunctor V).obj ℰ)
      (Y := (ModuleCat.restrictScalars (sectionAffineRingHom sec hV hsecV)).obj (ModuleCat.of O O)) ev

/-- `IsIso` for the counit of `tilde.adjunction` at any quasi-coherent module on `Spec R`. -/
theorem isIso_tildeCounit {R : CommRingCat.{0}} (N : (Spec R).Modules) [N.IsQuasicoherent] :
    IsIso ((tilde.adjunction (R := R)).counit.app N) :=
  Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N

/-- The forward morphism of `tildeRestrictScalarsIsoPushforward`, typed with `(tilde.functor R).obj`
so categorical rewrites associate cleanly. -/
def tildeRestrictHom {R : CommRingCat.{0}} {O : Type} [CommRing O] (φ : R ⟶ CommRingCat.of O) :
    (tilde.functor R).obj ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of O O)) ⟶
      (pushforward (Spec.map φ)).obj (tilde (R := .of O) (ModuleCat.of O O)) :=
  (tildeRestrictScalarsIsoPushforward φ (ModuleCat.of O O)).hom

/-- **Affine Cusp-Factor Sheaf Builder:** given a quasi-coherent sheaf `ℰ` on `Y`, an affine open
`V` containing `Set.range sec.base`, and a `Γ(Y, V)`-linear evaluation `ev : Γ(ℰ, V) →ₗ[Γ(Y, V)] O`
(for `sectionAffineRingHom sec hV hsecV`), constructs a sheaf morphism
`ℰ ⟶ (pushforward sec).obj (tilde (ModuleCat.of O O))`. -/
def homToCuspFactor_of_affineEval {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O) :
    ℰ ⟶ (pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O)) :=
  let φ_r : Γ(Y, V) →+* O := sectionAffineRingHom sec hV hsecV
  let N := ℰ.restrict hV.fromSpec
  haveI : N.IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec ℰ
  haveI : IsIso ((tilde.adjunction (R := Γ(Y, V))).counit.app N) := isIso_tildeCounit N
  let fSpec : N ⟶ (pushforward (Spec.map (CommRingCat.ofHom φ_r))).obj
      (tilde (R := .of O) (ModuleCat.of O O)) :=
    inv ((tilde.adjunction (R := Γ(Y, V))).counit.app N) ≫
      (tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ ev) ≫
      tildeRestrictHom (CommRingCat.ofHom φ_r)
  (restrictAdjunction hV.fromSpec).unit.app ℰ ≫
    (pushforward hV.fromSpec).map fSpec ≫
    (pushforwardComp (Spec.map (CommRingCat.ofHom φ_r)) hV.fromSpec).hom.app _ ≫
    (pushforwardCongr (specMap_sectionAffineRingHom sec hV hsecV)).hom.app _

private lemma tildeCounit_inv_naturality {R : CommRingCat.{0}} {N N' : (Spec R).Modules}
    [N.IsQuasicoherent] [N'.IsQuasicoherent] (f : N ⟶ N') :
    haveI : IsIso ((tilde.adjunction (R := R)).counit.app N) := isIso_tildeCounit N
    haveI : IsIso ((tilde.adjunction (R := R)).counit.app N') := isIso_tildeCounit N'
    f ≫ inv ((tilde.adjunction (R := R)).counit.app N') =
      inv ((tilde.adjunction (R := R)).counit.app N) ≫
        (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f) := by
  have : IsIso ((tilde.adjunction (R := R)).counit.app N) := isIso_tildeCounit N
  have : IsIso ((tilde.adjunction (R := R)).counit.app N') := isIso_tildeCounit N'
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact ((tilde.adjunction (R := R)).counit.naturality f).symm

/-- Naturality of `homToCuspFactor_of_affineEval` under precomposition with `α : ℰ ⟶ ℰ'`. -/
theorem homToCuspFactor_of_affineEval_comp {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    {ℰ ℰ' : Y.Modules} [ℰ.IsQuasicoherent] [ℰ'.IsQuasicoherent]
    (α : ℰ ⟶ ℰ')
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ', V) →ₗ[Γ(Y, V)] O) :
    α ≫ homToCuspFactor_of_affineEval sec hV hsecV ℰ' ev =
      homToCuspFactor_of_affineEval sec hV hsecV ℰ (pullAffineEval sec hV hsecV α ev) := by
  let _ : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
  have : (ℰ.restrict hV.fromSpec).IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec ℰ
  have : (ℰ'.restrict hV.fromSpec).IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec ℰ'
  have : IsIso ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ.restrict hV.fromSpec)) :=
    isIso_tildeCounit (ℰ.restrict hV.fromSpec)
  have : IsIso ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ'.restrict hV.fromSpec)) :=
    isIso_tildeCounit (ℰ'.restrict hV.fromSpec)
  have hunit : α ≫ (restrictAdjunction hV.fromSpec).unit.app ℰ' =
      (restrictAdjunction hV.fromSpec).unit.app ℰ ≫
        (pushforward hV.fromSpec).map ((restrictFunctor hV.fromSpec).map α) :=
    (restrictAdjunction hV.fromSpec).unit.naturality α
  have hmod : (moduleSpecΓFunctor (R := Γ(Y, V))).map ((restrictFunctor hV.fromSpec).map α) ≫
        affineEvalMod sec hV hsecV ℰ' ev =
      affineEvalMod sec hV hsecV ℰ (pullAffineEval sec hV hsecV α ev) := by
    dsimp only [affineEvalMod]
    rw [← Category.assoc]
    have hiso := hV.restrictFromSpecCompModuleSpecΓFunctorIso.hom.naturality α
    dsimp only [Functor.comp_map] at hiso
    rw [hiso, Category.assoc]
    congr 1
  have hfSpec : ((restrictFunctor hV.fromSpec).map α) ≫
        inv ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ'.restrict hV.fromSpec)) ≫
        (tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ' ev) ≫
        tildeRestrictHom (CommRingCat.ofHom (sectionAffineRingHom sec hV hsecV)) =
      inv ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ.restrict hV.fromSpec)) ≫
        (tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ (pullAffineEval sec hV hsecV α ev)) ≫
        tildeRestrictHom (CommRingCat.ofHom (sectionAffineRingHom sec hV hsecV)) := by
    rw [← Category.assoc, ← Category.assoc,
      tildeCounit_inv_naturality ((restrictFunctor hV.fromSpec).map α),
      Category.assoc, Category.assoc, ← Category.assoc ((tilde.functor Γ(Y, V)).map _),
      ← (tilde.functor Γ(Y, V)).map_comp, hmod]
  dsimp only [homToCuspFactor_of_affineEval]
  rw [← Category.assoc, hunit, Category.assoc, ← Category.assoc ((pushforward hV.fromSpec).map _),
    ← Category.assoc ((pushforward hV.fromSpec).map _), ← (pushforward hV.fromSpec).map_comp,
    hfSpec]
  simp only [Category.assoc]

private lemma tilde_map_comp_restrictScalars_lsmul {R : CommRingCat.{0}} {O : Type} [CommRing O]
    (φ : R ⟶ CommRingCat.of O) {M : ModuleCat.{0} R}
    (g₁ g₂ : M ⟶ (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of O O)) (r : O)
    (hmod : g₁ ≫ (ModuleCat.restrictScalars φ.hom).map (ModuleCat.ofHom (LinearMap.lsmul O O r)) = g₂) :
    ((tilde.functor R).map g₁ ≫ tildeRestrictHom φ) ≫
        (pushforward (Spec.map φ)).map
          (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r))) =
      (tilde.functor R).map g₂ ≫ tildeRestrictHom φ := by
  have h1 : tildeRestrictHom φ ≫
      (pushforward (Spec.map φ)).map
        (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r))) =
      (tilde.functor R).map
          ((ModuleCat.restrictScalars φ.hom).map (ModuleCat.ofHom (LinearMap.lsmul O O r))) ≫
      tildeRestrictHom φ := by
    dsimp only [tildeRestrictHom]
    refine tilde_hom_ext fun x ↦ ?_
    have hL1 := tildeRestrictScalarsIsoPushforward_hom_toOpen φ (ModuleCat.of O O) x
    have hL2 := tilde_map_val_app_toOpen (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r)) ⊤ x
    have hR1 := tilde_map_val_app_toOpen (R := R)
      ((ModuleCat.restrictScalars φ.hom).map (ModuleCat.ofHom (LinearMap.lsmul O O r))) ⊤ x
    have hR2 := tildeRestrictScalarsIsoPushforward_hom_toOpen φ (ModuleCat.of O O)
      ((LinearMap.lsmul O O r) x)
    exact (congrArg _ hL1).trans (hL2.trans (hR2.symm.trans (congrArg _ hR1.symm)))
  rw [Category.assoc, h1, ← Category.assoc, ← (tilde.functor R).map_comp, hmod]

/-- Scaling `ev` by `r : O` scales `homToCuspFactor_of_affineEval` by multiplication by `r`. -/
theorem homToCuspFactor_of_affineEval_smul {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ev :
      letI : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
      Γ(ℰ, V) →ₗ[Γ(Y, V)] O)
    (r : O) :
    homToCuspFactor_of_affineEval sec hV hsecV ℰ ev ≫
      (pushforward sec).map (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r))) =
      homToCuspFactor_of_affineEval sec hV hsecV ℰ (smulAffineEval sec hV hsecV ev r) := by
  let _ : Module Γ(Y, V) O := Module.compHom O (sectionAffineRingHom sec hV hsecV)
  let φ_r : Γ(Y, V) →+* O := sectionAffineRingHom sec hV hsecV
  have : (ℰ.restrict hV.fromSpec).IsQuasicoherent := isQuasicoherent_restrictFunctor hV.fromSpec ℰ
  have : IsIso ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ.restrict hV.fromSpec)) :=
    isIso_tildeCounit (ℰ.restrict hV.fromSpec)
  have h2 : (pushforwardComp (Spec.map (CommRingCat.ofHom φ_r)) hV.fromSpec).hom.app _ ≫
      (pushforwardCongr (specMap_sectionAffineRingHom sec hV hsecV)).hom.app _ ≫
      (pushforward sec).map (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r))) =
      (pushforward hV.fromSpec).map ((pushforward (Spec.map (CommRingCat.ofHom φ_r))).map
        (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r)))) ≫
      (pushforwardComp (Spec.map (CommRingCat.ofHom φ_r)) hV.fromSpec).hom.app _ ≫
      (pushforwardCongr (specMap_sectionAffineRingHom sec hV hsecV)).hom.app _ := by
    rw [← (pushforwardCongr (specMap_sectionAffineRingHom sec hV hsecV)).hom.naturality,
      ← Category.assoc, ← (pushforwardComp (Spec.map (CommRingCat.ofHom φ_r)) hV.fromSpec).hom.naturality]
    simp only [Category.assoc, Functor.comp_map]
  have hmod : affineEvalMod sec hV hsecV ℰ ev ≫
        (ModuleCat.restrictScalars φ_r).map (ModuleCat.ofHom (LinearMap.lsmul O O r)) =
      affineEvalMod sec hV hsecV ℰ (smulAffineEval sec hV hsecV ev r) := by
    dsimp only [affineEvalMod]
    rw [Category.assoc]
    congr 1
  have hfSpec : (inv ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ.restrict hV.fromSpec)) ≫
        (tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ ev) ≫
        tildeRestrictHom (CommRingCat.ofHom φ_r)) ≫
      (pushforward (Spec.map (CommRingCat.ofHom φ_r))).map
        (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r))) =
      inv ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ.restrict hV.fromSpec)) ≫
        (tilde.functor Γ(Y, V)).map (affineEvalMod sec hV hsecV ℰ (smulAffineEval sec hV hsecV ev r)) ≫
        tildeRestrictHom (CommRingCat.ofHom φ_r) := by
    rw [Category.assoc]
    exact congrArg (inv ((tilde.adjunction (R := Γ(Y, V))).counit.app (ℰ.restrict hV.fromSpec)) ≫ ·)
      (tilde_map_comp_restrictScalars_lsmul (CommRingCat.ofHom φ_r)
        (affineEvalMod sec hV hsecV ℰ ev) (affineEvalMod sec hV hsecV ℰ (smulAffineEval sec hV hsecV ev r))
        r hmod)
  dsimp only [homToCuspFactor_of_affineEval]
  simp only [Category.assoc]
  rw [h2, ← Category.assoc ((pushforward hV.fromSpec).map _),
    ← Category.assoc ((pushforward hV.fromSpec).map _), ← (pushforward hV.fromSpec).map_comp,
    hfSpec]
  simp only [Category.assoc]

end AffineFactorBuilder

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
