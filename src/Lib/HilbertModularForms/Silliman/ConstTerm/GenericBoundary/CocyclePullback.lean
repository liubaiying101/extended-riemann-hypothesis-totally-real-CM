module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PullbackTrivAlong
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Abstract Pullback Naturality for `formalCuspCocycleEnd`

1. `formalCuspCocycleEnd_pullback`: sheaf-morphism naturality of `formalCuspCocycleEnd` under
   `pullbackTrivAlong` for a commuting square `τ' ≫ p₂ = p₁ ≫ τ`.
2. `evalUnitEndTop_pullback` and `evalUnitEndTop_formalCuspCocycleEnd_pullback`: global-section
   evaluation compatibility with `p₁.appTop`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section CocyclePullback

private lemma pullbackCongr_inv_comp_pullbackComp_hom {A B C : Scheme.{0}}
    {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂) (g : B ⟶ C) (ℳ : C.Modules) :
    (Scheme.Modules.pullbackCongr hf).inv.app ((Scheme.Modules.pullback g).obj ℳ) ≫
        (Scheme.Modules.pullbackComp f₁ g).hom.app ℳ =
      (Scheme.Modules.pullbackComp f₂ g).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ g) hf)).inv.app ℳ := by
  subst hf
  simp [Scheme.Modules.pullbackCongr]

private lemma pullbackComp_hom_congr_inv {A B C : Scheme.{0}}
    (f : A ⟶ B) {g₁ g₂ : B ⟶ C} (hg : g₁ = g₂) (ℳ : C.Modules) :
    (Scheme.Modules.pullbackComp f g₁).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (congrArg (f ≫ ·) hg)).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp f g₂).inv.app ℳ =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr hg).hom.app ℳ) := by
  subst hg
  simp [Scheme.Modules.pullbackCongr]

private lemma pullback_cocycle_mid_coherence {Z₁' Z₂' Z₁ Z₂ U' : Scheme.{0}}
    (p₁ : Z₁' ⟶ Z₁) (p₂ : Z₂' ⟶ Z₂) (τ : Z₁ ⟶ Z₂) (τ' : Z₁' ⟶ Z₂')
    (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (fU : U' ⟶ U')
    (hτ : τ ≫ ι₂ = ι₁ ≫ fU) (hsq : τ' ≫ p₂ = p₁ ≫ τ)
    (hτ' : τ' ≫ (p₂ ≫ ι₂) = (p₁ ≫ ι₁) ≫ fU) (ℳ : U'.Modules) :
    (Scheme.Modules.pullbackComp p₁ τ).hom.app ((Scheme.Modules.pullback ι₂).obj ℳ) ≫
        (Scheme.Modules.pullbackCongr hsq).inv.app ((Scheme.Modules.pullback ι₂).obj ℳ) ≫
        (Scheme.Modules.pullbackComp τ' p₂).inv.app ((Scheme.Modules.pullback ι₂).obj ℳ) ≫
        (Scheme.Modules.pullback τ').map ((Scheme.Modules.pullbackComp p₂ ι₂).hom.app ℳ) ≫
        (Scheme.Modules.pullbackComp τ' (p₂ ≫ ι₂)).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr hτ').hom.app ℳ ≫
        (Scheme.Modules.pullbackComp (p₁ ≫ ι₁) fU).inv.app ℳ ≫
        (Scheme.Modules.pullbackComp p₁ ι₁).inv.app ((Scheme.Modules.pullback fU).obj ℳ) =
      (Scheme.Modules.pullback p₁).map
        ((Scheme.Modules.pullbackComp τ ι₂).hom.app ℳ ≫
          (Scheme.Modules.pullbackCongr hτ).hom.app ℳ ≫
          (Scheme.Modules.pullbackComp ι₁ fU).inv.app ℳ) := by
  have hassoc1 : (Scheme.Modules.pullback τ').map ((Scheme.Modules.pullbackComp p₂ ι₂).hom.app ℳ) ≫
        (Scheme.Modules.pullbackComp τ' (p₂ ≫ ι₂)).hom.app ℳ =
      (Scheme.Modules.pullbackComp τ' p₂).hom.app ((Scheme.Modules.pullback ι₂).obj ℳ) ≫
        (Scheme.Modules.pullbackComp (τ' ≫ p₂) ι₂).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (Category.assoc τ' p₂ ι₂)).hom.app ℳ := by
    simpa [Scheme.Modules.pullbackCongr] using
      Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app τ' p₂ ι₂ ℳ
  have hassoc2 : (Scheme.Modules.pullbackComp p₁ τ).hom.app ((Scheme.Modules.pullback ι₂).obj ℳ) ≫
        (Scheme.Modules.pullbackComp (p₁ ≫ τ) ι₂).hom.app ℳ =
      (Scheme.Modules.pullback p₁).map ((Scheme.Modules.pullbackComp τ ι₂).hom.app ℳ) ≫
        (Scheme.Modules.pullbackComp p₁ (τ ≫ ι₂)).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (Category.assoc p₁ τ ι₂)).inv.app ℳ := by
    have h := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app p₁ τ ι₂ ℳ
    rw [← cancel_mono ((Scheme.Modules.pullbackCongr (Category.assoc p₁ τ ι₂)).hom.app ℳ)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    simpa [Scheme.Modules.pullbackCongr] using h.symm
  have hassoc3 : (Scheme.Modules.pullbackComp (p₁ ≫ ι₁) fU).inv.app ℳ ≫
        (Scheme.Modules.pullbackComp p₁ ι₁).inv.app ((Scheme.Modules.pullback fU).obj ℳ) =
      (Scheme.Modules.pullbackCongr (Category.assoc p₁ ι₁ fU)).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp p₁ (ι₁ ≫ fU)).inv.app ℳ ≫
        (Scheme.Modules.pullback p₁).map ((Scheme.Modules.pullbackComp ι₁ fU).inv.app ℳ) := by
    have h := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app p₁ ι₁ fU ℳ
    rw [← cancel_epi ((Scheme.Modules.pullbackCongr (Category.assoc p₁ ι₁ fU)).inv.app ℳ)]
    simp only [Iso.inv_hom_id_app_assoc]
    simpa [Scheme.Modules.pullbackCongr] using h.symm
  have hcongr_merge :
      (Scheme.Modules.pullbackCongr (Category.assoc p₁ τ ι₂)).inv.app ℳ ≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ ι₂) hsq)).inv.app ℳ ≫
        (Scheme.Modules.pullbackCongr (Category.assoc τ' p₂ ι₂)).hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr hτ').hom.app ℳ ≫
        (Scheme.Modules.pullbackCongr (Category.assoc p₁ ι₁ fU)).hom.app ℳ =
      (Scheme.Modules.pullbackCongr (congrArg (p₁ ≫ ·) hτ)).hom.app ℳ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [reassoc_of% hassoc1, Iso.inv_hom_id_app_assoc,
    reassoc_of% (pullbackCongr_inv_comp_pullbackComp_hom hsq ι₂ ℳ),
    reassoc_of% hassoc2, hassoc3, reassoc_of% hcongr_merge,
    reassoc_of% (pullbackComp_hom_congr_inv p₁ hτ ℳ),
    Functor.map_comp, Functor.map_comp]

private lemma pullbackObjUnitIso_inv_sq {Z₁' Z₂' Z₁ Z₂ : Scheme.{0}}
    (p₁ : Z₁' ⟶ Z₁) (p₂ : Z₂' ⟶ Z₂) (τ : Z₁ ⟶ Z₂) (τ' : Z₁' ⟶ Z₂') (hsq : τ' ≫ p₂ = p₁ ≫ τ) :
    (Scheme.Modules.pullbackObjUnitIso τ').inv ≫
        (Scheme.Modules.pullback τ').map (Scheme.Modules.pullbackObjUnitIso p₂).inv =
      (Scheme.Modules.pullbackObjUnitIso p₁).inv ≫
        (Scheme.Modules.pullback p₁).map (Scheme.Modules.pullbackObjUnitIso τ).inv ≫
        (Scheme.Modules.pullbackComp p₁ τ).hom.app (𝟙_ Z₂.Modules) ≫
        (Scheme.Modules.pullbackCongr hsq).inv.app (𝟙_ Z₂.Modules) ≫
        (Scheme.Modules.pullbackComp τ' p₂).inv.app (𝟙_ Z₂.Modules) := by
  have hL : (Scheme.Modules.pullback τ').map (Scheme.Modules.pullbackObjUnitIso p₂).hom ≫
        (Scheme.Modules.pullbackObjUnitIso τ').hom =
      (Scheme.Modules.pullbackComp τ' p₂).hom.app (𝟙_ Z₂.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso (τ' ≫ p₂)).hom := by
    rw [← Scheme.Modules.pullbackObjUnitIso_comp τ' p₂, Iso.hom_inv_id_app_assoc]
  have hR : (Scheme.Modules.pullback p₁).map (Scheme.Modules.pullbackObjUnitIso τ).hom ≫
        (Scheme.Modules.pullbackObjUnitIso p₁).hom =
      (Scheme.Modules.pullbackComp p₁ τ).hom.app (𝟙_ Z₂.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso (p₁ ≫ τ)).hom := by
    rw [← Scheme.Modules.pullbackObjUnitIso_comp p₁ τ, Iso.hom_inv_id_app_assoc]
  have hC := Scheme.Modules.pullbackObjUnitIso_congr hsq
  rw [← cancel_mono ((Scheme.Modules.pullback τ').map (Scheme.Modules.pullbackObjUnitIso p₂).hom ≫
      (Scheme.Modules.pullbackObjUnitIso τ').hom)]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [(Scheme.Modules.pullback τ').map_id, Category.id_comp, Iso.inv_hom_id,
    hL, Iso.inv_hom_id_app_assoc, ← hC, Iso.inv_hom_id_app_assoc, ← hR]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [(Scheme.Modules.pullback p₁).map_id, Category.id_comp, Iso.inv_hom_id]

/-- Sheaf-morphism naturality of `formalCuspCocycleEnd` under `pullbackTrivAlong`. -/
theorem formalCuspCocycleEnd_pullback {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (k : ℕ) (g : G)
    {Z₁ Z₂ Z₁' Z₂' : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U')
    (ι₁' : Z₁' ⟶ U') (ι₂' : Z₂' ⟶ U')
    (p₁ : Z₁' ⟶ Z₁) (p₂ : Z₂' ⟶ Z₂) (hp₁ : p₁ ≫ ι₁ = ι₁') (hp₂ : p₂ ≫ ι₂ = ι₂')
    (τ : Z₁ ⟶ Z₂) (τ' : Z₁' ⟶ Z₂') (hsq : τ' ≫ p₂ = p₁ ≫ τ)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (hτ' : τ' ≫ ι₂' = ι₁' ≫ (σU g⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂) :
    formalCuspCocycleEnd lin k g ι₁' ι₂' τ' hτ'
        (pullbackTrivAlong p₁ ι₁ ι₁' hp₁ triv₁)
        (pullbackTrivAlong p₂ ι₂ ι₂' hp₂ triv₂) =
      (Scheme.Modules.pullbackObjUnitIso p₁).inv ≫
        (Scheme.Modules.pullback p₁).map
          (formalCuspCocycleEnd lin k g ι₁ ι₂ τ hτ triv₁ triv₂) ≫
        (Scheme.Modules.pullbackObjUnitIso p₁).hom := by
  subst hp₁; subst hp₂
  let ℳ := (TauCeti.tensorPow ω k).obj
  let fU := (σU g⁻¹).asIso.hom
  let β := (lin.tensorPow k).β g
  let φ₂_inv := (pullbackPowUnitIso ι₂ triv₂ k).inv
  dsimp only [formalCuspCocycleEnd, Iso.symm_hom]
  rw [pullbackPowUnitIso_pullbackTrivAlong p₁ ι₁ (p₁ ≫ ι₁) rfl triv₁ k,
    pullbackPowUnitIso_pullbackTrivAlong_inv p₂ ι₂ (p₂ ≫ ι₂) rfl triv₂ k]
  have hr1 : (Scheme.Modules.pullbackCongr (rfl : p₁ ≫ ι₁ = p₁ ≫ ι₁)).hom.app ℳ = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  have hr2 : (Scheme.Modules.pullbackCongr (rfl : p₂ ≫ ι₂ = p₂ ≫ ι₂)).inv.app ℳ = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [hr1, Category.id_comp, hr2, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (pullbackObjUnitIso_inv_sq p₁ p₂ τ τ' hsq)]
  have hn1 := ((Scheme.Modules.pullbackComp τ' p₂).inv.naturality φ₂_inv).symm
  have hn2 := ((Scheme.Modules.pullbackCongr hsq).inv.naturality φ₂_inv).symm
  have hn3 := ((Scheme.Modules.pullbackComp p₁ τ).hom.naturality φ₂_inv).symm
  dsimp only [Functor.comp_map] at hn1 hn2 hn3
  rw [reassoc_of% hn1, reassoc_of% hn2, reassoc_of% hn3]
  have hβ := (Scheme.Modules.pullbackComp p₁ ι₁).inv.naturality β
  dsimp only [Functor.comp_map] at hβ
  rw [reassoc_of% hβ]
  have hmid := pullback_cocycle_mid_coherence p₁ p₂ τ τ' ι₁ ι₂ fU hτ hsq hτ' ℳ
  simp only [Functor.map_comp] at hmid ⊢
  rw [reassoc_of% hmid]

/-- Global-section evaluation of a pulled-back endomorphism of `𝟙_ Z.Modules`. -/
theorem evalUnitEndTop_pullback {Z Z' : Scheme.{0}} (p : Z' ⟶ Z)
    (φ : (𝟙_ Z.Modules : Z.Modules) ⟶ (𝟙_ Z.Modules : Z.Modules)) :
    evalUnitEndTop ((Scheme.Modules.pullbackObjUnitIso p).inv ≫
        (Scheme.Modules.pullback p).map φ ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom) =
      p.appTop (evalUnitEndTop φ) := by
  change (Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤
      (((Scheme.Modules.pullback p).map φ).app ⊤
        ((Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Z', ⊤)))) =
    p.appTop (φ.app ⊤ (1 : Γ(Z, ⊤)))
  have h1 : (Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Z', ⊤)) =
      p.pullbackSections (𝟙_ Z.Modules) ⊤ (1 : Γ(Z, ⊤)) :=
    Scheme.Hom.pullbackObjUnitIso_inv_app_one p
  rw [h1]
  have hn : (((Scheme.Modules.pullback p).map φ).app ⊤
      (p.pullbackSections (𝟙_ Z.Modules) ⊤ (1 : Γ(Z, ⊤))) :
      Γ((Scheme.Modules.pullback p).obj (𝟙_ Z.Modules), ⊤)) =
    p.pullbackSections (𝟙_ Z.Modules) ⊤ (φ.app ⊤ (1 : Γ(Z, ⊤))) :=
    Scheme.Hom.pullbackSections_naturality p (𝟙_ Z.Modules) ⊤ φ (1 : Γ(Z, ⊤))
  rw [hn]
  exact pullbackObjUnitIso_hom_pullbackSections_top p (φ.app ⊤ (1 : Γ(Z, ⊤)))

/-- `evalUnitEndTop` naturality of `formalCuspCocycleEnd` under `pullbackTrivAlong`. -/
theorem evalUnitEndTop_formalCuspCocycleEnd_pullback
    {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (k : ℕ) (g : G)
    {Z₁ Z₂ Z₁' Z₂' : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U')
    (ι₁' : Z₁' ⟶ U') (ι₂' : Z₂' ⟶ U')
    (p₁ : Z₁' ⟶ Z₁) (p₂ : Z₂' ⟶ Z₂) (hp₁ : p₁ ≫ ι₁ = ι₁') (hp₂ : p₂ ≫ ι₂ = ι₂')
    (τ : Z₁ ⟶ Z₂) (τ' : Z₁' ⟶ Z₂') (hsq : τ' ≫ p₂ = p₁ ≫ τ)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (hτ' : τ' ≫ ι₂' = ι₁' ≫ (σU g⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂) :
    evalUnitEndTop (formalCuspCocycleEnd lin k g ι₁' ι₂' τ' hτ'
        (pullbackTrivAlong p₁ ι₁ ι₁' hp₁ triv₁)
        (pullbackTrivAlong p₂ ι₂ ι₂' hp₂ triv₂)) =
      p₁.appTop (evalUnitEndTop (formalCuspCocycleEnd lin k g ι₁ ι₂ τ hτ triv₁ triv₂)) := by
  rw [formalCuspCocycleEnd_pullback lin k g ι₁ ι₂ ι₁' ι₂' p₁ p₂ hp₁ hp₂ τ τ' hsq hτ hτ' triv₁ triv₂]
  exact evalUnitEndTop_pullback p₁ _

end CocyclePullback

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
